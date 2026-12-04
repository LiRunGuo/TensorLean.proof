import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 2 staging 16 writes of group 6 (site 926): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 16
- Kernel steps: 864, Spec steps: 68, Join steps: 9
- Replay plan: 347 obligations, 507 condRules, 15 kernel stages, 20 spec stages -/

namespace DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_acd59b00c3.Functional.Write2_Site926_E0
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidX iter_0 tid copy_700000_0 iter_1 p_0 ctaidZ ctaidY tmapDim_448_1 tmapDim_320_0 p_8 tmapBase_448 tmapStride_448_1 tmapDim_448_0 tmapStride_320_1 tmapBase_320 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_320_0 var_PtxSem_Symbolic_Var_tmapBox_320_1 var_PtxSem_Symbolic_Var_tmapSwizzle_320 var_PtxSem_Symbolic_Var_tmapBox_448_0 var_PtxSem_Symbolic_Var_tmapBox_448_1 var_PtxSem_Symbolic_Var_tmapSwizzle_448 tmapDim_320_1 : ℤ)
    (e_sz_M : ℤ)
    (e_input_codes_problem_b : List ℤ → ℝ)
    (e_input_codes_problem_grouped_layout : List ℤ → ℤ)
    (e_input_sfb : List ℤ → ℤ)
    (e_input_sfa : List ℤ → ℤ)
    (e_input_codes_problem_a : List ℤ → ℝ)
    (e_input_codes_problem_mk_alignment : ℤ)
    (e_sz_G : ℤ)
    (e_sz_K : ℤ)
    (e_sz_GA : ℤ)
    (e_sz_N : ℤ)
    (e_sz_GB : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (cut_136 : ℤ → ℤ → ℤ)
    (cut_131 : ℤ → ℤ → ℤ) : Prop where
  h_e_sz_M_nonneg : (0 : ℤ) ≤ e_sz_M
  h_e_input_sfb_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_sfb xs
  h_e_input_sfa_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_sfa xs
  h_e_input_codes_problem_mk_alignment_nonneg : (0 : ℤ) ≤ e_input_codes_problem_mk_alignment
  h_e_sz_G_nonneg : (0 : ℤ) ≤ e_sz_G
  h_e_sz_K_nonneg : (0 : ℤ) ≤ e_sz_K
  h_e_sz_GA_nonneg : (0 : ℤ) ≤ e_sz_GA
  h_e_sz_N_nonneg : (0 : ℤ) ≤ e_sz_N
  h_e_sz_GB_nonneg : (0 : ℤ) ≤ e_sz_GB
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  htid_guard : (tid / (32 : ℤ)) % (8 : ℤ) = (4 : ℤ)
  h_copy_700000_0_lo : (0 : ℤ) ≤ copy_700000_0
  h_copy_700000_0_hi : copy_700000_0 < 16
  h_iter_1_lo : (0 : ℤ) ≤ iter_1
  h_iter_1_hi : iter_1 < 8
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_0_lo : (0 : ℤ) ≤ p_0
  h_p_0_hi : p_0 < (18446744073709551616 : ℤ)
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_tmapDim_448_1_lo : (0 : ℤ) ≤ tmapDim_448_1
  h_tmapDim_448_1_hi : tmapDim_448_1 < (18446744073709551616 : ℤ)
  h_tmapDim_320_0_lo : (0 : ℤ) ≤ tmapDim_320_0
  h_tmapDim_320_0_hi : tmapDim_320_0 < (18446744073709551616 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_tmapBase_448_lo : (0 : ℤ) ≤ tmapBase_448
  h_tmapBase_448_hi : tmapBase_448 < (18446744073709551616 : ℤ)
  h_tmapStride_448_1_lo : (0 : ℤ) ≤ tmapStride_448_1
  h_tmapStride_448_1_hi : tmapStride_448_1 < (18446744073709551616 : ℤ)
  h_tmapDim_448_0_lo : (0 : ℤ) ≤ tmapDim_448_0
  h_tmapDim_448_0_hi : tmapDim_448_0 < (18446744073709551616 : ℤ)
  h_tmapStride_320_1_lo : (0 : ℤ) ≤ tmapStride_320_1
  h_tmapStride_320_1_hi : tmapStride_320_1 < (18446744073709551616 : ℤ)
  h_tmapBase_320_lo : (0 : ℤ) ≤ tmapBase_320
  h_tmapBase_320_hi : tmapBase_320 < (18446744073709551616 : ℤ)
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
  h_var_PtxSem_Symbolic_Var_tmapBox_320_0_lo : (0 : ℤ) ≤ var_PtxSem_Symbolic_Var_tmapBox_320_0
  h_var_PtxSem_Symbolic_Var_tmapBox_320_0_hi : var_PtxSem_Symbolic_Var_tmapBox_320_0 < (18446744073709551616 : ℤ)
  h_var_PtxSem_Symbolic_Var_tmapBox_320_1_lo : (0 : ℤ) ≤ var_PtxSem_Symbolic_Var_tmapBox_320_1
  h_var_PtxSem_Symbolic_Var_tmapBox_320_1_hi : var_PtxSem_Symbolic_Var_tmapBox_320_1 < (18446744073709551616 : ℤ)
  h_var_PtxSem_Symbolic_Var_tmapBox_448_0_lo : (0 : ℤ) ≤ var_PtxSem_Symbolic_Var_tmapBox_448_0
  h_var_PtxSem_Symbolic_Var_tmapBox_448_0_hi : var_PtxSem_Symbolic_Var_tmapBox_448_0 < (18446744073709551616 : ℤ)
  h_var_PtxSem_Symbolic_Var_tmapBox_448_1_lo : (0 : ℤ) ≤ var_PtxSem_Symbolic_Var_tmapBox_448_1
  h_var_PtxSem_Symbolic_Var_tmapBox_448_1_hi : var_PtxSem_Symbolic_Var_tmapBox_448_1 < (18446744073709551616 : ℤ)
  h_tmapDim_320_1_lo : (0 : ℤ) ≤ tmapDim_320_1
  h_tmapDim_320_1_hi : tmapDim_320_1 < (18446744073709551616 : ℤ)
  h_guard_0 : (¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ))))
  h_guard_1 : (¬ ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) = (2 : ℤ)))
  h_guard_2 : (¬ ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) = (1 : ℤ)))
  h_guard_3 : ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) ≠ (0 : ℤ))
  h_guard_4 : ((toSigned .w32 (((((((tid) / (32 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) * (4 : ℤ)))) = (4 : ℤ))
  h_guard_5 : (¬ ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) ≠ (4 : ℤ)))
  h_guard_6 : ((0 : ℤ) ≤ iter_1)
  h_guard_7 : (iter_1 < (8 : ℤ))
  h_guard_8 : ((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)))))
  h_guard_9 : ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))
  h_guard_10 : ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))
  h_guard_11 : ((0 : ℤ) ≤ iter_0)
  h_guard_12 : (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_M)
  h_inView_2 : ((0 : ℤ) ≤ ((toSigned .w32 ((((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((toSigned .w32 ((((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_N)
  h_assert_0 : ((0 : ℤ) ≤ (cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))))
  h_assert_1 : ((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) < (4294967296 : ℤ))
  h_assert_2 : ((if ((2147483648 : ℤ) ≤ (cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then ((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) - (4294967296 : ℤ)) else (cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_assert_3 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((0 : ℤ) ≤ (if ((2147483648 : ℤ) ≤ (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))))
  h_assert_4 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((if ((2147483648 : ℤ) ≤ (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) < ((p_8 + (255 : ℤ)) / (256 : ℤ))))
  h_assert_5 : ((0 : ℤ) ≤ (cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))))
  h_assert_6 : ((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) < (65536 : ℤ))
  h_assert_7 : ((if ((32768 : ℤ) ≤ (cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then ((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) - (65536 : ℤ)) else (cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) = (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))))
  h_assert_8 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((0 : ℤ) ≤ (if ((32768 : ℤ) ≤ (cut_131 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_131 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (65536 : ℤ)) else (cut_131 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))))
  h_assert_9 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((if ((32768 : ℤ) ≤ (cut_131 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_131 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (65536 : ℤ)) else (cut_131 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) < (32 : ℤ)))
  h_assert_10 : ((0 : ℤ) ≤ (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))))
  h_assert_11 : ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) < (4294967296 : ℤ))
  h_assert_12 : ((if ((2147483648 : ℤ) ≤ (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ))))) then ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) - (4294967296 : ℤ)) else (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ))))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_assert_13 : ((0 : ℤ) ≤ (cut_131 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))))
  h_assert_14 : ((cut_131 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) < (65536 : ℤ))
  h_assert_15 : ((if ((32768 : ℤ) ≤ (cut_131 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ))))) then ((cut_131 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) - (65536 : ℤ)) else (cut_131 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ))))) = (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))))
  h_assert_16 : ((0 : ℤ) ≤ (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))
  h_assert_17 : ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) < (4294967296 : ℤ))
  h_assert_18 : ((if ((2147483648 : ℤ) ≤ (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_assert_19 : ((0 : ℤ) ≤ (cut_131 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))
  h_assert_20 : ((cut_131 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) < (65536 : ℤ))
  h_assert_21 : ((if ((32768 : ℤ) ≤ (cut_131 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_131 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (65536 : ℤ)) else (cut_131 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) = (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))))
  h_assert_22 : ((((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) + (if ((32768 : ℤ) ≤ (cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then (0 : ℤ) else (65536 : ℤ))) - (65536 : ℤ)) = (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))))
  h_assert_23 : ((¬ (((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ ((0 : ℤ) ≤ iter_0)) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))) ∨ ((0 : ℤ) ≤ (((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) + (if ((32768 : ℤ) ≤ (cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then (0 : ℤ) else (65536 : ℤ))) - (65536 : ℤ))))
  h_assert_24 : ((¬ (((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ ((0 : ℤ) ≤ iter_0)) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))) ∨ ((((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) + (if ((32768 : ℤ) ≤ (cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then (0 : ℤ) else (65536 : ℤ))) - (65536 : ℤ)) < (32 : ℤ)))
  h_assert_25 : ((((if ((2147483648 : ℤ) ≤ (cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ)) + (cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) - (4294967296 : ℤ)) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_assert_26 : ((¬ (((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ ((0 : ℤ) ≤ iter_0)) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))) ∨ ((0 : ℤ) ≤ (((if ((2147483648 : ℤ) ≤ (cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ)) + (cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) - (4294967296 : ℤ))))
  h_assert_27 : ((¬ (((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ ((0 : ℤ) ≤ iter_0)) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))) ∨ ((((if ((2147483648 : ℤ) ≤ (cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ)) + (cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) - (4294967296 : ℤ)) < ((p_8 + (255 : ℤ)) / (256 : ℤ))))
  h_pre_0 : ((0 : ℤ) < e_input_codes_problem_mk_alignment)
  h_pre_1 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_M), ((((e_input_codes_problem_grouped_layout [j_0]) = (-1 : ℤ)) ∨ (((0 : ℤ) ≤ (e_input_codes_problem_grouped_layout [j_0])) ∧ ((e_input_codes_problem_grouped_layout [j_0]) < e_sz_G))) ∧ ((¬ ((0 : ℤ) ≤ (e_input_codes_problem_grouped_layout [j_0]))) ∨ ((if (((j_0 / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment) < e_sz_M) then (e_input_codes_problem_grouped_layout [((j_0 / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment)]) else (-1 : ℤ)) = (e_input_codes_problem_grouped_layout [j_0])))))
  h_pre_2 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_M), ((¬ ((p_0 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_0 + (j_0 * (4 : ℤ)))))) = (e_input_codes_problem_grouped_layout [j_0]))))
  h_pre_3 : ((256 : ℤ) = e_input_codes_problem_mk_alignment)
  h_pre_4 : (p_8 = e_sz_M)
  h_pre_5 : ((4096 : ℤ) = e_sz_N)
  h_pre_6 : ((4096 : ℤ) = e_sz_K)
  h_pre_7 : ((4 : ℤ) = e_sz_G)
  h_pre_8 : ((128 : ℤ) = e_sz_GA)
  h_pre_9 : ((128 : ℤ) = e_sz_GB)
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (148 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (1 : ℤ)))))
  h_pre_11 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_12 : ((0 : ℤ) < p_8)
  h_pre_13 : (p_8 < (2147483648 : ℤ))
  h_pre_14 : (ntidX = (256 : ℤ))
  h_pre_15 : (ntidY = (1 : ℤ))
  h_pre_16 : (ntidZ = (1 : ℤ))
  h_pre_17 : (var_PtxSem_Symbolic_Var_tmapBox_320_0 = (256 : ℤ))
  h_pre_18 : (var_PtxSem_Symbolic_Var_tmapBox_320_1 = (1 : ℤ))
  h_pre_19 : ((if (var_PtxSem_Symbolic_Var_tmapSwizzle_320 = (0 : ℤ)) then (0 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_320 = (1 : ℤ)) then (32 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_320 = (2 : ℤ)) then (64 : ℤ) else (128 : ℤ)))) = (0 : ℤ))
  h_pre_20 : (var_PtxSem_Symbolic_Var_tmapBox_448_0 = (128 : ℤ))
  h_pre_21 : (var_PtxSem_Symbolic_Var_tmapBox_448_1 = (1 : ℤ))
  h_pre_22 : ((if (var_PtxSem_Symbolic_Var_tmapSwizzle_448 = (0 : ℤ)) then (0 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_448 = (1 : ℤ)) then (32 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_448 = (2 : ℤ)) then (64 : ℤ) else (128 : ℤ)))) = (0 : ℤ))
  h_pre_23 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_M), (((0 : ℤ) ≤ (p_0 + (j_0 * (4 : ℤ)))) ∧ (((p_0 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_24 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((1 : ℤ)), (∀ j_1 ∈ Finset.Ico ((0 : ℤ)) ((((e_sz_M + (3 : ℤ)) / (4 : ℤ)) * (4 : ℤ))), (∀ j_2 ∈ Finset.Ico ((0 : ℤ)) ((8 : ℤ)), ((((256 : ℤ) = var_PtxSem_Symbolic_Var_tmapBox_320_0) ∧ ((1 : ℤ) = var_PtxSem_Symbolic_Var_tmapBox_320_1)) ∧ (((0 : ℤ) = (if (var_PtxSem_Symbolic_Var_tmapSwizzle_320 = (0 : ℤ)) then (0 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_320 = (1 : ℤ)) then (32 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_320 = (2 : ℤ)) then (64 : ℤ) else (128 : ℤ))))) ∧ ((((Int.tdiv ((e_sz_M + (3 : ℤ))) ((4 : ℤ))) * (4 : ℤ)) = tmapDim_320_0) ∧ ((8 : ℤ) = tmapDim_320_1)))))))
  h_pre_25 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4 : ℤ)), (∀ j_1 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (∀ j_2 ∈ Finset.Ico ((0 : ℤ)) ((8 : ℤ)), ((((128 : ℤ) = var_PtxSem_Symbolic_Var_tmapBox_448_0) ∧ ((1 : ℤ) = var_PtxSem_Symbolic_Var_tmapBox_448_1)) ∧ (((0 : ℤ) = (if (var_PtxSem_Symbolic_Var_tmapSwizzle_448 = (0 : ℤ)) then (0 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_448 = (1 : ℤ)) then (32 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_448 = (2 : ℤ)) then (64 : ℤ) else (128 : ℤ))))) ∧ (((4096 : ℤ) = tmapDim_448_0) ∧ ((32 : ℤ) = tmapDim_448_1)))))))


private lemma h_w_bv_or_1048576 (a b : ℤ) (ha0 : 0 ≤ a) (ha1 : a < 512) (hb0 : 0 ≤ b) (hb1 : b < 2) :
    (((BitVec.ofNat 32 (((a % 4294967296) % 4294967296).toNat) |||
       BitVec.ofNat 32 (((b * 1048576 % 18446744073709551616) % 4294967296).toNat)).toNat : ℤ) / 65536) % 32 =
    b * 16 := by
  have ha_mod : (a % 4294967296) % 4294967296 = a := by omega
  rw [ha_mod, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : a.toNat % 2 ^ 32 = a.toNat := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  have hb_cases : b = 0 ∨ b = 1 := by omega
  rcases hb_cases with rfl | rfl
  · simp only [zero_mul, Int.zero_emod, Int.toNat_zero, Nat.zero_mod, Nat.or_zero]
    omega
  · rw [show ((1 : ℤ) * 1048576 % 18446744073709551616 % 4294967296).toNat % 2 ^ 32 = 1048576 by decide]
    have hsh : (a.toNat ||| 1048576) / 65536 = 16 := by
      rw [show (65536 : Nat) = 2 ^ 16 by decide, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_or_distrib]
      have h0 : a.toNat >>> 16 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
      rw [h0]; decide
    omega

private lemma h_w_bv_xor_div128 (A B : ℤ) (hA0 : 0 ≤ A) (hA1 : A < 4294967296) (hB0 : 0 ≤ B) (hB1 : B < 128) :
    ((BitVec.ofNat 32 (A % 4294967296).toNat ^^^ BitVec.ofNat 32 (B % 4294967296).toNat).toNat : ℤ) / 128 =
    A / 128 := by
  have hAm : A % 4294967296 = A := by omega
  have hBm : B % 4294967296 = B := by omega
  rw [hAm, hBm, BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsh : (A.toNat ^^^ B.toNat) / 128 = A.toNat / 128 := by
    rw [show (128 : Nat) = 2 ^ 7 by decide, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_xor_distrib]
    have h0 : B.toNat >>> 7 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
    rw [h0, Nat.xor_zero]
  omega

private lemma h_w_bv_xor_add8192_div128 (A B : ℤ) (hA0 : 0 ≤ A) (hA1 : A < 4294967296) (hB0 : 0 ≤ B) (hB1 : B < 128) :
    (((BitVec.ofNat 32 (A % 4294967296).toNat ^^^ BitVec.ofNat 32 (B % 4294967296).toNat).toNat : ℤ) + 8192) % 16384 / 128 =
    (64 + A / 128) % 128 := by
  have hx := h_w_bv_xor_div128 A B hA0 hA1 hB0 hB1
  set X : ℤ := ((BitVec.ofNat 32 (A % 4294967296).toNat ^^^ BitVec.ofNat 32 (B % 4294967296).toNat).toNat : ℤ)
  have hX0 : 0 ≤ X := Int.natCast_nonneg _
  clear_value X
  omega

private lemma h_w_bv64_xor1 (b : ℤ) (hb0 : 0 ≤ b) (hb1 : b < 2) :
    ((BitVec.ofNat 64 (b % 18446744073709551616).toNat ^^^
      BitVec.ofNat 64 ((1 : ℤ) % 18446744073709551616).toNat).toNat : ℤ) = 1 - b := by
  have hb_cases : b = 0 ∨ b = 1 := by omega
  rcases hb_cases with rfl | rfl <;> decide

private lemma h_w_toSigned32_byte (b : ℤ) (hb0 : 0 ≤ b) (hb1 : b < 256) :
    PtxSem.Semantics.toSigned .w32 ((b - 127) % 4294967296) = b - 127 := by
  unfold PtxSem.Semantics.toSigned; dsimp only [PtxSem.Semantics.Width.bits]; omega

private lemma h_w_byte_extract (x j : ℤ) (hj0 : 0 ≤ j) (hj1 : j < 4096) :
    PtxSem.Semantics.toSigned .w32 (((if (((j / 128) % 18446744073709551616) % 2 = 1) then
        if (((j / 256) % 18446744073709551616) % 2 = 1) then ((x % 4294967296) / 16777216) % 4294967296
        else (((x % 4294967296) / 256) % 4294967296) % 256
      else
        if (((j / 256) % 18446744073709551616) % 2 = 1) then (((x % 4294967296) / 65536) % 4294967296) % 256
        else x % 256) - 127) % 4294967296) =
    (x / (256 : ℤ) ^ ((j / 128) % 4).toNat) % 256 - 127 := by
  have h1 : (j / 128) % 18446744073709551616 = j / 128 := by omega
  have h2 : (j / 256) % 18446744073709551616 = j / 256 := by omega
  rw [h1, h2]
  set q : ℤ := (j / 128) % 4
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  have hm1 : (j / 128) % 2 = q % 2 := by omega
  have hm2 : (j / 256) % 2 = q / 2 := by omega
  rw [hm1, hm2]
  rcases hq with hq | hq | hq | hq <;> rw [hq]
  · rw [show (if (0 : ℤ) % 2 = 1 then _ else if (0 : ℤ) / 2 = 1 then _ else x % 256) = x % 256 by simp]
    rw [h_w_toSigned32_byte (x % 256) (by omega) (by omega)]
    rw [show (0 : ℤ).toNat = 0 by rfl]; simp
  · rw [show (if (1 : ℤ) % 2 = 1 then if (1 : ℤ) / 2 = 1 then _ else (((x % 4294967296) / 256) % 4294967296) % 256 else _) =
        (((x % 4294967296) / 256) % 4294967296) % 256 by simp]
    rw [h_w_toSigned32_byte _ (by omega) (by omega), show (1 : ℤ).toNat = 1 by rfl]; omega
  · rw [show (if (2 : ℤ) % 2 = 1 then _ else if (2 : ℤ) / 2 = 1 then (((x % 4294967296) / 65536) % 4294967296) % 256 else _) =
        (((x % 4294967296) / 65536) % 4294967296) % 256 by simp]
    rw [h_w_toSigned32_byte _ (by omega) (by omega), show (2 : ℤ).toNat = 2 by rfl]; omega
  · rw [show (if (3 : ℤ) % 2 = 1 then if (3 : ℤ) / 2 = 1 then ((x % 4294967296) / 16777216) % 4294967296 else _ else _) =
        ((x % 4294967296) / 16777216) % 4294967296 by simp]
    rw [h_w_toSigned32_byte _ (by omega) (by omega), show (3 : ℤ).toNat = 3 by rfl]; omega

private lemma h_w_byte_extract_kl (x j : ℤ) (hj0 : 0 ≤ j) (hj1 : j < 512) :
    PtxSem.Semantics.toSigned .w32 (((if (((j / 128) % 18446744073709551616) % 2 = 1) then
        if ((j / 256) % 18446744073709551616 = 1) then ((x % 4294967296) / 16777216) % 4294967296
        else (((x % 4294967296) / 256) % 4294967296) % 256
      else
        if ((j / 256) % 18446744073709551616 = 1) then (((x % 4294967296) / 65536) % 4294967296) % 256
        else (x % 4294967296) % 256) - 127) % 4294967296) =
    (x / (256 : ℤ) ^ ((j / 128) % 4).toNat) % 256 - 127 := by
  have h1 : (j / 128) % 18446744073709551616 = j / 128 := by omega
  have h2 : (j / 256) % 18446744073709551616 = j / 256 := by omega
  rw [h1, h2]
  set q : ℤ := (j / 128) % 4
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  have hm1 : (j / 128) % 2 = q % 2 := by omega
  have hm2 : j / 256 = q / 2 := by omega
  rw [hm1, hm2]
  rcases hq with hq | hq | hq | hq <;> rw [hq]
  · rw [show (if (0 : ℤ) % 2 = 1 then _ else if (0 : ℤ) / 2 = 1 then _ else (x % 4294967296) % 256) = (x % 4294967296) % 256 by simp]
    rw [h_w_toSigned32_byte _ (by omega) (by omega), show (0 : ℤ).toNat = 0 by rfl]; omega
  · rw [show (if (1 : ℤ) % 2 = 1 then if (1 : ℤ) / 2 = 1 then _ else (((x % 4294967296) / 256) % 4294967296) % 256 else _) =
        (((x % 4294967296) / 256) % 4294967296) % 256 by simp]
    rw [h_w_toSigned32_byte _ (by omega) (by omega), show (1 : ℤ).toNat = 1 by rfl]; omega
  · rw [show (if (2 : ℤ) % 2 = 1 then _ else if (2 : ℤ) / 2 = 1 then (((x % 4294967296) / 65536) % 4294967296) % 256 else _) =
        (((x % 4294967296) / 65536) % 4294967296) % 256 by simp]
    rw [h_w_toSigned32_byte _ (by omega) (by omega), show (2 : ℤ).toNat = 2 by rfl]; omega
  · rw [show (if (3 : ℤ) % 2 = 1 then if (3 : ℤ) / 2 = 1 then ((x % 4294967296) / 16777216) % 4294967296 else _ else _) =
        ((x % 4294967296) / 16777216) % 4294967296 by simp]
    rw [h_w_toSigned32_byte _ (by omega) (by omega), show (3 : ℤ).toNat = 3 by rfl]; omega

private lemma h_w_j512_bits (j : ℤ) (hj0 : 0 ≤ j) (hj1 : j < 4096) :
    (((j / 512) % 18446744073709551616) % 2 + ((j / 2048) % 18446744073709551616) % 2 * 4) +
      ((j / 1024) % 18446744073709551616) % 2 * 2 = j / 512 := by
  omega

private lemma h_w_toSigned32_eq (x : ℤ) (hx0 : 0 ≤ x) (hx1 : x < 2147483648) :
    PtxSem.Semantics.toSigned .w32 (x % 4294967296) = x := by
  unfold PtxSem.Semantics.toSigned; simp only [PtxSem.Semantics.Width.bits]; omega

private lemma h_w_toSigned32_pos_eq (x : ℤ) (hx0 : 0 ≤ x) (hx1 : x < 4294967296)
    (hpos : PtxSem.Semantics.toSigned .w32 x > 0) :
    PtxSem.Semantics.toSigned .w32 x = x := by
  unfold PtxSem.Semantics.toSigned at hpos ⊢; dsimp only [PtxSem.Semantics.Width.bits] at hpos ⊢; omega

private lemma h_w_sum_flatten_8_512 (F : ℤ → ℤ → ℝ) (G : ℤ → ℝ)
    (hFG : ∀ j0, 0 ≤ j0 → j0 < 8 → ∀ j1, 0 ≤ j1 → j1 < 512 → F j0 j1 = G (j0 * 512 + j1)) :
    (∑ j0 ∈ Finset.Ico (0 : ℤ) 8, ∑ j1 ∈ Finset.Ico (0 : ℤ) 512, F j0 j1) =
    ∑ j ∈ Finset.Ico (0 : ℤ) 4096, G j := by
  rw [finset_sum_Ico_chunk_flatten (by norm_num : (0 : ℤ) < 512) (by norm_num : (0 : ℤ) ≤ 8) F,
      show (8 : ℤ) * 512 = 4096 by norm_num]
  apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_Ico] at hj
  rw [hFG (j / 512) (by omega) (by omega) (j % 512) (by omega) (by omega),
      show j / 512 * 512 + j % 512 = j by omega]

private lemma h_w_sfa_guard_nk_site926 (m0 i1 t4 c0 d base dim : ℤ)
    (hm0 : 0 ≤ m0 ∧ m0 < 2) (hi1 : 0 ≤ i1 ∧ i1 < 8)
    (ht4 : 0 ≤ t4 ∧ t4 < 4) (hc0 : 0 ≤ c0 ∧ c0 < 2) (hd : 0 ≤ d ∧ d < 2)
    (hlt : base + ((t4 * 2 + c0) + (if m0 = 0 then 224 else i1 * 32 + 16) -
      (if m0 = 0 then i1 * 32 else 0) + 8 - d * 8) < dim) :
    ((((m0 + i1 / 4) % 2 = 1) ∧
      ((((m0 + i1) % 2 = 1 ∧ (m0 + i1 / 2) % 2 = 1) ∧
        (base + ((t4 * 2 + c0 + m0 * 16 + 8) - d * 8) < dim)) ∨
       ((¬ ((m0 + i1) % 2 = 1 ∧ (m0 + i1 / 2) % 2 = 1)) ∧
        ((((m0 + i1) % 2 = 0 ∧ (m0 + i1 / 2) % 2 = 1) ∧
          (base + ((t4 * 2 + c0 + m0 * 16 + 40) - d * 8) < dim)) ∨
         ((¬ ((m0 + i1) % 2 = 0 ∧ (m0 + i1 / 2) % 2 = 1)) ∧
          ((((m0 + i1) % 2 = 1) ∧
            (base + ((t4 * 2 + c0 + m0 * 16 + 72) - d * 8) < dim)) ∨
           ((m0 + i1) % 2 = 0 ∧
            (base + ((t4 * 2 + c0 + m0 * 16 + 104) - d * 8) < dim)))))))) ∨
     (((m0 + i1 / 4) % 2 = 0) ∧
      ((base + ((((((((((t4 * 8 + c0 * 4) + m0 * 64) + 35) - d * 32) -
          (m0 + i1 / 4) % 2 * 4) - (m0 + i1 / 2) % 2 * 2) - (m0 + i1) % 2) % 4294967296) / 4) % 32)) +
        ((224 - (m0 + i1) % 2 * 32) - (m0 + i1 / 2) % 2 * 64) < dim))) := by
  rcases hm0 with ⟨hm0a, hm0b⟩; rcases hi1 with ⟨hi1a, hi1b⟩
  interval_cases m0 <;> interval_cases i1 <;> (split_ifs at hlt <;> omega)

private lemma h_w_sfa_guard_kl_site926 (m0 i1 t4 c0 d base dim : ℤ)
    (hm0 : 0 ≤ m0 ∧ m0 < 2) (hi1 : 0 ≤ i1 ∧ i1 < 8)
    (ht4 : 0 ≤ t4 ∧ t4 < 4) (hc0 : 0 ≤ c0 ∧ c0 < 2) (hd : 0 ≤ d ∧ d < 2)
    (hb0 : 0 ≤ base) (hb1 : base + 256 < 4294967296)
    (hlt : base + ((t4 * 2 + c0) + (if m0 = 0 then 224 else i1 * 32 + 16) -
      (if m0 = 0 then i1 * 32 else 0) + 8 - d * 8) < dim) :
    ((((m0 + i1 / 4) % 2 = 1) ∧
      ((((m0 + i1) % 2 = 1 ∧ (m0 + i1 / 2) % 2 = 1) ∧
        (((base + t4 * 2 + c0 + m0 * 16) + 8) - d * 8) % 4294967296 < dim) ∨
       ((¬ ((m0 + i1) % 2 = 1 ∧ (m0 + i1 / 2) % 2 = 1)) ∧
        ((((m0 + i1) % 2 = 0 ∧ (m0 + i1 / 2) % 2 = 1) ∧
          (((base + t4 * 2 + c0 + m0 * 16) + 40) - d * 8) % 4294967296 < dim) ∨
         ((¬ ((m0 + i1) % 2 = 0 ∧ (m0 + i1 / 2) % 2 = 1)) ∧
          ((((m0 + i1) % 2 = 1 ∧ (m0 + i1 / 2) % 2 = 0) ∧
            (((base + t4 * 2 + c0 + m0 * 16) + 72) - d * 8) % 4294967296 < dim) ∨
           ((¬ ((m0 + i1) % 2 = 1 ∧ (m0 + i1 / 2) % 2 = 0)) ∧
            (((base + t4 * 2 + c0 + m0 * 16) + 104) - d * 8) % 4294967296 < dim))))))) ∨
     (((m0 + i1 / 4) % 2 = 0) ∧
      ((((((base + ((((((((((t4 * 8 + c0 * 4) + m0 * 64) + 35) - d * 32) - (m0 + i1 / 4) % 2 * 4) -
          (m0 + i1 / 2) % 2 * 2) - (m0 + i1) % 2) % 4294967296) / 4) % 32)) + 224) -
        (m0 + i1) % 2 * 32) - (m0 + i1 / 2) % 2 * 64) % 4294967296) < dim))) := by
  rcases hm0 with ⟨hm0a, hm0b⟩; rcases hi1 with ⟨hi1a, hi1b⟩
  interval_cases m0 <;> interval_cases i1 <;> (split_ifs at hlt <;> omega)

private lemma h_w_sfa_kl_row_site926 (m0 i1 t4 c0 d base : ℤ)
    (hm0 : 0 ≤ m0 ∧ m0 < 2) (hi1 : 0 ≤ i1 ∧ i1 < 8)
    (ht4 : 0 ≤ t4 ∧ t4 < 4) (hc0 : 0 ≤ c0 ∧ c0 < 2) (hd : 0 ≤ d ∧ d < 2) :
    (if (m0 + i1 / 4) % 2 = 1 then
      if (m0 + i1) % 2 = 1 ∧ (m0 + i1 / 2) % 2 = 1 then
        if m0 = 0 then base + ((t4 * 2 + c0 + 8) - d * 8) % 18446744073709551616
        else base + ((t4 * 2 + c0 + 24) - d * 8) % 18446744073709551616
      else if (m0 + i1) % 2 = 0 ∧ (m0 + i1 / 2) % 2 = 1 then
        if m0 = 0 then base + ((t4 * 2 + c0 + 40) - d * 8) % 18446744073709551616
        else base + ((t4 * 2 + c0 + 56) - d * 8) % 18446744073709551616
      else if (m0 + i1) % 2 = 1 ∧ (m0 + i1 / 2) % 2 = 0 then
        if m0 = 0 then base + ((t4 * 2 + c0 + 72) - d * 8) % 18446744073709551616
        else base + ((t4 * 2 + c0 + 88) - d * 8) % 18446744073709551616
      else
        if m0 = 0 then base + ((t4 * 2 + c0 + 104) - d * 8) % 18446744073709551616
        else base + ((t4 * 2 + c0 + 120) - d * 8) % 18446744073709551616
    else if m0 = 0 then
      (base + PtxSem.Semantics.toSigned .w32 ((((((((t4 * 8 + c0 * 4) + 35) - i1 % 8) - d * 32) % 4294967296) / 4) % 32) % 4294967296) % 18446744073709551616) +
        (224 - i1 % 4 * 32) % 18446744073709551616
    else
      (base + PtxSem.Semantics.toSigned .w32 ((((((t4 * 8 + c0 * 4 + i1 % 8) + 92) - d * 32) % 4294967296) / 4) % 4294967296) % 18446744073709551616) +
        (i1 % 4 * 32 + 128) % 18446744073709551616) =
    base + ((t4 * 2 + c0) + (if m0 = 0 then 224 else i1 * 32 + 16) - (if m0 = 0 then i1 * 32 else 0) + 8 - d * 8) := by
  rcases hm0 with ⟨hm0a, hm0b⟩; rcases hi1 with ⟨hi1a, hi1b⟩
  interval_cases m0 <;> interval_cases i1 <;> (unfold PtxSem.Semantics.toSigned; dsimp only [PtxSem.Semantics.Width.bits]; split_ifs <;> omega)

private lemma h_w_row_off_site926 (m0 i1 t4 c0 c8 : ℤ)
    (hm0 : 0 ≤ m0 ∧ m0 < 2) (hi1 : 0 ≤ i1 ∧ i1 < 8)
    (ht4 : 0 ≤ t4 ∧ t4 < 4) (hc0 : 0 ≤ c0 ∧ c0 < 2) (_hc8 : 0 ≤ c8 ∧ c8 < 2) :
    let d := (c8 + m0) % 2
    let r := (t4 * 2 + c0) + (if m0 = 0 then 224 else i1 * 32 + 16) - (if m0 = 0 then i1 * 32 else 0) + 8 - d * 8
    0 ≤ r ∧ r < 256 ∧
    (t4 * 2 + c0 + m0 * 16 + 232 - d * 8 - (m0 + i1) % 2 * 32 - (m0 + i1 / 2) % 2 * 64 - (m0 + i1 / 4) % 2 * 128 = r) ∧
    ((1 - (m0 + i1) % 2) * 32 + (t4 * 2 + c0) + (1 - (m0 + i1 / 4) % 2) * 128 + m0 * 16 + (1 - (m0 + i1 / 2) % 2) * 64 +
      8 - d * 8 = r) ∧
    ((if (m0 + i1 / 4) % 2 = 1 then
        ((t4 * 2 + c0 + m0 * 16 + 104) - d * 8) - (m0 + i1) % 2 * 32 - (m0 + i1 / 2) % 2 * 64
      else if m0 = 0 then
        (((((0 - i1) + ((35 + t4 * 8 + c0 * 4) - d * 32)) % 4294967296) / 4) % 32) + (224 - (i1 % 4) * 32)
      else
        (i1 / 4) + (((t4 * 2 + c0 + (i1 % 4) * 32) + 151) - d * 8)) = r) := by
  rcases hm0 with ⟨hm0a, hm0b⟩; rcases hi1 with ⟨hi1a, hi1b⟩
  interval_cases m0 <;> interval_cases i1 <;> (dsimp only; split_ifs <;> omega)

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidX iter_0 tid copy_700000_0 iter_1 p_0 ctaidZ ctaidY tmapDim_448_1 tmapDim_320_0 p_8 tmapBase_448 tmapStride_448_1 tmapDim_448_0 tmapStride_320_1 tmapBase_320 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_320_0 var_PtxSem_Symbolic_Var_tmapBox_320_1 var_PtxSem_Symbolic_Var_tmapSwizzle_320 var_PtxSem_Symbolic_Var_tmapBox_448_0 var_PtxSem_Symbolic_Var_tmapBox_448_1 var_PtxSem_Symbolic_Var_tmapSwizzle_448 tmapDim_320_1 : ℤ}
  {e_sz_M : ℤ}
  {e_input_codes_problem_b : List ℤ → ℝ}
  {e_input_codes_problem_grouped_layout : List ℤ → ℤ}
  {e_input_sfb : List ℤ → ℤ}
  {e_input_sfa : List ℤ → ℤ}
  {e_input_codes_problem_a : List ℤ → ℝ}
  {e_input_codes_problem_mk_alignment : ℤ}
  {e_sz_G : ℤ}
  {e_sz_K : ℤ}
  {e_sz_GA : ℤ}
  {e_sz_N : ℤ}
  {e_sz_GB : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {cut_136 : ℤ → ℤ → ℤ}
  {cut_131 : ℤ → ℤ → ℤ}
  (H : CertHyps ctaidX iter_0 tid copy_700000_0 iter_1 p_0 ctaidZ ctaidY tmapDim_448_1 tmapDim_320_0 p_8 tmapBase_448 tmapStride_448_1 tmapDim_448_0 tmapStride_320_1 tmapBase_320 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_320_0 var_PtxSem_Symbolic_Var_tmapBox_320_1 var_PtxSem_Symbolic_Var_tmapSwizzle_320 var_PtxSem_Symbolic_Var_tmapBox_448_0 var_PtxSem_Symbolic_Var_tmapBox_448_1 var_PtxSem_Symbolic_Var_tmapSwizzle_448 tmapDim_320_1 e_sz_M e_input_codes_problem_b e_input_codes_problem_grouped_layout e_input_sfb e_input_sfa e_input_codes_problem_a e_input_codes_problem_mk_alignment e_sz_G e_sz_K e_sz_GA e_sz_N e_sz_GB mem_32 memReal_32 cut_136 cut_131)
include H


private lemma h_grouped_facts :
    let K : ℤ := ((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))
    let T : ℤ := iter_0 * (18446744073709551616 : ℤ)
    let c136 : ℤ := cut_136 K T
    let c131 : ℤ := cut_131 K T
    let rowOff : ℤ := (tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 224 else iter_1 * 32 + 16) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8
    let rowA : ℤ := c136 * 256 + rowOff
    let colB : ℤ := c131 * 128 + ((tid / 4) % 8 + ((copy_700000_0 / 2) % 4) * 8)
    (K % 18446744073709551616 = K) ∧
    (0 ≤ c136 ∧ c136 < (e_sz_M + 255) / 256) ∧
    (c136 = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) +
      (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) %
        (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))))) ∧
    (0 ≤ c131 ∧ c131 < 32) ∧
    (c131 = (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) /
        (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) ∧
    ((p_0 + c136 * 1024) % 18446744073709551616 = p_0 + c136 * 256 * 4) ∧
    (((c136 * 256) % 4294967296 * 4 + p_0) % 18446744073709551616 = p_0 + c136 * 256 * 4) ∧
    (toSigned .w32 (mem_32 (p_0 + c136 * 256 * 4)) = e_input_codes_problem_grouped_layout [c136 * 256]) ∧
    (e_input_codes_problem_grouped_layout [c136 * 256] = -1 ∨
      (0 ≤ e_input_codes_problem_grouped_layout [c136 * 256] ∧ e_input_codes_problem_grouped_layout [c136 * 256] < 4)) ∧
    (0 ≤ rowOff ∧ rowOff < 256) ∧
    (0 ≤ rowA ∧ rowA < e_sz_M) ∧
    (0 ≤ colB ∧ colB < 4096) ∧
    (tmapDim_320_0 = (e_sz_M + 3) / 4 * 4) ∧
    (tmapDim_448_1 = 32) ∧
    (e_sz_M < 2147483648) ∧
    (128 ≤ tid ∧ tid < 160) := by
  intro K T c136 c131 rowOff rowA colB
  have hK : K % 18446744073709551616 = K := by
    have := H.h_ctaidZ_lo; have := H.h_ctaidZ_hi
    have := H.h_ctaidX_lo; have := H.h_ctaidX_hi
    have := H.h_ctaidY_lo; have := H.h_ctaidY_hi
    dsimp only [K]; omega
  have hg := And.intro (And.intro H.h_guard_0 H.h_guard_11) H.h_guard_12
  have h23 := H.h_assert_23.resolve_left (not_not.mpr hg)
  have h24 := H.h_assert_24.resolve_left (not_not.mpr hg)
  have h26 := H.h_assert_26.resolve_left (not_not.mpr hg)
  have h27 := H.h_assert_27.resolve_left (not_not.mpr hg)
  have ha0 := H.h_assert_0; have ha1 := H.h_assert_1; have ha5 := H.h_assert_5; have ha6 := H.h_assert_6
  have ha22 := H.h_assert_22; have ha25 := H.h_assert_25
  rw [show (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % 18446744073709551616 = K from hK]
    at h23 h24 h26 h27 ha0 ha1 ha5 ha6 ha22 ha25
  have hp8 : p_8 = e_sz_M := H.h_pre_4
  have hc136_b : 0 ≤ c136 ∧ c136 < (e_sz_M + 255) / 256 := by
    have := H.h_pre_12; have := H.h_pre_13
    dsimp only [c136, K, T] at *; split_ifs at h26 h27 <;> omega
  have hc136_eq : c136 = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) +
      (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) %
        (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) := by
    have := H.h_pre_13; rw [hp8] at ha25
    dsimp only [c136, K, T] at *; split_ifs at ha25 <;> omega
  have hc131_b : 0 ≤ c131 ∧ c131 < 32 := by
    dsimp only [c131, K, T] at *; split_ifs at h23 h24 <;> omega
  have hc131_eq : c131 = (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) /
      (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) := by
    rw [hp8] at ha22
    dsimp only [c131, K, T] at *; split_ifs at ha22 <;> omega
  have hj_mem : c136 * 256 ∈ Finset.Ico (0 : ℤ) e_sz_M := by
    rw [Finset.mem_Ico]; have := H.h_pre_12; omega
  have h23p := H.h_pre_23 (c136 * 256) hj_mem
  have h1 := H.h_pre_1 (c136 * 256) hj_mem
  have h2 := H.h_pre_2 (c136 * 256) hj_mem
  have hG := H.h_pre_7
  have haddr1 : (p_0 + c136 * 1024) % 18446744073709551616 = p_0 + c136 * 256 * 4 := by
    have : p_0 + c136 * 1024 = p_0 + c136 * 256 * 4 := by ring
    rw [this]; exact Int.emod_eq_of_lt h23p.1 (by omega)
  have haddr2 : ((c136 * 256) % 4294967296 * 4 + p_0) % 18446744073709551616 = p_0 + c136 * 256 * 4 := by
    have := H.h_pre_13
    have hm1 : (c136 * 256) % 4294967296 = c136 * 256 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm1, show c136 * 256 * 4 + p_0 = p_0 + c136 * 256 * 4 by ring]
    exact Int.emod_eq_of_lt h23p.1 (by omega)
  have hrowOff : 0 ≤ rowOff ∧ rowOff < 256 := by
    have := H.h_iter_1_lo; have := H.h_iter_1_hi
    have := H.h_copy_700000_0_lo; have := H.h_copy_700000_0_hi
    dsimp only [rowOff]; split_ifs <;> omega
  have hMhi : e_sz_M < 2147483648 := by have := H.h_pre_13; omega
  have hrowA : 0 ≤ rowA ∧ rowA < e_sz_M := by
    have hiv0 := H.h_inView_0; have hiv1 := H.h_inView_1
    rw [show (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % 18446744073709551616 = K from hK] at hiv0 hiv1
    have hc_mod : (copy_700000_0 / 8) % 18446744073709551616 = copy_700000_0 / 8 := by
      have := H.h_copy_700000_0_lo; have := H.h_copy_700000_0_hi; omega
    rw [hc_mod] at hiv0 hiv1
    have hinner : (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) +
        ((((((cut_136 K T * (256 : ℤ)) + (((copy_700000_0 / (8 : ℤ) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) +
          (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) +
          ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) = rowA := by
      dsimp only [rowA, rowOff, c136]; ring
    rw [hinner] at hiv0 hiv1
    have hts := h_w_toSigned32_eq rowA (by dsimp only [rowA]; omega) (by dsimp only [rowA]; omega)
    rw [hts] at hiv0 hiv1
    have hmod64 : rowA % 18446744073709551616 = rowA := by dsimp only [rowA]; omega
    rw [hmod64] at hiv0 hiv1
    exact ⟨hiv0, hiv1⟩
  have hcolB : 0 ≤ colB ∧ colB < 4096 := by
    have := H.htid_lo; have := H.htid_hi
    have := H.h_copy_700000_0_lo; have := H.h_copy_700000_0_hi
    dsimp only [colB]; omega
  have ht320 : tmapDim_320_0 = (e_sz_M + 3) / 4 * 4 := by
    have h24p := H.h_pre_24 0 (by simp) 0 (by rw [Finset.mem_Ico]; have := H.h_pre_12; omega) 0 (by simp)
    have htd : Int.tdiv (e_sz_M + 3) 4 = (e_sz_M + 3) / 4 := by
      have := H.h_pre_12; rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
    rw [htd] at h24p; exact h24p.2.2.1.symm
  have ht448 : tmapDim_448_1 = 32 := by
    have h25p := H.h_pre_25 0 (by simp) 0 (by simp) 0 (by simp)
    exact h25p.2.2.2.symm
  have htid_b : (128 ≤ tid ∧ tid < 160) := by
    have := H.htid_lo; have := H.htid_hi; have := H.htid_guard; omega
  exact ⟨hK, hc136_b, hc136_eq, hc131_b, hc131_eq, haddr1, haddr2, h2.2, by rw [← hG] at h1; exact h1.1,
    hrowOff, hrowA, hcolB, ht320, ht448, hMhi, htid_b⟩

private lemma h_rawS_eq_canon :
    (let _s0 : ℤ := ((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment);
    let _s1 : ℤ := (if (_s0 < e_sz_M) then (e_input_codes_problem_grouped_layout [_s0]) else (-1 : ℤ));
    let _s2 : ℤ := (if (_s1 < (0 : ℤ)) then (0 : ℤ) else _s1);
    (if (((0 : ℤ) ≤ _s2) ∧ ((max (_s2) ((0 : ℤ))) < e_sz_G)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_K), (let _s3 : ℤ := ((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    let _s4 : ℤ := ((_s3 / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment);
    let _s5 : ℤ := (max ((if ((if (_s4 < e_sz_M) then (e_input_codes_problem_grouped_layout [_s4]) else (-1 : ℤ)) < (0 : ℤ)) then (0 : ℤ) else (if (_s4 < e_sz_M) then (e_input_codes_problem_grouped_layout [((_s3 / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment)]) else (-1 : ℤ)))) ((0 : ℤ)));
    let _s6 : ℤ := ((toSigned .w32 ((((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    (((e_input_codes_problem_a [_s3, j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((if (_s3 < (((e_sz_M + (3 : ℤ)) / (4 : ℤ)) * (4 : ℤ))) then (if (((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GA))) < ((max (0 : ℤ) ((e_sz_K + ((4 : ℤ) * e_sz_GA)) - (1 : ℤ))) / ((4 : ℤ) * e_sz_GA))) then (e_input_sfa [(0 : ℤ), _s3, ((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GA)))]) else (0 : ℤ)) else (0 : ℤ)) / (((256 : ℤ)) ^ (((j_0 / e_sz_GA) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ))))) * ((e_input_codes_problem_b [_s5, _s6, j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((if (_s6 < (((e_sz_N + (3 : ℤ)) / (4 : ℤ)) * (4 : ℤ))) then (if (((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GB))) < ((max (0 : ℤ) ((e_sz_K + ((4 : ℤ) * e_sz_GB)) - (1 : ℤ))) / ((4 : ℤ) * e_sz_GB))) then (e_input_sfb [_s5, _s6, ((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GB)))]) else (0 : ℤ)) else (0 : ℤ)) / (((256 : ℤ)) ^ (((j_0 / e_sz_GB) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ)))))))) else ((((0 : ℤ)) : ℤ) : ℝ))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)),
      e_input_codes_problem_a [
        cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256 +
        ((tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 224 else iter_1 * 32 + 16) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8), j_0] *
      Real.exp (Real.log ((2 : ℤ) : ℝ) *
        ((((e_input_sfa [0,
            cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256 +
            ((tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 224 else iter_1 * 32 + 16) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8), j_0 / 512] /
          ((256 : ℤ) ^ ((j_0 / 128) % 4).toNat)) % 256 - 127 : ℤ) : ℝ))) *
      (e_input_codes_problem_b [
        max (0 : ℤ) (e_input_codes_problem_grouped_layout [
          cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256]),
        cut_131 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 128 +
          ((tid / 4) % 8 + ((copy_700000_0 / 2) % 4) * 8), j_0] *
       Real.exp (Real.log ((2 : ℤ) : ℝ) *
        ((((e_input_sfb [
            max (0 : ℤ) (e_input_codes_problem_grouped_layout [
              cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256]),
            cut_131 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 128 +
              ((tid / 4) % 8 + ((copy_700000_0 / 2) % 4) * 8), j_0 / 512] /
          ((256 : ℤ) ^ ((j_0 / 128) % 4).toNat)) % 256 - 127 : ℤ) : ℝ))))) := by
  obtain ⟨hK, hc136_b, _, hc131_b, _, _, _, _, hgl_rng, hrowOff, hrowA, hcolB, _, _, hMhi, htid_b⟩ := h_grouped_facts H
  have hp3 := H.h_pre_3; have hp5 := H.h_pre_5; have hp6 := H.h_pre_6
  have hp7 := H.h_pre_7; have hp8 := H.h_pre_8; have hp9 := H.h_pre_9
  try dsimp only
  simp only [← hp3, ← hp5, ← hp6, ← hp7, ← hp8, ← hp9]
  set K : ℤ := ((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))
  set T : ℤ := iter_0 * (18446744073709551616 : ℤ)
  set c136 : ℤ := cut_136 K T
  set c131 : ℤ := cut_131 K T
  set rowOff : ℤ := (tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 224 else iter_1 * 32 + 16) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8
  set rowA : ℤ := c136 * 256 + rowOff
  set colB : ℤ := c131 * 128 + ((tid / 4) % 8 + ((copy_700000_0 / 2) % 4) * 8)
  have hrow_expr : toSigned .w32 ((((tid % 4 * 2 + copy_700000_0 % 2) +
      ((((cut_136 (K % 18446744073709551616) T * 256 +
        (((copy_700000_0 / 8) % 18446744073709551616 + iter_0) % 2 * -8)) +
        (if iter_0 % 2 = 0 then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) +
        ((if iter_0 % 2 = 0 then iter_1 * 32 else 0) * -1)) + 8))) % 4294967296) % 18446744073709551616 = rowA := by
    rw [hK]
    have hc8 : (copy_700000_0 / 8) % 18446744073709551616 = copy_700000_0 / 8 := by
      have hc0 := H.h_copy_700000_0_lo; have hc1 := H.h_copy_700000_0_hi; clear * - hc0 hc1; omega
    rw [hc8]
    have heq : (((tid % 4 * 2 + copy_700000_0 % 2) +
        ((((cut_136 K T * 256 + (copy_700000_0 / 8 + iter_0) % 2 * -8) +
          (if iter_0 % 2 = 0 then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) +
          (if iter_0 % 2 = 0 then iter_1 * 32 else 0) * -1) + 8))) = rowA := by
      dsimp only [rowA, rowOff, c136]; ring
    have hrowA_hi : rowA < 2147483648 := by clear * - hrowA hMhi; omega
    rw [heq, h_w_toSigned32_eq rowA hrowA.1 hrowA_hi]
    exact Int.emod_eq_of_lt hrowA.1 (by clear * - hrowA_hi; omega)
  have hcol_expr : ((toSigned .w32 ((((cut_131 (K % 18446744073709551616) T) * 128) +
      ((((tid / 4) % 18446744073709551616) % 8) +
        ((((copy_700000_0 / 2) % 18446744073709551616) % 4) * 8))) % 4294967296)) % 18446744073709551616) = colB := by
    rw [hK]
    have ht4 : (tid / 4) % 18446744073709551616 = tid / 4 := by clear * - htid_b; omega
    have hc2 : (copy_700000_0 / 2) % 18446744073709551616 = copy_700000_0 / 2 := by
      have hc0 := H.h_copy_700000_0_lo; have hc1 := H.h_copy_700000_0_hi; clear * - hc0 hc1; omega
    rw [ht4, hc2]
    change (toSigned .w32 (colB % 4294967296)) % 18446744073709551616 = colB
    rw [h_w_toSigned32_eq colB hcolB.1 (by clear * - hcolB; omega)]
    exact Int.emod_eq_of_lt hcolB.1 (by clear * - hcolB; omega)
  have hrow_div : rowA / 256 * 256 = c136 * 256 := by
    dsimp only [rowA]; clear * - hc136_b hrowOff; omega
  have hc136_ltM : c136 * 256 < e_sz_M := by clear * - hc136_b hrowOff hrowA; dsimp only [rowA] at hrowA; omega
  simp only [hrow_expr, hrow_div, if_pos hc136_ltM]
  have houter : (0 ≤ (if e_input_codes_problem_grouped_layout [c136 * 256] < 0 then 0 else e_input_codes_problem_grouped_layout [c136 * 256])) ∧
      max (if e_input_codes_problem_grouped_layout [c136 * 256] < 0 then 0 else e_input_codes_problem_grouped_layout [c136 * 256]) 0 < 4 := by
    clear * - hgl_rng; rcases hgl_rng with h | h <;> split_ifs <;> omega
  rw [if_pos houter]
  apply Finset.sum_congr rfl
  intro j_0 hj_0
  rw [Finset.mem_Ico] at hj_0
  try dsimp only
  simp only [hrow_expr, hrow_div, hcol_expr, if_pos hc136_ltM]
  have hgl_max : max (if e_input_codes_problem_grouped_layout [c136 * 256] < 0 then 0 else e_input_codes_problem_grouped_layout [c136 * 256]) 0 =
      max (0 : ℤ) (e_input_codes_problem_grouped_layout [c136 * 256]) := by
    clear * - hgl_rng; rcases hgl_rng with h | h <;> split_ifs <;> omega
  have hrow_pad : rowA < (e_sz_M + 3) / 4 * 4 := by clear * - hrowA; omega
  have hcol_pad : colB < (4096 + 3) / 4 * 4 := by clear * - hcolB; omega
  have hj_lt8 : j_0 / 512 < max (0 : ℤ) (4096 + 512 - 1) / 512 := by
    clear * - hj_0; norm_num only; omega
  rw [show (4 : ℤ) * 128 = 512 by norm_num]
  simp only [hgl_max, if_pos hrow_pad, if_pos hcol_pad, zero_add, if_pos hj_lt8]

private lemma h_normS_eq_canon :
    (if ((max ((if ((toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))) < (0 : ℤ)) then (0 : ℤ) else (toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))))) ((0 : ℤ))) < (4 : ℤ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((((e_input_codes_problem_b [(max ((if ((toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))) < (0 : ℤ)) then (0 : ℤ) else (toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))))) ((0 : ℤ))), (((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((if (((toSigned .w32 ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) + ((((8 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < (((e_sz_M + (3 : ℤ)) / (4 : ℤ)) * (4 : ℤ))) then (e_input_sfa [(0 : ℤ), ((toSigned .w32 ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) + ((((8 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) else (0 : ℤ)) / (((256 : ℤ)) ^ ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ))))) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((e_input_sfb [(max ((if ((toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))) < (0 : ℤ)) then (0 : ℤ) else (toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))))) ((0 : ℤ))), (((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) / (((256 : ℤ)) ^ ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ))))) * (e_input_codes_problem_a [((toSigned .w32 ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) + ((((8 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) else ((((0 : ℤ)) : ℤ) : ℝ)) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)),
      e_input_codes_problem_a [
        cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256 +
        ((tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 224 else iter_1 * 32 + 16) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8), j_0] *
      Real.exp (Real.log ((2 : ℤ) : ℝ) *
        ((((e_input_sfa [0,
            cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256 +
            ((tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 224 else iter_1 * 32 + 16) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8), j_0 / 512] /
          ((256 : ℤ) ^ ((j_0 / 128) % 4).toNat)) % 256 - 127 : ℤ) : ℝ))) *
      (e_input_codes_problem_b [
        max (0 : ℤ) (e_input_codes_problem_grouped_layout [
          cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256]),
        cut_131 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 128 +
          ((tid / 4) % 8 + ((copy_700000_0 / 2) % 4) * 8), j_0] *
       Real.exp (Real.log ((2 : ℤ) : ℝ) *
        ((((e_input_sfb [
            max (0 : ℤ) (e_input_codes_problem_grouped_layout [
              cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256]),
            cut_131 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 128 +
              ((tid / 4) % 8 + ((copy_700000_0 / 2) % 4) * 8), j_0 / 512] /
          ((256 : ℤ) ^ ((j_0 / 128) % 4).toNat)) % 256 - 127 : ℤ) : ℝ))))) := by
  obtain ⟨hK, hc136_b, hc136_eq, hc131_b, hc131_eq, _, _, hmem_gl, hgl_rng, hrowOff, hrowA, hcolB, _, _, hMhi, htid_b⟩ := h_grouped_facts H
  set K : ℤ := ((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))
  set T : ℤ := iter_0 * (18446744073709551616 : ℤ)
  set c136 : ℤ := cut_136 K T
  set c131 : ℤ := cut_131 K T
  set rowOff : ℤ := (tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 224 else iter_1 * 32 + 16) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8
  set rowA : ℤ := c136 * 256 + rowOff
  set colB : ℤ := c131 * 128 + ((tid / 4) % 8 + ((copy_700000_0 / 2) % 4) * 8)
  have hmem_eq : toSigned .w32 (mem_32 (((toSigned .w32 ((cut_136 (K % 18446744073709551616) T) % 4294967296)) % 18446744073709551616) * 1024 + p_0)) =
      e_input_codes_problem_grouped_layout [c136 * 256] := by
    rw [hK]
    have hc136_hi : c136 < 2147483648 := by clear * - hc136_b hMhi; omega
    rw [h_w_toSigned32_eq c136 hc136_b.1 hc136_hi, Int.emod_eq_of_lt hc136_b.1 (by clear * - hc136_hi; omega)]
    rw [show c136 * 1024 + p_0 = p_0 + c136 * 256 * 4 by ring]
    exact hmem_gl
  have hgl_max : max (if e_input_codes_problem_grouped_layout [c136 * 256] < 0 then 0 else e_input_codes_problem_grouped_layout [c136 * 256]) 0 =
      max (0 : ℤ) (e_input_codes_problem_grouped_layout [c136 * 256]) := by
    clear * - hgl_rng; rcases hgl_rng with h | h <;> split_ifs <;> omega
  have houter : max (0 : ℤ) (e_input_codes_problem_grouped_layout [c136 * 256]) < 4 := by
    clear * - hgl_rng; rcases hgl_rng with h | h <;> omega
  simp only [hmem_eq, hgl_max, if_pos houter]
  have hrow_expr : ((toSigned .w32 (((((cut_136 (K % 18446744073709551616) T) * 256 +
      (if iter_0 % 2 = 0 then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0)) +
      (((8 + tid % 4 * 2) + copy_700000_0 % 2) -
        (((copy_700000_0 / 8) % 18446744073709551616 % 2 + iter_0) % 2) * 8)) % 4294967296)) % 18446744073709551616) = rowA := by
    rw [hK]
    have hc8 : ((copy_700000_0 / 8) % 18446744073709551616 % 2 + iter_0) % 2 = (copy_700000_0 / 8 + iter_0) % 2 := by
      have hc0 := H.h_copy_700000_0_lo; have hc1 := H.h_copy_700000_0_hi; clear * - hc0 hc1; omega
    rw [hc8]
    have heq : (((cut_136 K T * 256 + (if iter_0 % 2 = 0 then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) -
        (if iter_0 % 2 = 0 then iter_1 * 32 else 0)) +
        (((8 + tid % 4 * 2) + copy_700000_0 % 2) - ((copy_700000_0 / 8 + iter_0) % 2) * 8)) = rowA := by
      dsimp only [rowA, rowOff, c136]; ring
    have hrowA_hi : rowA < 2147483648 := by clear * - hrowA hMhi; omega
    rw [heq, h_w_toSigned32_eq rowA hrowA.1 hrowA_hi]
    exact Int.emod_eq_of_lt hrowA.1 (by clear * - hrowA_hi; omega)
  have hcol_expr : ((((ctaidX + iter_0 * 148) % 256 /
      min 8 ((e_sz_M + 255) / 256 - (ctaidX + iter_0 * 148) / 256 * 8)) * 128) +
      (((((tid / 4) % 18446744073709551616) % 8) +
        ((((copy_700000_0 / 2) % 18446744073709551616) % 4) * 8)) % 18446744073709551616)) = colB := by
    rw [← hc131_eq]
    have hc0 := H.h_copy_700000_0_lo; have hc1 := H.h_copy_700000_0_hi
    dsimp only [colB]; clear * - htid_b hc0 hc1; omega
  have hrow_pad : rowA < (e_sz_M + 3) / 4 * 4 := by clear * - hrowA; omega
  apply Finset.sum_congr rfl
  intro j_0 hj_0
  rw [Finset.mem_Ico] at hj_0
  have h128 : (j_0 / 128) % 18446744073709551616 = j_0 / 128 := by clear * - hj_0; omega
  simp only [hrow_expr, hcol_expr, if_pos hrow_pad, h_w_j512_bits j_0 hj_0.1 hj_0.2, h128]
  ring

private lemma h_normK_eq_canon :
    (if (((0 : ℤ) ≤ (((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) + (((iter_0) % (2 : ℤ)) * (16 : ℤ))) + (232 : ℤ)) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ))))) ∧ ((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) + (((iter_0) % (2 : ℤ)) * (16 : ℤ))) + (232 : ℤ)) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ)))) < e_sz_M)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := (_s0 * (2048 : ℤ));
    let _s2 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ));
    let _s3 : ℤ := (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s4 : ℤ := ((_s2 % _s3) * (256 : ℤ));
    let _s5 : ℤ := (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ));
    let _s6 : ℤ := (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)));
    let _s7 : ℤ := (cut_136 (_s6) ((iter_0 * (18446744073709551616 : ℤ))));
    let _s8 : ℤ := (mem_32 (((p_0 + (_s7 * (1024 : ℤ))) % (18446744073709551616 : ℤ))));
    let _p9 : Prop := ((toSigned .w32 (_s8)) > (0 : ℤ));
    let _s10 : ℤ := (((if _p9 then (_s8 * (8 : ℤ)) else (0 : ℤ)) + (((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ));
    let _p11 : Prop := (((((_s10) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s10 < tmapDim_448_1));
    let _s12 : ℤ := (e_input_sfb [(if _p9 then _s8 else (0 : ℤ)), (((cut_131 (_s6) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + _s5), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]);
    let _s13 : ℤ := (if _p11 then (_s12 % (4294967296 : ℤ)) else (0 : ℤ));
    let _s14 : ℤ := (((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _p15 : Prop := (_s14 = (1 : ℤ));
    let _p16 : Prop := ((((iter_0 + iter_1)) % (2 : ℤ)) = (1 : ℤ));
    let _s17 : ℤ := (((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _p18 : Prop := (_s17 = (1 : ℤ));
    let _p19 : Prop := (_p16 ∧ _p18);
    let _s20 : ℤ := (_s7 * (256 : ℤ));
    let _s21 : ℤ := (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ));
    let _s22 : ℤ := (_s21 + (((iter_0) % (2 : ℤ)) * (16 : ℤ)));
    let _s23 : ℤ := ((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ));
    let _s24 : ℤ := (_s23 * (8 : ℤ));
    let _p25 : Prop := ((((iter_0 + iter_1)) % (2 : ℤ)) = (0 : ℤ));
    let _p26 : Prop := (_p25 ∧ _p18);
    let _s27 : ℤ := ((_s22 + (104 : ℤ)) - _s24);
    let _s28 : ℤ := (_s23 * (32 : ℤ));
    let _s29 : ℤ := ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ));
    let _s30 : ℤ := (_s17 * (64 : ℤ));
    let _p31 : Prop := ((_p15 ∧ ((_p19 ∧ ((_s20 + ((_s22 + (8 : ℤ)) - _s24)) < tmapDim_320_0)) ∨ ((¬ _p19) ∧ ((_p26 ∧ ((_s20 + ((_s22 + (40 : ℤ)) - _s24)) < tmapDim_320_0)) ∨ ((¬ _p26) ∧ ((_p16 ∧ ((_s20 + ((_s22 + (72 : ℤ)) - _s24)) < tmapDim_320_0)) ∨ (_p25 ∧ ((_s20 + _s27) < tmapDim_320_0)))))))) ∨ ((_s14 = (0 : ℤ)) ∧ (((_s20 + (((((((((((((((tid) % (4 : ℤ)) * (8 : ℤ)) + (((copy_700000_0) % (2 : ℤ)) * (4 : ℤ))) + (((iter_0) % (2 : ℤ)) * (64 : ℤ))) + (35 : ℤ)) - _s28) - (_s14 * (4 : ℤ))) - (_s17 * (2 : ℤ))) - (((iter_0 + iter_1)) % (2 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ))) + (((224 : ℤ) - _s29) - _s30)) < tmapDim_320_0)));
    let _s32 : ℤ := ((((((((BitVec.ofNat 64 (((((iter_0 + iter_1)) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (32 : ℤ)) + _s21) + (((((BitVec.ofNat 64 ((_s14) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (128 : ℤ))) + (((iter_0) % (2 : ℤ)) * (16 : ℤ)));
    let _s33 : ℤ := (((((BitVec.ofNat 64 ((_s17) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (64 : ℤ));
    let _s34 : ℤ := (if _p31 then ((e_input_sfa [(0 : ℤ), ((((_s32 + _s20) + _s33) + (8 : ℤ)) - _s24), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) % (4294967296 : ℤ)) else (0 : ℤ));
    ((((e_input_codes_problem_b [(max ((0 : ℤ)) ((e_input_codes_problem_grouped_layout [(_s1 + _s4)]))), (((_s2 / _s3) * (128 : ℤ)) + _s5), j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * ((((toSigned .w32 (((if ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s13) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s13) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((((_s13) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p11 then (_s12 % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ))))) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * ((((toSigned .w32 (((if ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s34) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s34) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((((_s34) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p31 then ((e_input_sfa [(0 : ℤ), ((if _p15 then ((_s27 - _s29) - _s30) else (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (((((((((0 : ℤ) - iter_1) + ((((35 : ℤ) + (((tid) % (4 : ℤ)) * (8 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (4 : ℤ))) - _s28)) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ)) + ((224 : ℤ) - (((iter_1) % (4 : ℤ)) * (32 : ℤ)))) else ((iter_1 / (4 : ℤ)) + (((_s21 + (((iter_1) % (4 : ℤ)) * (32 : ℤ))) + (151 : ℤ)) - _s24)))) + _s20), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ))))) * (e_input_codes_problem_a [(((((_s32 + _s1) + _s4) + _s33) + (8 : ℤ)) - _s24), j_0])))) else ((((0 : ℤ)) : ℤ) : ℝ)) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)),
      e_input_codes_problem_a [
        cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256 +
        ((tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 224 else iter_1 * 32 + 16) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8), j_0] *
      Real.exp (Real.log ((2 : ℤ) : ℝ) *
        ((((e_input_sfa [0,
            cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256 +
            ((tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 224 else iter_1 * 32 + 16) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8), j_0 / 512] /
          ((256 : ℤ) ^ ((j_0 / 128) % 4).toNat)) % 256 - 127 : ℤ) : ℝ))) *
      (e_input_codes_problem_b [
        max (0 : ℤ) (e_input_codes_problem_grouped_layout [
          cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256]),
        cut_131 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 128 +
          ((tid / 4) % 8 + ((copy_700000_0 / 2) % 4) * 8), j_0] *
       Real.exp (Real.log ((2 : ℤ) : ℝ) *
        ((((e_input_sfb [
            max (0 : ℤ) (e_input_codes_problem_grouped_layout [
              cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256]),
            cut_131 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 128 +
              ((tid / 4) % 8 + ((copy_700000_0 / 2) % 4) * 8), j_0 / 512] /
          ((256 : ℤ) ^ ((j_0 / 128) % 4).toNat)) % 256 - 127 : ℤ) : ℝ))))) := by
  obtain ⟨hK, hc136_b, hc136_eq, hc131_b, hc131_eq, haddr1, _, hmem_gl, hgl_rng, hrowOff, hrowA, hcolB, ht320, ht448, hMhi, htid_b⟩ := h_grouped_facts H
  have hc0 := H.h_copy_700000_0_lo; have hc1 := H.h_copy_700000_0_hi
  have hi10 := H.h_iter_1_lo; have hi11 := H.h_iter_1_hi
  set K : ℤ := ((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))
  set T : ℤ := iter_0 * (18446744073709551616 : ℤ)
  set c136 : ℤ := cut_136 K T
  set c131 : ℤ := cut_131 K T
  set rowOff : ℤ := (tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 224 else iter_1 * 32 + 16) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8
  set rowA : ℤ := c136 * 256 + rowOff
  set colB : ℤ := c131 * 128 + ((tid / 4) % 8 + ((copy_700000_0 / 2) % 4) * 8)
  have hro_all := h_w_row_off_site926 (iter_0 % 2) iter_1 (tid % 4) (copy_700000_0 % 2) (copy_700000_0 / 8)
    (by clear * -; omega) ⟨hi10, hi11⟩ (by clear * -; omega) (by clear * -; omega) (by clear * - hc0 hc1; omega)
  have hd_eq : (copy_700000_0 / 8 + iter_0) % 2 = (copy_700000_0 / 8 + iter_0 % 2) % 2 := by clear * -; omega
  have hd_eq2 : ((copy_700000_0 / 8) % 18446744073709551616 % 2 + iter_0) % 2 = (copy_700000_0 / 8 + iter_0 % 2) % 2 := by clear * - hc0 hc1; omega
  have hi01_eq : (iter_0 + iter_1) % 2 = (iter_0 % 2 + iter_1) % 2 := by clear * -; omega
  have hi02_eq : (iter_0 + (iter_1 / 2) % 18446744073709551616) % 2 = (iter_0 % 2 + iter_1 / 2) % 2 := by clear * - hi10 hi11; omega
  have hi04_eq : (iter_0 + (iter_1 / 4) % 18446744073709551616) % 2 = (iter_0 % 2 + iter_1 / 4) % 2 := by clear * - hi10 hi11; omega
  have hrowOff_eq : rowOff = (tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 224 else iter_1 * 32 + 16) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0 % 2) % 2) * 8 := by dsimp only [rowOff]; rw [hd_eq]
  have hc136_256 : (((ctaidX + iter_0 * 148) / 256) * 2048 +
      (((ctaidX + iter_0 * 148) % 256) % min 8 ((e_sz_M + 255) / 256 - (ctaidX + iter_0 * 148) / 256 * 8)) * 256) = c136 * 256 := by
    rw [hc136_eq]; ring
  have hcond_row : (((((ctaidX + iter_0 * 148) / 256 * 2048 +
      (ctaidX + iter_0 * 148) % 256 % min 8 ((e_sz_M + 255) / 256 - (ctaidX + iter_0 * 148) / 256 * 8) * 256) +
      ((((((((tid % 4 * 2 + copy_700000_0 % 2) % 18446744073709551616) + iter_0 % 2 * 16) + 232) -
        ((copy_700000_0 / 8) % 18446744073709551616 % 2 + iter_0) % 2 * 8) -
        (iter_0 + iter_1) % 2 * 32) -
        (iter_0 + (iter_1 / 2) % 18446744073709551616) % 2 * 64) -
        (iter_0 + (iter_1 / 4) % 18446744073709551616) % 2 * 128)))) = rowA := by
    rw [hc136_256, hd_eq2, hi01_eq, hi02_eq, hi04_eq]
    have hmt : (tid % 4 * 2 + copy_700000_0 % 2) % 18446744073709551616 = tid % 4 * 2 + copy_700000_0 % 2 := by clear * - htid_b hc0 hc1; omega
    rw [hmt]
    dsimp only [rowA]; rw [hrowOff_eq]; linarith only [hro_all.2.2.1]
  rw [hcond_row, if_pos hrowA]
  apply Finset.sum_congr rfl
  intro j_0 hj_0
  rw [Finset.mem_Ico] at hj_0
  extract_lets s0 s1 s2 s3 s4 s5 s6 s7 s8 p9 s10 p11 s12 s13 s14 p15 p16 s17 p18 p19 s20 s21 s22 s23 s24 p25 p26 s27 s28 s29 s30 p31 s32 s33 s34
  have hs14_grp : s1 + s4 = c136 * 256 := hc136_256
  have hs5_eq : s5 = (tid / 4) % 8 + ((copy_700000_0 / 2) % 4) * 8 := by
    dsimp only [s5]
    rw [show (tid / 4) % 18446744073709551616 = tid / 4 by clear * - htid_b; omega,
        show (copy_700000_0 / 2) % 18446744073709551616 = copy_700000_0 / 2 by clear * - hc0 hc1; omega]
    exact Int.emod_eq_of_lt (by clear * - htid_b hc0 hc1; omega) (by clear * - htid_b hc0 hc1; omega)
  have hb_col : s2 / s3 * 128 + s5 = colB := by
    rw [hs5_eq]; change ((ctaidX + iter_0 * 148) % 256 / min 8 ((e_sz_M + 255) / 256 - (ctaidX + iter_0 * 148) / 256 * 8)) * 128 + _ = colB
    rw [← hc131_eq]
  have hs7_eq : s7 = c136 := rfl
  have hs20_eq : s20 = c136 * 256 := rfl
  have hm_rng := H.h_mem_32_range (p_0 + c136 * 256 * 4)
  have hs8_eq : s8 = mem_32 (p_0 + c136 * 256 * 4) := by dsimp only [s8]; rw [hs7_eq, haddr1]
  have hsfb_grp : (if p9 then s8 else 0) = max (0 : ℤ) (e_input_codes_problem_grouped_layout [c136 * 256]) := by
    dsimp only [p9]; rw [hs8_eq]
    split_ifs with hpos
    · have hm_eq := h_w_toSigned32_pos_eq _ hm_rng.1 hm_rng.2 hpos
      rw [hmem_gl] at hpos; rw [← hm_eq, hmem_gl]; clear * - hpos hgl_rng; rcases hgl_rng with h | h <;> omega
    · rw [hmem_gl] at hpos; clear * - hpos hgl_rng; rcases hgl_rng with h | h <;> omega
  have hp11_true : p11 := by
    dsimp only [p11, s10, p9]; rw [hs8_eq, ht448]
    split_ifs with hpos
    · have hm_eq := h_w_toSigned32_pos_eq _ hm_rng.1 hm_rng.2 hpos
      have hm_lt4 : mem_32 (p_0 + c136 * 256 * 4) < 4 := by
        rw [← hm_eq, hmem_gl]; clear * - hgl_rng; rcases hgl_rng with h | h <;> omega
      clear * - hm_rng hm_lt4 hj_0; omega
    · clear * - hj_0; omega
  have hs12_eq : s12 = e_input_sfb [max (0 : ℤ) (e_input_codes_problem_grouped_layout [c136 * 256]), colB, j_0 / 512] := by
    dsimp only [s12]; rw [hsfb_grp, hs5_eq, h_w_j512_bits j_0 hj_0.1 hj_0.2]; try rfl
  have hs13_eq : s13 = e_input_sfb [max (0 : ℤ) (e_input_codes_problem_grouped_layout [c136 * 256]), colB, j_0 / 512] % 4294967296 := by
    dsimp only [s13]; rw [if_pos hp11_true, hs12_eq]
  have hs14_eq : s14 = (iter_0 % 2 + iter_1 / 4) % 2 := hi04_eq
  have hs17_eq : s17 = (iter_0 % 2 + iter_1 / 2) % 2 := hi02_eq
  have hs21_eq : s21 = tid % 4 * 2 + copy_700000_0 % 2 := by dsimp only [s21]; clear * - htid_b hc0 hc1; omega
  have hs22_eq : s22 = tid % 4 * 2 + copy_700000_0 % 2 + iter_0 % 2 * 16 := by dsimp only [s22]; rw [hs21_eq]
  have hs23_eq : s23 = (copy_700000_0 / 8 + iter_0 % 2) % 2 := hd_eq2
  have hs24_eq : s24 = (copy_700000_0 / 8 + iter_0 % 2) % 2 * 8 := by dsimp only [s24]; rw [hs23_eq]
  have hs27_eq : s27 = (tid % 4 * 2 + copy_700000_0 % 2 + iter_0 % 2 * 16 + 104) - (copy_700000_0 / 8 + iter_0 % 2) % 2 * 8 := by
    dsimp only [s27]; rw [hs22_eq, hs24_eq]
  have hs28_eq : s28 = (copy_700000_0 / 8 + iter_0 % 2) % 2 * 32 := by dsimp only [s28]; rw [hs23_eq]
  have hs29_eq : s29 = (iter_0 % 2 + iter_1) % 2 * 32 := by dsimp only [s29]; rw [hi01_eq]
  have hs30_eq : s30 = (iter_0 % 2 + iter_1 / 2) % 2 * 64 := by dsimp only [s30]; rw [hs17_eq]
  have hs32_eq : s32 = (1 - (iter_0 % 2 + iter_1) % 2) * 32 + (tid % 4 * 2 + copy_700000_0 % 2) + (1 - (iter_0 % 2 + iter_1 / 4) % 2) * 128 + iter_0 % 2 * 16 := by
    dsimp only [s32]; rw [hs14_eq, hs21_eq, hi01_eq, h_w_bv64_xor1 _ (by clear * -; omega) (by clear * -; omega), h_w_bv64_xor1 _ (by clear * -; omega) (by clear * -; omega)]
  have hs33_eq : s33 = (1 - (iter_0 % 2 + iter_1 / 2) % 2) * 64 := by
    dsimp only [s33]; rw [hs17_eq, h_w_bv64_xor1 _ (by clear * -; omega) (by clear * -; omega)]
  have hrow_a_bv : ((((s32 + s1) + s4) + s33) + 8) - s24 = rowA := by
    rw [hs32_eq, hs33_eq, hs24_eq]
    have hsum : ((((((1 - (iter_0 % 2 + iter_1) % 2) * 32 + (tid % 4 * 2 + copy_700000_0 % 2) +
        (1 - (iter_0 % 2 + iter_1 / 4) % 2) * 128 + iter_0 % 2 * 16) + s1) + s4) +
        (1 - (iter_0 % 2 + iter_1 / 2) % 2) * 64) + 8) - (copy_700000_0 / 8 + iter_0 % 2) % 2 * 8 =
      (s1 + s4) + ((1 - (iter_0 % 2 + iter_1) % 2) * 32 + (tid % 4 * 2 + copy_700000_0 % 2) +
        (1 - (iter_0 % 2 + iter_1 / 4) % 2) * 128 + iter_0 % 2 * 16 +
        (1 - (iter_0 % 2 + iter_1 / 2) % 2) * 64 + 8 - (copy_700000_0 / 8 + iter_0 % 2) % 2 * 8) := by ring
    rw [hsum, hs14_grp, hro_all.2.2.2.1]; dsimp only [rowA]; rw [hrowOff_eq]
  have hrow_sfa_bv : (((s32 + s20) + s33) + 8) - s24 = rowA := by
    rw [hs32_eq, hs33_eq, hs20_eq, hs24_eq]; dsimp only [rowA]; rw [hrowOff_eq]; linarith only [hro_all.2.2.2.1]
  have hrow_pad : rowA < tmapDim_320_0 := by rw [ht320]; clear * - hrowA; omega
  have hp31_true : p31 := by
    dsimp only [p31, p15, p19, p16, p18, p26, p25]
    rw [hs14_eq, hs17_eq, hs20_eq, hs22_eq, hs24_eq, hs27_eq, hs28_eq, hs29_eq, hs30_eq, hi01_eq]
    exact h_w_sfa_guard_nk_site926 (iter_0 % 2) iter_1 (tid % 4) (copy_700000_0 % 2) ((copy_700000_0 / 8 + iter_0 % 2) % 2) (c136 * 256) tmapDim_320_0
      (by clear * -; omega) ⟨hi10, hi11⟩ (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
      (by dsimp only [rowA] at hrow_pad; rw [hrowOff_eq] at hrow_pad; exact hrow_pad)
  have hs34_eq : s34 = e_input_sfa [0, rowA, j_0 / 512] % 4294967296 := by
    dsimp only [s34]; rw [if_pos hp31_true, hrow_sfa_bv, h_w_j512_bits j_0 hj_0.1 hj_0.2]
  have hsfa_inner_row : ((if p15 then (s27 - s29) - s30
      else if iter_0 % 2 = 0 then
        ((((0 - iter_1) + ((35 + tid % 4 * 8 + copy_700000_0 % 2 * 4) - s28)) % 4294967296 / 4) % 32) + (224 - iter_1 % 4 * 32)
      else (iter_1 / 4) + (((s21 + iter_1 % 4 * 32) + 151) - s24)) + s20) = rowA := by
    dsimp only [p15]; simp only [hs14_eq, hs20_eq, hs21_eq, hs24_eq, hs27_eq, hs28_eq, hs29_eq, hs30_eq]
    dsimp only [rowA]; rw [hrowOff_eq]; linarith only [hro_all.2.2.2.2]
  rw [hs14_grp, hb_col, hrow_a_bv, hs13_eq, if_pos hp11_true, hs12_eq, hs34_eq, if_pos hp31_true, hsfa_inner_row,
      h_w_j512_bits j_0 hj_0.1 hj_0.2]
  rw [h_w_byte_extract (e_input_sfb [max 0 (e_input_codes_problem_grouped_layout [c136 * 256]), colB, j_0 / 512]) j_0 hj_0.1 hj_0.2,
      h_w_byte_extract (e_input_sfa [0, rowA, j_0 / 512]) j_0 hj_0.1 hj_0.2]
  ring

private lemma h_kl_eq_canon :
    (if (((0 : ℤ) ≤ (((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((iter_0) % (2 : ℤ)) * (16 : ℤ))) + (232 : ℤ)) - (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ)))) ∧ ((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((iter_0) % (2 : ℤ)) * (16 : ℤ))) + (232 : ℤ)) - (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((8 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((512 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ));
    let _s2 : ℤ := (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s3 : ℤ := ((_s0 * (2048 : ℤ)) + ((_s1 % _s2) * (256 : ℤ)));
    let _s4 : ℤ := ((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ));
    let _s5 : ℤ := ((_s4 * (8 : ℤ)) % (4294967296 : ℤ));
    let _s6 : ℤ := (((((((copy_700000_0) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1048576 : ℤ)) % (18446744073709551616 : ℤ));
    let _s7 : ℤ := ((((((((((((((((BitVec.ofNat 32 ((((((((((iter_0) % (2 : ℤ)) * (244 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) + (8 : ℤ)) - _s5) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((_s6) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) / (65536 : ℤ))) % (32 : ℤ)) * (32 : ℤ)) + ((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((j_1) % (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (256 : ℤ))) - (1024 : ℤ)) % (4294967296 : ℤ))) / (32 : ℤ));
    let _s8 : ℤ := ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ));
    let _s9 : ℤ := (cut_136 (_s8) ((iter_0 * (18446744073709551616 : ℤ))));
    let _s10 : ℤ := (mem_32 ((((((_s9 * (256 : ℤ)) % (4294967296 : ℤ)) * (4 : ℤ)) + p_0) % (18446744073709551616 : ℤ))));
    let _p11 : Prop := ((toSigned .w32 (_s10)) > (0 : ℤ));
    let _s12 : ℤ := ((j_0 + (if _p11 then (_s10 * (8 : ℤ)) else (0 : ℤ))) % (4294967296 : ℤ));
    let _p13 : Prop := (((((_s12) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s12 < tmapDim_448_1));
    let _s14 : ℤ := (if _p11 then ((toSigned .w32 _s10) % (18446744073709551616 : ℤ)) else (0 : ℤ));
    let _s15 : ℤ := ((toSigned .w32 ((((((((BitVec.ofNat 32 (((((((((iter_0) % (2 : ℤ)) * (244 : ℤ)) + (232 : ℤ)) - (iter_1 * (32 : ℤ))) - _s5) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((_s6) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) / (65536 : ℤ))) % (32 : ℤ))) % (18446744073709551616 : ℤ));
    let _s16 : ℤ := ((toSigned .w32 ((((((((BitVec.ofNat 32 (((((((iter_1 * (32 : ℤ)) + (((iter_0) % (2 : ℤ)) * (244 : ℤ))) + (24 : ℤ)) - _s5) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((_s6) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) / (65536 : ℤ))) % (32 : ℤ))) % (18446744073709551616 : ℤ));
    let _s17 : ℤ := (((toSigned .w32 (((cut_131 (_s8) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) * (128 : ℤ)) % (18446744073709551616 : ℤ));
    let _s18 : ℤ := ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) - (32 : ℤ)) % (18446744073709551616 : ℤ));
    let _s19 : ℤ := (if _p13 then ((e_input_sfb [_s14, (((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then _s15 else _s16) + _s17) + _s18), j_0]) % (4294967296 : ℤ)) else (0 : ℤ));
    let _s20 : ℤ := (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ));
    let _s21 : ℤ := ((_s4 * (8 : ℤ)) % (18446744073709551616 : ℤ));
    let _s22 : ℤ := (((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _s23 : ℤ := (((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _s24 : ℤ := (((((((_s20 + (((iter_0) % (2 : ℤ)) * (16 : ℤ))) + (232 : ℤ)) - _s21) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - (_s22 * (64 : ℤ))) - (_s23 * (128 : ℤ))) % (18446744073709551616 : ℤ));
    let _p25 : Prop := (_s23 = (1 : ℤ));
    let _p26 : Prop := ((((iter_0 + iter_1)) % (2 : ℤ)) = (1 : ℤ));
    let _p27 : Prop := (_s22 = (1 : ℤ));
    let _p28 : Prop := (_p26 ∧ _p27);
    let _s29 : ℤ := ((_s9 * (256 : ℤ)) % (4294967296 : ℤ));
    let _s30 : ℤ := ((((_s29 + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) + (((iter_0) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ));
    let _p31 : Prop := (((((iter_0 + iter_1)) % (2 : ℤ)) = (0 : ℤ)) ∧ _p27);
    let _p32 : Prop := (_p26 ∧ (_s22 = (0 : ℤ)));
    let _s33 : ℤ := (((((tid) % (4 : ℤ)) * (8 : ℤ)) + (((copy_700000_0) % (2 : ℤ)) * (4 : ℤ))) % (4294967296 : ℤ));
    let _s34 : ℤ := ((_s4 * (32 : ℤ)) % (4294967296 : ℤ));
    let _p35 : Prop := ((_p25 ∧ ((_p28 ∧ ((((_s30 + (8 : ℤ)) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)) ∨ ((¬ _p28) ∧ ((_p31 ∧ ((((_s30 + (40 : ℤ)) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)) ∨ ((¬ _p31) ∧ ((_p32 ∧ ((((_s30 + (72 : ℤ)) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)) ∨ ((¬ _p32) ∧ ((((_s30 + (104 : ℤ)) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)))))))) ∨ ((_s23 = (0 : ℤ)) ∧ ((((((_s29 + (((((((((((_s33 + (((iter_0) % (2 : ℤ)) * (64 : ℤ))) + (35 : ℤ)) - _s34) - (_s23 * (4 : ℤ))) - (_s22 * (2 : ℤ))) - (((iter_0 + iter_1)) % (2 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ))) + (224 : ℤ)) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - (_s22 * (64 : ℤ))) % (4294967296 : ℤ)) < tmapDim_320_0)));
    let _s36 : ℤ := ((toSigned .w32 ((_s9) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    let _s37 : ℤ := ((_s36 * (256 : ℤ)) % (18446744073709551616 : ℤ));
    let _s38 : ℤ := (if _p35 then ((e_input_sfa [(0 : ℤ), (_s37 + _s24), j_0]) % (4294967296 : ℤ)) else (0 : ℤ));
    let _s39 : ℤ := (_s36 * (256 : ℤ));
    (((e_input_codes_problem_b [(max ((0 : ℤ)) ((e_input_codes_problem_grouped_layout [_s3]))), (((_s1 / _s2) * (128 : ℤ)) + (((((((BitVec.ofNat 32 ((((((((_s7 * (128 : ℤ)) + ((((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16384 : ℤ))) + ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) * (32768 : ℤ))) + ((j_1) % (128 : ℤ))) + (139264 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((((_s7) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (8192 : ℤ)) % (16384 : ℤ)) / (128 : ℤ))), ((j_1 + (j_0 * (512 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp ((((((toSigned .w32 (((if ((((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s19) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s19) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((_s19) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p13 then ((((e_input_sfb [_s14, (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then ((_s15 + _s17) + _s18) else ((_s16 + _s17) + _s18)), j_0]) % (4294967296 : ℤ))) % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ) * (Real.log (((((2 : ℤ)) : ℤ) : ℝ))))))) * ((e_input_codes_problem_a [(_s3 + _s24), ((j_1 + (j_0 * (512 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp ((((((toSigned .w32 (((if ((((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s38) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s38) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((_s38) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p35 then ((((e_input_sfa [(0 : ℤ), (if _p25 then (if _p28 then (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s37 + (((_s20 + (8 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s37 + (((_s20 + (24 : ℤ)) - _s21) % (18446744073709551616 : ℤ)))) else (if _p31 then (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s37 + (((_s20 + (40 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s37 + (((_s20 + (56 : ℤ)) - _s21) % (18446744073709551616 : ℤ)))) else (if _p32 then (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s37 + (((_s20 + (72 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s37 + (((_s20 + (88 : ℤ)) - _s21) % (18446744073709551616 : ℤ)))) else (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s37 + (((_s20 + (104 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s37 + (((_s20 + (120 : ℤ)) - _s21) % (18446744073709551616 : ℤ))))))) else (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then ((_s39 + ((toSigned .w32 ((((((((((_s33 + (35 : ℤ)) - ((iter_1) % (8 : ℤ))) - _s34) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) + (((224 : ℤ) - (((iter_1) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) else ((_s39 + ((toSigned .w32 ((((((((_s33 + ((iter_1) % (8 : ℤ))) + (92 : ℤ)) - _s34) % (4294967296 : ℤ))) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) + (((((iter_1) % (4 : ℤ)) * (32 : ℤ)) + (128 : ℤ)) % (18446744073709551616 : ℤ))))), j_0]) % (4294967296 : ℤ))) % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ) * (Real.log (((((2 : ℤ)) : ℤ) : ℝ))))))))))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((8 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((512 : ℤ)), ((((0 : ℤ)) : ℤ) : ℝ)))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)),
      e_input_codes_problem_a [
        cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256 +
        ((tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 224 else iter_1 * 32 + 16) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8), j_0] *
      Real.exp (Real.log ((2 : ℤ) : ℝ) *
        ((((e_input_sfa [0,
            cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256 +
            ((tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 224 else iter_1 * 32 + 16) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8), j_0 / 512] /
          ((256 : ℤ) ^ ((j_0 / 128) % 4).toNat)) % 256 - 127 : ℤ) : ℝ))) *
      (e_input_codes_problem_b [
        max (0 : ℤ) (e_input_codes_problem_grouped_layout [
          cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256]),
        cut_131 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 128 +
          ((tid / 4) % 8 + ((copy_700000_0 / 2) % 4) * 8), j_0] *
       Real.exp (Real.log ((2 : ℤ) : ℝ) *
        ((((e_input_sfb [
            max (0 : ℤ) (e_input_codes_problem_grouped_layout [
              cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256]),
            cut_131 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 128 +
              ((tid / 4) % 8 + ((copy_700000_0 / 2) % 4) * 8), j_0 / 512] /
          ((256 : ℤ) ^ ((j_0 / 128) % 4).toNat)) % 256 - 127 : ℤ) : ℝ))))) := by
  obtain ⟨hK, hc136_b, hc136_eq, hc131_b, hc131_eq, _, haddr2, hmem_gl, hgl_rng, hrowOff, hrowA, hcolB, ht320, ht448, hMhi, htid_b⟩ := h_grouped_facts H
  have hc0 := H.h_copy_700000_0_lo; have hc1 := H.h_copy_700000_0_hi
  have hi10 := H.h_iter_1_lo; have hi11 := H.h_iter_1_hi
  set K : ℤ := ((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))
  set T : ℤ := iter_0 * (18446744073709551616 : ℤ)
  set c136 : ℤ := cut_136 K T
  set c131 : ℤ := cut_131 K T
  set rowOff : ℤ := (tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 224 else iter_1 * 32 + 16) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8
  set rowA : ℤ := c136 * 256 + rowOff
  set colB : ℤ := c131 * 128 + ((tid / 4) % 8 + ((copy_700000_0 / 2) % 4) * 8)
  have hro_all := h_w_row_off_site926 (iter_0 % 2) iter_1 (tid % 4) (copy_700000_0 % 2) (copy_700000_0 / 8)
    (by clear * -; omega) ⟨hi10, hi11⟩ (by clear * -; omega) (by clear * -; omega) (by clear * - hc0 hc1; omega)
  have hd_eq : (copy_700000_0 / 8 + iter_0) % 2 = (copy_700000_0 / 8 + iter_0 % 2) % 2 := by clear * -; omega
  have hd_eq_kl : ((copy_700000_0 / 8) % 18446744073709551616 + iter_0) % 2 = (copy_700000_0 / 8 + iter_0 % 2) % 2 := by clear * - hc0 hc1; omega
  have hi01_eq : (iter_0 + iter_1) % 2 = (iter_0 % 2 + iter_1) % 2 := by clear * -; omega
  have hi02_eq : (iter_0 + (iter_1 / 2) % 18446744073709551616) % 2 = (iter_0 % 2 + iter_1 / 2) % 2 := by clear * - hi10 hi11; omega
  have hi04_eq : (iter_0 + (iter_1 / 4) % 18446744073709551616) % 2 = (iter_0 % 2 + iter_1 / 4) % 2 := by clear * - hi10 hi11; omega
  have hrowOff_eq : rowOff = (tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 224 else iter_1 * 32 + 16) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0 % 2) % 2) * 8 := by dsimp only [rowOff]; rw [hd_eq]
  have hc136_256 : (((ctaidX + iter_0 * 148) / 256) * 2048 +
      (((ctaidX + iter_0 * 148) % 256) % min 8 ((e_sz_M + 255) / 256 - (ctaidX + iter_0 * 148) / 256 * 8)) * 256) = c136 * 256 := by
    rw [hc136_eq]; ring
  have hrowOff_sub : (((((((tid % 4 * 2 + copy_700000_0 % 2) + iter_0 % 2 * 16) + 232) -
      ((copy_700000_0 / 8) % 18446744073709551616 + iter_0) % 2 * 8) -
      (iter_0 + iter_1) % 2 * 32) -
      (iter_0 + (iter_1 / 2) % 18446744073709551616) % 2 * 64) -
      (iter_0 + (iter_1 / 4) % 18446744073709551616) % 2 * 128) % 18446744073709551616 = rowOff := by
    rw [hd_eq_kl, hi01_eq, hi02_eq, hi04_eq]
    have heq : (((((((tid % 4 * 2 + copy_700000_0 % 2) + iter_0 % 2 * 16) + 232) -
        (copy_700000_0 / 8 + iter_0 % 2) % 2 * 8) -
        (iter_0 % 2 + iter_1) % 2 * 32) -
        (iter_0 % 2 + iter_1 / 2) % 2 * 64) -
        (iter_0 % 2 + iter_1 / 4) % 2 * 128) = rowOff := by
      rw [hrowOff_eq]; linarith only [hro_all.2.2.1]
    rw [heq]; exact Int.emod_eq_of_lt hrowOff.1 (by clear * - hrowOff; omega)
  have houter_row : (((ctaidX + iter_0 * 148) / 256 * 2048 +
      (ctaidX + iter_0 * 148) % 256 % min 8 ((e_sz_M + 255) / 256 - (ctaidX + iter_0 * 148) / 256 * 8) * 256) +
      (((((((tid % 4 * 2 + copy_700000_0 % 2) + iter_0 % 2 * 16) + 232) -
        ((copy_700000_0 / 8) % 18446744073709551616 + iter_0) % 2 * 8) -
        (iter_0 + iter_1) % 2 * 32) -
        (iter_0 + (iter_1 / 2) % 18446744073709551616) % 2 * 64) -
        (iter_0 + (iter_1 / 4) % 18446744073709551616) % 2 * 128) % 18446744073709551616) = rowA := by
    rw [hc136_256, hrowOff_sub]
  rw [houter_row, if_pos hrowA]
  apply h_w_sum_flatten_8_512
  intro j_0 hj0_lo hj0_hi j_1 hj1_lo hj1_hi
  extract_lets s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 p11 s12 p13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 p25 p26 p27 p28 s29 s30 p31 p32 s33 s34 p35 s36 s37 s38 s39
  have hs3 : s3 = c136 * 256 := hc136_256
  have hs1div : s1 / s2 = c131 := hc131_eq.symm
  have hs4 : s4 = (copy_700000_0 / 8 + iter_0 % 2) % 2 := hd_eq_kl
  have hs5 : s5 = ((copy_700000_0 / 8 + iter_0 % 2) % 2) * 8 := by dsimp only [s5]; rw [hs4]; clear * -; omega
  have hs6_b : ((copy_700000_0 / 4) % 18446744073709551616) % 2 = (copy_700000_0 / 4) % 2 := by clear * - hc0 hc1; omega
  have hs6_eq : s6 = ((copy_700000_0 / 4) % 2 * 1048576) % 18446744073709551616 := by dsimp only [s6]; rw [hs6_b]
  have hbv7 : (((BitVec.ofNat 32 (((((((iter_0 % 2 * 244 + (if iter_0 % 2 = 0 then 224 else iter_1 * 32 + 16)) + 8) -
        s5) - (if iter_0 % 2 = 0 then iter_1 * 32 else 0)) % 4294967296) % 4294967296).toNat) |||
      BitVec.ofNat 32 (s6 % 4294967296).toNat).toNat : ℤ) / 65536) % 32 =
      ((copy_700000_0 / 4) % 2) * 16 := by
    rw [hs6_eq, h_w_bv_or_1048576 _ _ (by rw [hs5]; clear * - hi10 hi11; split_ifs <;> omega) (by rw [hs5]; clear * - hi10 hi11; split_ifs <;> omega) (by clear * -; omega) (by clear * -; omega)]
  have hbv15 : (((BitVec.ofNat 32 ((((((iter_0 % 2 * 244 + 232) - iter_1 * 32) - s5) % 4294967296) % 4294967296).toNat) |||
      BitVec.ofNat 32 (s6 % 4294967296).toNat).toNat : ℤ) / 65536) % 32 =
      ((copy_700000_0 / 4) % 2) * 16 := by
    rw [hs6_eq, h_w_bv_or_1048576 _ _ (by rw [hs5]; clear * - hi10 hi11; omega) (by rw [hs5]; clear * - hi10 hi11; omega) (by clear * -; omega) (by clear * -; omega)]
  have hbv16 : (((BitVec.ofNat 32 ((((((iter_1 * 32 + iter_0 % 2 * 244) + 24) - s5) % 4294967296) % 4294967296).toNat) |||
      BitVec.ofNat 32 (s6 % 4294967296).toNat).toNat : ℤ) / 65536) % 32 =
      ((copy_700000_0 / 4) % 2) * 16 := by
    rw [hs6_eq, h_w_bv_or_1048576 _ _ (by rw [hs5]; clear * - hi10 hi11; omega) (by rw [hs5]; clear * - hi10 hi11; omega) (by clear * -; omega) (by clear * -; omega)]
  set colOff : ℤ := ((tid / 4) % 8 + ((copy_700000_0 / 2) % 4) * 8)
  have hcolOff_b : 0 ≤ colOff ∧ colOff < 128 := by dsimp only [colOff]; clear * - htid_b hc0 hc1; omega
  have hs7_eq : s7 = colOff := by
    dsimp only [s7]; rw [hbv7]
    rw [show (tid / 4) % 18446744073709551616 = tid / 4 by clear * - htid_b; omega,
        show (copy_700000_0 / 2) % 18446744073709551616 = copy_700000_0 / 2 by clear * - hc0 hc1; omega]
    try rw [show (tid / 32) % 18446744073709551616 = tid / 32 by clear * - htid_b; omega]
    dsimp only [colOff]; clear * - htid_b hc0 hc1 hj1_lo hj1_hi; omega
  have hb_col_kl : (s1 / s2 * 128 +
      ((((BitVec.ofNat 32 ((((((s7 * 128 + ((j_1 / 128) % 18446744073709551616 % 2) * 16384) +
          (j_1 / 256) % 18446744073709551616 * 32768) + j_1 % 128) + 139264) % 18446744073709551616) % 4294967296).toNat ^^^
        BitVec.ofNat 32 ((((s7 % 8 * 16) % 18446744073709551616) % 4294967296)).toNat).toNat : ℤ) + 8192) % 16384) / 128) = colB := by
    rw [hs1div, hs7_eq]
    try rw [show colOff % 128 = colOff by clear * - hcolOff_b; clear_value colOff; omega]
    have hA_mod : (((((colOff * 128 + ((j_1 / 128) % 18446744073709551616 % 2) * 16384) +
        (j_1 / 256) % 18446744073709551616 * 32768) + j_1 % 128) + 139264) % 18446744073709551616) =
        ((((colOff * 128 + ((j_1 / 128) % 2) * 16384) + (j_1 / 256) * 32768) + j_1 % 128) + 139264) := by
      rw [show (j_1 / 128) % 18446744073709551616 = j_1 / 128 by clear * - hj1_lo hj1_hi; omega,
          show (j_1 / 256) % 18446744073709551616 = j_1 / 256 by clear * - hj1_lo hj1_hi; omega]
      clear * - hcolOff_b hj1_lo hj1_hi; clear_value colOff; omega
    have hB_mod : (colOff % 8 * 16) % 18446744073709551616 = colOff % 8 * 16 := by clear * - hcolOff_b; clear_value colOff; omega
    rw [hA_mod, hB_mod, h_w_bv_xor_add8192_div128 _ _ (by clear * - hcolOff_b hj1_lo hj1_hi; clear_value colOff; omega) (by clear * - hcolOff_b hj1_lo hj1_hi; clear_value colOff; omega) (by clear * -; omega) (by clear * -; omega)]
    change c131 * 128 + _ = c131 * 128 + colOff
    congr 1; clear * - hcolOff_b hj1_lo hj1_hi; clear_value colOff; omega
  have hs8_eq : s8 = K := hK
  have hs9_eq : s9 = c136 := by dsimp only [s9]; rw [hs8_eq]
  have hs10_eq : s10 = mem_32 (p_0 + c136 * 256 * 4) := by dsimp only [s10]; rw [hs9_eq, haddr2]
  have hs15_eq : s15 = ((copy_700000_0 / 4) % 2) * 16 := by
    dsimp only [s15]; rw [hbv15]
    rw [show ((copy_700000_0 / 4) % 2) * 16 = (((copy_700000_0 / 4) % 2) * 16) % 4294967296 by clear * -; omega]
    rw [h_w_toSigned32_eq _ (by clear * -; omega) (by clear * -; omega)]; clear * -; omega
  have hs16_eq : s16 = ((copy_700000_0 / 4) % 2) * 16 := by
    dsimp only [s16]; rw [hbv16]
    rw [show ((copy_700000_0 / 4) % 2) * 16 = (((copy_700000_0 / 4) % 2) * 16) % 4294967296 by clear * -; omega]
    rw [h_w_toSigned32_eq _ (by clear * -; omega) (by clear * -; omega)]; clear * -; omega
  have hs17_eq : s17 = c131 * 128 := by
    dsimp only [s17]; rw [hs8_eq]
    have hc131_hi : c131 < 2147483648 := by clear * - hc131_b; omega
    rw [h_w_toSigned32_eq c131 hc131_b.1 hc131_hi]; exact Int.emod_eq_of_lt (by clear * - hc131_b; omega) (by clear * - hc131_b; omega)
  have hs18_eq : s18 = (tid / 4) % 8 + ((copy_700000_0 / 2) % 2) * 8 := by
    dsimp only [s18]; clear * - htid_b hc0 hc1; omega
  have hsfb_col_kl : ((((copy_700000_0 / 4) % 2) * 16 + c131 * 128) + ((tid / 4) % 8 + ((copy_700000_0 / 2) % 2) * 8)) = colB := by
    dsimp only [colB]; clear * - htid_b hc0 hc1; omega
  have hm_rng := H.h_mem_32_range (p_0 + c136 * 256 * 4)
  have hs14_eq : s14 = max (0 : ℤ) (e_input_codes_problem_grouped_layout [c136 * 256]) := by
    dsimp only [s14, p11]; rw [hs10_eq, hmem_gl]; clear * - hgl_rng; rcases hgl_rng with h | h <;> split_ifs <;> omega
  have hp13_true : p13 := by
    dsimp only [p13, s12, p11]; rw [hs10_eq, ht448]
    split_ifs with hpos
    · have hm_eq := h_w_toSigned32_pos_eq _ hm_rng.1 hm_rng.2 hpos
      have hm_lt4 : mem_32 (p_0 + c136 * 256 * 4) < 4 := by
        rw [← hm_eq, hmem_gl]; clear * - hgl_rng; rcases hgl_rng with h | h <;> omega
      clear * - hm_rng hm_lt4 hj0_lo hj0_hi; omega
    · clear * - hj0_lo hj0_hi; omega
  have hs19_eq : s19 = e_input_sfb [max (0 : ℤ) (e_input_codes_problem_grouped_layout [c136 * 256]), colB, j_0] % 4294967296 := by
    dsimp only [s19]; rw [if_pos hp13_true, hs14_eq, hs15_eq, hs16_eq, hs17_eq, hs18_eq, ite_self, hsfb_col_kl]
  have hs20_eq : s20 = tid % 4 * 2 + copy_700000_0 % 2 := by dsimp only [s20]; clear * - htid_b hc0 hc1; omega
  have hs21_eq : s21 = ((copy_700000_0 / 8 + iter_0 % 2) % 2) * 8 := by dsimp only [s21]; rw [hs4]; clear * -; omega
  have hs22_eq : s22 = (iter_0 % 2 + iter_1 / 2) % 2 := hi02_eq
  have hs23_eq : s23 = (iter_0 % 2 + iter_1 / 4) % 2 := hi04_eq
  have hs24_eq : s24 = rowOff := by
    dsimp only [s24]; rw [hs20_eq, hs21_eq, hs22_eq, hs23_eq, hi01_eq]
    have heq : (((((((tid % 4 * 2 + copy_700000_0 % 2) + iter_0 % 2 * 16) + 232) -
        (copy_700000_0 / 8 + iter_0 % 2) % 2 * 8) - (iter_0 % 2 + iter_1) % 2 * 32) -
        (iter_0 % 2 + iter_1 / 2) % 2 * 64) - (iter_0 % 2 + iter_1 / 4) % 2 * 128) = rowOff := by
      rw [hrowOff_eq]; linarith only [hro_all.2.2.1]
    rw [heq]; exact Int.emod_eq_of_lt hrowOff.1 (by clear * - hrowOff; omega)
  have hs36_eq : s36 = c136 := by
    dsimp only [s36]; rw [hs9_eq]
    have hc136_hi : c136 < 2147483648 := by clear * - hc136_b hMhi; omega
    rw [h_w_toSigned32_eq c136 hc136_b.1 hc136_hi]; exact Int.emod_eq_of_lt hc136_b.1 (by clear * - hc136_hi; omega)
  have hs37_eq : s37 = c136 * 256 := by dsimp only [s37]; rw [hs36_eq]; clear * - hc136_b hMhi; omega
  have hs39_eq : s39 = c136 * 256 := by dsimp only [s39]; rw [hs36_eq]
  have hs29_eq : s29 = c136 * 256 := by dsimp only [s29]; rw [hs9_eq]; clear * - hc136_b hMhi; omega
  have hs30_eq : s30 = c136 * 256 + tid % 4 * 2 + copy_700000_0 % 2 + iter_0 % 2 * 16 := by
    dsimp only [s30]; rw [hs29_eq]; clear * - hc136_b hMhi htid_b hc0 hc1; omega
  have hs33_eq : s33 = tid % 4 * 8 + copy_700000_0 % 2 * 4 := by dsimp only [s33]; clear * - htid_b hc0 hc1; omega
  have hs34_eq : s34 = ((copy_700000_0 / 8 + iter_0 % 2) % 2) * 32 := by dsimp only [s34]; rw [hs4]; clear * -; omega
  have hrow_pad : rowA < tmapDim_320_0 := by rw [ht320]; clear * - hrowA; omega
  have hp35_true : p35 := by
    dsimp only [p35, p25, p28, p26, p27, p31, p32]
    rw [hs22_eq, hs23_eq, hs29_eq, hs30_eq, hs33_eq, hs34_eq, hs5, hi01_eq]
    exact h_w_sfa_guard_kl_site926 (iter_0 % 2) iter_1 (tid % 4) (copy_700000_0 % 2) ((copy_700000_0 / 8 + iter_0 % 2) % 2) (c136 * 256) tmapDim_320_0
      (by clear * -; omega) ⟨hi10, hi11⟩ (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
      (by clear * - hc136_b; omega) (by clear * - hc136_b hMhi; omega)
      (by dsimp only [rowA] at hrow_pad; rw [hrowOff_eq] at hrow_pad; exact hrow_pad)
  have hs38_eq : s38 = e_input_sfa [0, rowA, j_0] % 4294967296 := by
    dsimp only [s38]; rw [if_pos hp35_true, hs37_eq, hs24_eq]
  have hsfa_kl_row :
      (if p25 then
        if p28 then (if iter_0 % 2 = 0 then s37 + ((s20 + 8) - s21) % 18446744073709551616 else s37 + ((s20 + 24) - s21) % 18446744073709551616)
        else if p31 then (if iter_0 % 2 = 0 then s37 + ((s20 + 40) - s21) % 18446744073709551616 else s37 + ((s20 + 56) - s21) % 18446744073709551616)
        else if p32 then (if iter_0 % 2 = 0 then s37 + ((s20 + 72) - s21) % 18446744073709551616 else s37 + ((s20 + 88) - s21) % 18446744073709551616)
        else (if iter_0 % 2 = 0 then s37 + ((s20 + 104) - s21) % 18446744073709551616 else s37 + ((s20 + 120) - s21) % 18446744073709551616)
      else if iter_0 % 2 = 0 then
        (s39 + toSigned .w32 ((((((((s33 + 35) - iter_1 % 8) - s34) % 4294967296) / 4) % 32) % 4294967296)) % 18446744073709551616) +
          (224 - iter_1 % 4 * 32) % 18446744073709551616
      else
        (s39 + toSigned .w32 ((((((s33 + iter_1 % 8) + 92) - s34) % 4294967296) / 4) % 4294967296) % 18446744073709551616) +
          (iter_1 % 4 * 32 + 128) % 18446744073709551616) = rowA := by
    dsimp only [p25, p28, p26, p27, p31, p32]
    simp only [hs20_eq, hs21_eq, hs22_eq, hs23_eq, hs33_eq, hs34_eq, hs37_eq, hs39_eq, hi01_eq]
    dsimp only [rowA]; rw [hrowOff_eq]
    exact h_w_sfa_kl_row_site926 (iter_0 % 2) iter_1 (tid % 4) (copy_700000_0 % 2) ((copy_700000_0 / 8 + iter_0 % 2) % 2) (c136 * 256)
      (by clear * -; omega) ⟨hi10, hi11⟩ (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
  have hsfb_kl_col : (if iter_0 % 2 = 0 then (s15 + s17) + s18 else (s16 + s17) + s18) = colB := by
    rw [hs15_eq, hs16_eq, hs17_eq, hs18_eq, ite_self, hsfb_col_kl]
  have hj_idx : (j_1 + j_0 * 512) % 18446744073709551616 = j_0 * 512 + j_1 := by clear * - hj0_lo hj0_hi hj1_lo hj1_hi; omega
  have hj_div512 : (j_0 * 512 + j_1) / 512 = j_0 := by clear * - hj0_lo hj0_hi hj1_lo hj1_hi; omega
  have hj_div128 : ((j_0 * 512 + j_1) / 128) % 4 = (j_1 / 128) % 4 := by clear * - hj0_lo hj0_hi hj1_lo hj1_hi; omega
  rw [hb_col_kl, hs3, hs24_eq, hs19_eq, hs38_eq, if_pos hp13_true, if_pos hp35_true, hs14_eq, hsfb_kl_col, hsfa_kl_row,
      hj_idx, hj_div512, hj_div128]
  rw [h_w_byte_extract_kl (e_input_sfb [max 0 (e_input_codes_problem_grouped_layout [c136 * 256]), colB, j_0]) j_1 hj1_lo hj1_hi,
      h_w_byte_extract_kl (e_input_sfa [0, rowA, j_0]) j_1 hj1_lo hj1_hi,
      mul_comm (_ : ℝ) (Real.log _), mul_comm (_ : ℝ) (Real.log _)]
  ring

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if (((0 : ℤ) ≤ (((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((iter_0) % (2 : ℤ)) * (16 : ℤ))) + (232 : ℤ)) - (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ)))) ∧ ((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((iter_0) % (2 : ℤ)) * (16 : ℤ))) + (232 : ℤ)) - (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((8 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((512 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ));
    let _s2 : ℤ := (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s3 : ℤ := ((_s0 * (2048 : ℤ)) + ((_s1 % _s2) * (256 : ℤ)));
    let _s4 : ℤ := ((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ));
    let _s5 : ℤ := ((_s4 * (8 : ℤ)) % (4294967296 : ℤ));
    let _s6 : ℤ := (((((((copy_700000_0) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1048576 : ℤ)) % (18446744073709551616 : ℤ));
    let _s7 : ℤ := ((((((((((((((((BitVec.ofNat 32 ((((((((((iter_0) % (2 : ℤ)) * (244 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) + (8 : ℤ)) - _s5) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((_s6) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) / (65536 : ℤ))) % (32 : ℤ)) * (32 : ℤ)) + ((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((j_1) % (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (256 : ℤ))) - (1024 : ℤ)) % (4294967296 : ℤ))) / (32 : ℤ));
    let _s8 : ℤ := ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ));
    let _s9 : ℤ := (cut_136 (_s8) ((iter_0 * (18446744073709551616 : ℤ))));
    let _s10 : ℤ := (mem_32 ((((((_s9 * (256 : ℤ)) % (4294967296 : ℤ)) * (4 : ℤ)) + p_0) % (18446744073709551616 : ℤ))));
    let _p11 : Prop := ((toSigned .w32 (_s10)) > (0 : ℤ));
    let _s12 : ℤ := ((j_0 + (if _p11 then (_s10 * (8 : ℤ)) else (0 : ℤ))) % (4294967296 : ℤ));
    let _p13 : Prop := (((((_s12) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s12 < tmapDim_448_1));
    let _s14 : ℤ := (if _p11 then ((toSigned .w32 _s10) % (18446744073709551616 : ℤ)) else (0 : ℤ));
    let _s15 : ℤ := ((toSigned .w32 ((((((((BitVec.ofNat 32 (((((((((iter_0) % (2 : ℤ)) * (244 : ℤ)) + (232 : ℤ)) - (iter_1 * (32 : ℤ))) - _s5) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((_s6) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) / (65536 : ℤ))) % (32 : ℤ))) % (18446744073709551616 : ℤ));
    let _s16 : ℤ := ((toSigned .w32 ((((((((BitVec.ofNat 32 (((((((iter_1 * (32 : ℤ)) + (((iter_0) % (2 : ℤ)) * (244 : ℤ))) + (24 : ℤ)) - _s5) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((_s6) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) / (65536 : ℤ))) % (32 : ℤ))) % (18446744073709551616 : ℤ));
    let _s17 : ℤ := (((toSigned .w32 (((cut_131 (_s8) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) * (128 : ℤ)) % (18446744073709551616 : ℤ));
    let _s18 : ℤ := ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) - (32 : ℤ)) % (18446744073709551616 : ℤ));
    let _s19 : ℤ := (if _p13 then ((e_input_sfb [_s14, (((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then _s15 else _s16) + _s17) + _s18), j_0]) % (4294967296 : ℤ)) else (0 : ℤ));
    let _s20 : ℤ := (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ));
    let _s21 : ℤ := ((_s4 * (8 : ℤ)) % (18446744073709551616 : ℤ));
    let _s22 : ℤ := (((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _s23 : ℤ := (((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _s24 : ℤ := (((((((_s20 + (((iter_0) % (2 : ℤ)) * (16 : ℤ))) + (232 : ℤ)) - _s21) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - (_s22 * (64 : ℤ))) - (_s23 * (128 : ℤ))) % (18446744073709551616 : ℤ));
    let _p25 : Prop := (_s23 = (1 : ℤ));
    let _p26 : Prop := ((((iter_0 + iter_1)) % (2 : ℤ)) = (1 : ℤ));
    let _p27 : Prop := (_s22 = (1 : ℤ));
    let _p28 : Prop := (_p26 ∧ _p27);
    let _s29 : ℤ := ((_s9 * (256 : ℤ)) % (4294967296 : ℤ));
    let _s30 : ℤ := ((((_s29 + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) + (((iter_0) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ));
    let _p31 : Prop := (((((iter_0 + iter_1)) % (2 : ℤ)) = (0 : ℤ)) ∧ _p27);
    let _p32 : Prop := (_p26 ∧ (_s22 = (0 : ℤ)));
    let _s33 : ℤ := (((((tid) % (4 : ℤ)) * (8 : ℤ)) + (((copy_700000_0) % (2 : ℤ)) * (4 : ℤ))) % (4294967296 : ℤ));
    let _s34 : ℤ := ((_s4 * (32 : ℤ)) % (4294967296 : ℤ));
    let _p35 : Prop := ((_p25 ∧ ((_p28 ∧ ((((_s30 + (8 : ℤ)) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)) ∨ ((¬ _p28) ∧ ((_p31 ∧ ((((_s30 + (40 : ℤ)) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)) ∨ ((¬ _p31) ∧ ((_p32 ∧ ((((_s30 + (72 : ℤ)) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)) ∨ ((¬ _p32) ∧ ((((_s30 + (104 : ℤ)) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)))))))) ∨ ((_s23 = (0 : ℤ)) ∧ ((((((_s29 + (((((((((((_s33 + (((iter_0) % (2 : ℤ)) * (64 : ℤ))) + (35 : ℤ)) - _s34) - (_s23 * (4 : ℤ))) - (_s22 * (2 : ℤ))) - (((iter_0 + iter_1)) % (2 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ))) + (224 : ℤ)) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - (_s22 * (64 : ℤ))) % (4294967296 : ℤ)) < tmapDim_320_0)));
    let _s36 : ℤ := ((toSigned .w32 ((_s9) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    let _s37 : ℤ := ((_s36 * (256 : ℤ)) % (18446744073709551616 : ℤ));
    let _s38 : ℤ := (if _p35 then ((e_input_sfa [(0 : ℤ), (_s37 + _s24), j_0]) % (4294967296 : ℤ)) else (0 : ℤ));
    let _s39 : ℤ := (_s36 * (256 : ℤ));
    (((e_input_codes_problem_b [(max ((0 : ℤ)) ((e_input_codes_problem_grouped_layout [_s3]))), (((_s1 / _s2) * (128 : ℤ)) + (((((((BitVec.ofNat 32 ((((((((_s7 * (128 : ℤ)) + ((((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16384 : ℤ))) + ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) * (32768 : ℤ))) + ((j_1) % (128 : ℤ))) + (139264 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((((_s7) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (8192 : ℤ)) % (16384 : ℤ)) / (128 : ℤ))), ((j_1 + (j_0 * (512 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp ((((((toSigned .w32 (((if ((((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s19) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s19) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((_s19) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p13 then ((((e_input_sfb [_s14, (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then ((_s15 + _s17) + _s18) else ((_s16 + _s17) + _s18)), j_0]) % (4294967296 : ℤ))) % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ) * (Real.log (((((2 : ℤ)) : ℤ) : ℝ))))))) * ((e_input_codes_problem_a [(_s3 + _s24), ((j_1 + (j_0 * (512 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp ((((((toSigned .w32 (((if ((((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s38) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s38) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((_s38) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p35 then ((((e_input_sfa [(0 : ℤ), (if _p25 then (if _p28 then (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s37 + (((_s20 + (8 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s37 + (((_s20 + (24 : ℤ)) - _s21) % (18446744073709551616 : ℤ)))) else (if _p31 then (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s37 + (((_s20 + (40 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s37 + (((_s20 + (56 : ℤ)) - _s21) % (18446744073709551616 : ℤ)))) else (if _p32 then (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s37 + (((_s20 + (72 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s37 + (((_s20 + (88 : ℤ)) - _s21) % (18446744073709551616 : ℤ)))) else (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s37 + (((_s20 + (104 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s37 + (((_s20 + (120 : ℤ)) - _s21) % (18446744073709551616 : ℤ))))))) else (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then ((_s39 + ((toSigned .w32 ((((((((((_s33 + (35 : ℤ)) - ((iter_1) % (8 : ℤ))) - _s34) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) + (((224 : ℤ) - (((iter_1) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) else ((_s39 + ((toSigned .w32 ((((((((_s33 + ((iter_1) % (8 : ℤ))) + (92 : ℤ)) - _s34) % (4294967296 : ℤ))) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) + (((((iter_1) % (4 : ℤ)) * (32 : ℤ)) + (128 : ℤ)) % (18446744073709551616 : ℤ))))), j_0]) % (4294967296 : ℤ))) % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ) * (Real.log (((((2 : ℤ)) : ℤ) : ℝ))))))))))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((8 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((512 : ℤ)), ((((0 : ℤ)) : ℤ) : ℝ)))) =
    (if (((0 : ℤ) ≤ (((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) + (((iter_0) % (2 : ℤ)) * (16 : ℤ))) + (232 : ℤ)) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ))))) ∧ ((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) + (((iter_0) % (2 : ℤ)) * (16 : ℤ))) + (232 : ℤ)) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ)))) < e_sz_M)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := (_s0 * (2048 : ℤ));
    let _s2 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ));
    let _s3 : ℤ := (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s4 : ℤ := ((_s2 % _s3) * (256 : ℤ));
    let _s5 : ℤ := (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ));
    let _s6 : ℤ := (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)));
    let _s7 : ℤ := (cut_136 (_s6) ((iter_0 * (18446744073709551616 : ℤ))));
    let _s8 : ℤ := (mem_32 (((p_0 + (_s7 * (1024 : ℤ))) % (18446744073709551616 : ℤ))));
    let _p9 : Prop := ((toSigned .w32 (_s8)) > (0 : ℤ));
    let _s10 : ℤ := (((if _p9 then (_s8 * (8 : ℤ)) else (0 : ℤ)) + (((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ));
    let _p11 : Prop := (((((_s10) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s10 < tmapDim_448_1));
    let _s12 : ℤ := (e_input_sfb [(if _p9 then _s8 else (0 : ℤ)), (((cut_131 (_s6) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + _s5), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]);
    let _s13 : ℤ := (if _p11 then (_s12 % (4294967296 : ℤ)) else (0 : ℤ));
    let _s14 : ℤ := (((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _p15 : Prop := (_s14 = (1 : ℤ));
    let _p16 : Prop := ((((iter_0 + iter_1)) % (2 : ℤ)) = (1 : ℤ));
    let _s17 : ℤ := (((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _p18 : Prop := (_s17 = (1 : ℤ));
    let _p19 : Prop := (_p16 ∧ _p18);
    let _s20 : ℤ := (_s7 * (256 : ℤ));
    let _s21 : ℤ := (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ));
    let _s22 : ℤ := (_s21 + (((iter_0) % (2 : ℤ)) * (16 : ℤ)));
    let _s23 : ℤ := ((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ));
    let _s24 : ℤ := (_s23 * (8 : ℤ));
    let _p25 : Prop := ((((iter_0 + iter_1)) % (2 : ℤ)) = (0 : ℤ));
    let _p26 : Prop := (_p25 ∧ _p18);
    let _s27 : ℤ := ((_s22 + (104 : ℤ)) - _s24);
    let _s28 : ℤ := (_s23 * (32 : ℤ));
    let _s29 : ℤ := ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ));
    let _s30 : ℤ := (_s17 * (64 : ℤ));
    let _p31 : Prop := ((_p15 ∧ ((_p19 ∧ ((_s20 + ((_s22 + (8 : ℤ)) - _s24)) < tmapDim_320_0)) ∨ ((¬ _p19) ∧ ((_p26 ∧ ((_s20 + ((_s22 + (40 : ℤ)) - _s24)) < tmapDim_320_0)) ∨ ((¬ _p26) ∧ ((_p16 ∧ ((_s20 + ((_s22 + (72 : ℤ)) - _s24)) < tmapDim_320_0)) ∨ (_p25 ∧ ((_s20 + _s27) < tmapDim_320_0)))))))) ∨ ((_s14 = (0 : ℤ)) ∧ (((_s20 + (((((((((((((((tid) % (4 : ℤ)) * (8 : ℤ)) + (((copy_700000_0) % (2 : ℤ)) * (4 : ℤ))) + (((iter_0) % (2 : ℤ)) * (64 : ℤ))) + (35 : ℤ)) - _s28) - (_s14 * (4 : ℤ))) - (_s17 * (2 : ℤ))) - (((iter_0 + iter_1)) % (2 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ))) + (((224 : ℤ) - _s29) - _s30)) < tmapDim_320_0)));
    let _s32 : ℤ := ((((((((BitVec.ofNat 64 (((((iter_0 + iter_1)) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (32 : ℤ)) + _s21) + (((((BitVec.ofNat 64 ((_s14) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (128 : ℤ))) + (((iter_0) % (2 : ℤ)) * (16 : ℤ)));
    let _s33 : ℤ := (((((BitVec.ofNat 64 ((_s17) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (64 : ℤ));
    let _s34 : ℤ := (if _p31 then ((e_input_sfa [(0 : ℤ), ((((_s32 + _s20) + _s33) + (8 : ℤ)) - _s24), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) % (4294967296 : ℤ)) else (0 : ℤ));
    ((((e_input_codes_problem_b [(max ((0 : ℤ)) ((e_input_codes_problem_grouped_layout [(_s1 + _s4)]))), (((_s2 / _s3) * (128 : ℤ)) + _s5), j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * ((((toSigned .w32 (((if ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s13) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s13) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((((_s13) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p11 then (_s12 % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ))))) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * ((((toSigned .w32 (((if ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s34) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s34) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((((_s34) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p31 then ((e_input_sfa [(0 : ℤ), ((if _p15 then ((_s27 - _s29) - _s30) else (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (((((((((0 : ℤ) - iter_1) + ((((35 : ℤ) + (((tid) % (4 : ℤ)) * (8 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (4 : ℤ))) - _s28)) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ)) + ((224 : ℤ) - (((iter_1) % (4 : ℤ)) * (32 : ℤ)))) else ((iter_1 / (4 : ℤ)) + (((_s21 + (((iter_1) % (4 : ℤ)) * (32 : ℤ))) + (151 : ℤ)) - _s24)))) + _s20), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ))))) * (e_input_codes_problem_a [(((((_s32 + _s1) + _s4) + _s33) + (8 : ℤ)) - _s24), j_0])))) else ((((0 : ℤ)) : ℤ) : ℝ)) :=
  (h_kl_eq_canon H).trans (h_normK_eq_canon H).symm

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if (((0 : ℤ) ≤ (((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) + (((iter_0) % (2 : ℤ)) * (16 : ℤ))) + (232 : ℤ)) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ))))) ∧ ((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) + (((iter_0) % (2 : ℤ)) * (16 : ℤ))) + (232 : ℤ)) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ)))) < e_sz_M)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := (_s0 * (2048 : ℤ));
    let _s2 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ));
    let _s3 : ℤ := (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s4 : ℤ := ((_s2 % _s3) * (256 : ℤ));
    let _s5 : ℤ := (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ));
    let _s6 : ℤ := (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)));
    let _s7 : ℤ := (cut_136 (_s6) ((iter_0 * (18446744073709551616 : ℤ))));
    let _s8 : ℤ := (mem_32 (((p_0 + (_s7 * (1024 : ℤ))) % (18446744073709551616 : ℤ))));
    let _p9 : Prop := ((toSigned .w32 (_s8)) > (0 : ℤ));
    let _s10 : ℤ := (((if _p9 then (_s8 * (8 : ℤ)) else (0 : ℤ)) + (((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ));
    let _p11 : Prop := (((((_s10) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s10 < tmapDim_448_1));
    let _s12 : ℤ := (e_input_sfb [(if _p9 then _s8 else (0 : ℤ)), (((cut_131 (_s6) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + _s5), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]);
    let _s13 : ℤ := (if _p11 then (_s12 % (4294967296 : ℤ)) else (0 : ℤ));
    let _s14 : ℤ := (((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _p15 : Prop := (_s14 = (1 : ℤ));
    let _p16 : Prop := ((((iter_0 + iter_1)) % (2 : ℤ)) = (1 : ℤ));
    let _s17 : ℤ := (((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _p18 : Prop := (_s17 = (1 : ℤ));
    let _p19 : Prop := (_p16 ∧ _p18);
    let _s20 : ℤ := (_s7 * (256 : ℤ));
    let _s21 : ℤ := (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ));
    let _s22 : ℤ := (_s21 + (((iter_0) % (2 : ℤ)) * (16 : ℤ)));
    let _s23 : ℤ := ((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ));
    let _s24 : ℤ := (_s23 * (8 : ℤ));
    let _p25 : Prop := ((((iter_0 + iter_1)) % (2 : ℤ)) = (0 : ℤ));
    let _p26 : Prop := (_p25 ∧ _p18);
    let _s27 : ℤ := ((_s22 + (104 : ℤ)) - _s24);
    let _s28 : ℤ := (_s23 * (32 : ℤ));
    let _s29 : ℤ := ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ));
    let _s30 : ℤ := (_s17 * (64 : ℤ));
    let _p31 : Prop := ((_p15 ∧ ((_p19 ∧ ((_s20 + ((_s22 + (8 : ℤ)) - _s24)) < tmapDim_320_0)) ∨ ((¬ _p19) ∧ ((_p26 ∧ ((_s20 + ((_s22 + (40 : ℤ)) - _s24)) < tmapDim_320_0)) ∨ ((¬ _p26) ∧ ((_p16 ∧ ((_s20 + ((_s22 + (72 : ℤ)) - _s24)) < tmapDim_320_0)) ∨ (_p25 ∧ ((_s20 + _s27) < tmapDim_320_0)))))))) ∨ ((_s14 = (0 : ℤ)) ∧ (((_s20 + (((((((((((((((tid) % (4 : ℤ)) * (8 : ℤ)) + (((copy_700000_0) % (2 : ℤ)) * (4 : ℤ))) + (((iter_0) % (2 : ℤ)) * (64 : ℤ))) + (35 : ℤ)) - _s28) - (_s14 * (4 : ℤ))) - (_s17 * (2 : ℤ))) - (((iter_0 + iter_1)) % (2 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ))) + (((224 : ℤ) - _s29) - _s30)) < tmapDim_320_0)));
    let _s32 : ℤ := ((((((((BitVec.ofNat 64 (((((iter_0 + iter_1)) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (32 : ℤ)) + _s21) + (((((BitVec.ofNat 64 ((_s14) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (128 : ℤ))) + (((iter_0) % (2 : ℤ)) * (16 : ℤ)));
    let _s33 : ℤ := (((((BitVec.ofNat 64 ((_s17) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (64 : ℤ));
    let _s34 : ℤ := (if _p31 then ((e_input_sfa [(0 : ℤ), ((((_s32 + _s20) + _s33) + (8 : ℤ)) - _s24), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) % (4294967296 : ℤ)) else (0 : ℤ));
    ((((e_input_codes_problem_b [(max ((0 : ℤ)) ((e_input_codes_problem_grouped_layout [(_s1 + _s4)]))), (((_s2 / _s3) * (128 : ℤ)) + _s5), j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * ((((toSigned .w32 (((if ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s13) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s13) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((((_s13) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p11 then (_s12 % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ))))) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * ((((toSigned .w32 (((if ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s34) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s34) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((((_s34) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p31 then ((e_input_sfa [(0 : ℤ), ((if _p15 then ((_s27 - _s29) - _s30) else (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (((((((((0 : ℤ) - iter_1) + ((((35 : ℤ) + (((tid) % (4 : ℤ)) * (8 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (4 : ℤ))) - _s28)) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ)) + ((224 : ℤ) - (((iter_1) % (4 : ℤ)) * (32 : ℤ)))) else ((iter_1 / (4 : ℤ)) + (((_s21 + (((iter_1) % (4 : ℤ)) * (32 : ℤ))) + (151 : ℤ)) - _s24)))) + _s20), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ))))) * (e_input_codes_problem_a [(((((_s32 + _s1) + _s4) + _s33) + (8 : ℤ)) - _s24), j_0])))) else ((((0 : ℤ)) : ℤ) : ℝ)) =
    (if ((max ((if ((toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))) < (0 : ℤ)) then (0 : ℤ) else (toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))))) ((0 : ℤ))) < (4 : ℤ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((((e_input_codes_problem_b [(max ((if ((toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))) < (0 : ℤ)) then (0 : ℤ) else (toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))))) ((0 : ℤ))), (((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((if (((toSigned .w32 ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) + ((((8 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < (((e_sz_M + (3 : ℤ)) / (4 : ℤ)) * (4 : ℤ))) then (e_input_sfa [(0 : ℤ), ((toSigned .w32 ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) + ((((8 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) else (0 : ℤ)) / (((256 : ℤ)) ^ ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ))))) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((e_input_sfb [(max ((if ((toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))) < (0 : ℤ)) then (0 : ℤ) else (toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))))) ((0 : ℤ))), (((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) / (((256 : ℤ)) ^ ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ))))) * (e_input_codes_problem_a [((toSigned .w32 ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) + ((((8 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) else ((((0 : ℤ)) : ℤ) : ℝ)) :=
  (h_normK_eq_canon H).trans (h_normS_eq_canon H).symm

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    (if ((max ((if ((toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))) < (0 : ℤ)) then (0 : ℤ) else (toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))))) ((0 : ℤ))) < (4 : ℤ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((((e_input_codes_problem_b [(max ((if ((toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))) < (0 : ℤ)) then (0 : ℤ) else (toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))))) ((0 : ℤ))), (((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((if (((toSigned .w32 ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) + ((((8 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < (((e_sz_M + (3 : ℤ)) / (4 : ℤ)) * (4 : ℤ))) then (e_input_sfa [(0 : ℤ), ((toSigned .w32 ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) + ((((8 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) else (0 : ℤ)) / (((256 : ℤ)) ^ ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ))))) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((e_input_sfb [(max ((if ((toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))) < (0 : ℤ)) then (0 : ℤ) else (toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))))) ((0 : ℤ))), (((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) / (((256 : ℤ)) ^ ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ))))) * (e_input_codes_problem_a [((toSigned .w32 ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) + ((((8 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) else ((((0 : ℤ)) : ℤ) : ℝ)) =
    (let _s0 : ℤ := ((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment);
    let _s1 : ℤ := (if (_s0 < e_sz_M) then (e_input_codes_problem_grouped_layout [_s0]) else (-1 : ℤ));
    let _s2 : ℤ := (if (_s1 < (0 : ℤ)) then (0 : ℤ) else _s1);
    (if (((0 : ℤ) ≤ _s2) ∧ ((max (_s2) ((0 : ℤ))) < e_sz_G)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_K), (let _s3 : ℤ := ((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    let _s4 : ℤ := ((_s3 / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment);
    let _s5 : ℤ := (max ((if ((if (_s4 < e_sz_M) then (e_input_codes_problem_grouped_layout [_s4]) else (-1 : ℤ)) < (0 : ℤ)) then (0 : ℤ) else (if (_s4 < e_sz_M) then (e_input_codes_problem_grouped_layout [((_s3 / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment)]) else (-1 : ℤ)))) ((0 : ℤ)));
    let _s6 : ℤ := ((toSigned .w32 ((((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    (((e_input_codes_problem_a [_s3, j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((if (_s3 < (((e_sz_M + (3 : ℤ)) / (4 : ℤ)) * (4 : ℤ))) then (if (((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GA))) < ((max (0 : ℤ) ((e_sz_K + ((4 : ℤ) * e_sz_GA)) - (1 : ℤ))) / ((4 : ℤ) * e_sz_GA))) then (e_input_sfa [(0 : ℤ), _s3, ((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GA)))]) else (0 : ℤ)) else (0 : ℤ)) / (((256 : ℤ)) ^ (((j_0 / e_sz_GA) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ))))) * ((e_input_codes_problem_b [_s5, _s6, j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((if (_s6 < (((e_sz_N + (3 : ℤ)) / (4 : ℤ)) * (4 : ℤ))) then (if (((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GB))) < ((max (0 : ℤ) ((e_sz_K + ((4 : ℤ) * e_sz_GB)) - (1 : ℤ))) / ((4 : ℤ) * e_sz_GB))) then (e_input_sfb [_s5, _s6, ((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GB)))]) else (0 : ℤ)) else (0 : ℤ)) / (((256 : ℤ)) ^ (((j_0 / e_sz_GB) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ)))))))) else ((((0 : ℤ)) : ℤ) : ℝ))) :=
  (h_normS_eq_canon H).trans (h_rawS_eq_canon H).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if (((0 : ℤ) ≤ (((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((iter_0) % (2 : ℤ)) * (16 : ℤ))) + (232 : ℤ)) - (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ)))) ∧ ((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((iter_0) % (2 : ℤ)) * (16 : ℤ))) + (232 : ℤ)) - (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((8 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((512 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ));
    let _s2 : ℤ := (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s3 : ℤ := ((_s0 * (2048 : ℤ)) + ((_s1 % _s2) * (256 : ℤ)));
    let _s4 : ℤ := ((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ));
    let _s5 : ℤ := ((_s4 * (8 : ℤ)) % (4294967296 : ℤ));
    let _s6 : ℤ := (((((((copy_700000_0) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1048576 : ℤ)) % (18446744073709551616 : ℤ));
    let _s7 : ℤ := ((((((((((((((((BitVec.ofNat 32 ((((((((((iter_0) % (2 : ℤ)) * (244 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) + (8 : ℤ)) - _s5) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((_s6) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) / (65536 : ℤ))) % (32 : ℤ)) * (32 : ℤ)) + ((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((j_1) % (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (256 : ℤ))) - (1024 : ℤ)) % (4294967296 : ℤ))) / (32 : ℤ));
    let _s8 : ℤ := ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ));
    let _s9 : ℤ := (cut_136 (_s8) ((iter_0 * (18446744073709551616 : ℤ))));
    let _s10 : ℤ := (mem_32 ((((((_s9 * (256 : ℤ)) % (4294967296 : ℤ)) * (4 : ℤ)) + p_0) % (18446744073709551616 : ℤ))));
    let _p11 : Prop := ((toSigned .w32 (_s10)) > (0 : ℤ));
    let _s12 : ℤ := ((j_0 + (if _p11 then (_s10 * (8 : ℤ)) else (0 : ℤ))) % (4294967296 : ℤ));
    let _p13 : Prop := (((((_s12) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s12 < tmapDim_448_1));
    let _s14 : ℤ := (if _p11 then ((toSigned .w32 _s10) % (18446744073709551616 : ℤ)) else (0 : ℤ));
    let _s15 : ℤ := ((toSigned .w32 ((((((((BitVec.ofNat 32 (((((((((iter_0) % (2 : ℤ)) * (244 : ℤ)) + (232 : ℤ)) - (iter_1 * (32 : ℤ))) - _s5) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((_s6) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) / (65536 : ℤ))) % (32 : ℤ))) % (18446744073709551616 : ℤ));
    let _s16 : ℤ := ((toSigned .w32 ((((((((BitVec.ofNat 32 (((((((iter_1 * (32 : ℤ)) + (((iter_0) % (2 : ℤ)) * (244 : ℤ))) + (24 : ℤ)) - _s5) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((_s6) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) / (65536 : ℤ))) % (32 : ℤ))) % (18446744073709551616 : ℤ));
    let _s17 : ℤ := (((toSigned .w32 (((cut_131 (_s8) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) * (128 : ℤ)) % (18446744073709551616 : ℤ));
    let _s18 : ℤ := ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) - (32 : ℤ)) % (18446744073709551616 : ℤ));
    let _s19 : ℤ := (if _p13 then ((e_input_sfb [_s14, (((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then _s15 else _s16) + _s17) + _s18), j_0]) % (4294967296 : ℤ)) else (0 : ℤ));
    let _s20 : ℤ := (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ));
    let _s21 : ℤ := ((_s4 * (8 : ℤ)) % (18446744073709551616 : ℤ));
    let _s22 : ℤ := (((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _s23 : ℤ := (((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _s24 : ℤ := (((((((_s20 + (((iter_0) % (2 : ℤ)) * (16 : ℤ))) + (232 : ℤ)) - _s21) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - (_s22 * (64 : ℤ))) - (_s23 * (128 : ℤ))) % (18446744073709551616 : ℤ));
    let _p25 : Prop := (_s23 = (1 : ℤ));
    let _p26 : Prop := ((((iter_0 + iter_1)) % (2 : ℤ)) = (1 : ℤ));
    let _p27 : Prop := (_s22 = (1 : ℤ));
    let _p28 : Prop := (_p26 ∧ _p27);
    let _s29 : ℤ := ((_s9 * (256 : ℤ)) % (4294967296 : ℤ));
    let _s30 : ℤ := ((((_s29 + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) + (((iter_0) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ));
    let _p31 : Prop := (((((iter_0 + iter_1)) % (2 : ℤ)) = (0 : ℤ)) ∧ _p27);
    let _p32 : Prop := (_p26 ∧ (_s22 = (0 : ℤ)));
    let _s33 : ℤ := (((((tid) % (4 : ℤ)) * (8 : ℤ)) + (((copy_700000_0) % (2 : ℤ)) * (4 : ℤ))) % (4294967296 : ℤ));
    let _s34 : ℤ := ((_s4 * (32 : ℤ)) % (4294967296 : ℤ));
    let _p35 : Prop := ((_p25 ∧ ((_p28 ∧ ((((_s30 + (8 : ℤ)) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)) ∨ ((¬ _p28) ∧ ((_p31 ∧ ((((_s30 + (40 : ℤ)) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)) ∨ ((¬ _p31) ∧ ((_p32 ∧ ((((_s30 + (72 : ℤ)) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)) ∨ ((¬ _p32) ∧ ((((_s30 + (104 : ℤ)) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)))))))) ∨ ((_s23 = (0 : ℤ)) ∧ ((((((_s29 + (((((((((((_s33 + (((iter_0) % (2 : ℤ)) * (64 : ℤ))) + (35 : ℤ)) - _s34) - (_s23 * (4 : ℤ))) - (_s22 * (2 : ℤ))) - (((iter_0 + iter_1)) % (2 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ))) + (224 : ℤ)) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - (_s22 * (64 : ℤ))) % (4294967296 : ℤ)) < tmapDim_320_0)));
    let _s36 : ℤ := ((toSigned .w32 ((_s9) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    let _s37 : ℤ := ((_s36 * (256 : ℤ)) % (18446744073709551616 : ℤ));
    let _s38 : ℤ := (if _p35 then ((e_input_sfa [(0 : ℤ), (_s37 + _s24), j_0]) % (4294967296 : ℤ)) else (0 : ℤ));
    let _s39 : ℤ := (_s36 * (256 : ℤ));
    (((e_input_codes_problem_b [(max ((0 : ℤ)) ((e_input_codes_problem_grouped_layout [_s3]))), (((_s1 / _s2) * (128 : ℤ)) + (((((((BitVec.ofNat 32 ((((((((_s7 * (128 : ℤ)) + ((((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16384 : ℤ))) + ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) * (32768 : ℤ))) + ((j_1) % (128 : ℤ))) + (139264 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((((_s7) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (8192 : ℤ)) % (16384 : ℤ)) / (128 : ℤ))), ((j_1 + (j_0 * (512 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp ((((((toSigned .w32 (((if ((((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s19) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s19) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((_s19) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p13 then ((((e_input_sfb [_s14, (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then ((_s15 + _s17) + _s18) else ((_s16 + _s17) + _s18)), j_0]) % (4294967296 : ℤ))) % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ) * (Real.log (((((2 : ℤ)) : ℤ) : ℝ))))))) * ((e_input_codes_problem_a [(_s3 + _s24), ((j_1 + (j_0 * (512 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp ((((((toSigned .w32 (((if ((((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s38) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s38) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((_s38) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p35 then ((((e_input_sfa [(0 : ℤ), (if _p25 then (if _p28 then (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s37 + (((_s20 + (8 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s37 + (((_s20 + (24 : ℤ)) - _s21) % (18446744073709551616 : ℤ)))) else (if _p31 then (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s37 + (((_s20 + (40 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s37 + (((_s20 + (56 : ℤ)) - _s21) % (18446744073709551616 : ℤ)))) else (if _p32 then (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s37 + (((_s20 + (72 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s37 + (((_s20 + (88 : ℤ)) - _s21) % (18446744073709551616 : ℤ)))) else (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s37 + (((_s20 + (104 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s37 + (((_s20 + (120 : ℤ)) - _s21) % (18446744073709551616 : ℤ))))))) else (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then ((_s39 + ((toSigned .w32 ((((((((((_s33 + (35 : ℤ)) - ((iter_1) % (8 : ℤ))) - _s34) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) + (((224 : ℤ) - (((iter_1) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) else ((_s39 + ((toSigned .w32 ((((((((_s33 + ((iter_1) % (8 : ℤ))) + (92 : ℤ)) - _s34) % (4294967296 : ℤ))) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) + (((((iter_1) % (4 : ℤ)) * (32 : ℤ)) + (128 : ℤ)) % (18446744073709551616 : ℤ))))), j_0]) % (4294967296 : ℤ))) % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ) * (Real.log (((((2 : ℤ)) : ℤ) : ℝ))))))))))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((8 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((512 : ℤ)), ((((0 : ℤ)) : ℤ) : ℝ)))) =
    (let _s0 : ℤ := ((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment);
    let _s1 : ℤ := (if (_s0 < e_sz_M) then (e_input_codes_problem_grouped_layout [_s0]) else (-1 : ℤ));
    let _s2 : ℤ := (if (_s1 < (0 : ℤ)) then (0 : ℤ) else _s1);
    (if (((0 : ℤ) ≤ _s2) ∧ ((max (_s2) ((0 : ℤ))) < e_sz_G)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_K), (let _s3 : ℤ := ((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (224 : ℤ) else ((iter_1 * (32 : ℤ)) + (16 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    let _s4 : ℤ := ((_s3 / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment);
    let _s5 : ℤ := (max ((if ((if (_s4 < e_sz_M) then (e_input_codes_problem_grouped_layout [_s4]) else (-1 : ℤ)) < (0 : ℤ)) then (0 : ℤ) else (if (_s4 < e_sz_M) then (e_input_codes_problem_grouped_layout [((_s3 / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment)]) else (-1 : ℤ)))) ((0 : ℤ)));
    let _s6 : ℤ := ((toSigned .w32 ((((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    (((e_input_codes_problem_a [_s3, j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((if (_s3 < (((e_sz_M + (3 : ℤ)) / (4 : ℤ)) * (4 : ℤ))) then (if (((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GA))) < ((max (0 : ℤ) ((e_sz_K + ((4 : ℤ) * e_sz_GA)) - (1 : ℤ))) / ((4 : ℤ) * e_sz_GA))) then (e_input_sfa [(0 : ℤ), _s3, ((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GA)))]) else (0 : ℤ)) else (0 : ℤ)) / (((256 : ℤ)) ^ (((j_0 / e_sz_GA) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ))))) * ((e_input_codes_problem_b [_s5, _s6, j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((if (_s6 < (((e_sz_N + (3 : ℤ)) / (4 : ℤ)) * (4 : ℤ))) then (if (((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GB))) < ((max (0 : ℤ) ((e_sz_K + ((4 : ℤ) * e_sz_GB)) - (1 : ℤ))) / ((4 : ℤ) * e_sz_GB))) then (e_input_sfb [_s5, _s6, ((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GB)))]) else (0 : ℤ)) else (0 : ℤ)) / (((256 : ℤ)) ^ (((j_0 / e_sz_GB) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ)))))))) else ((((0 : ℤ)) : ℤ) : ℝ))) :=
  (h_kl_eq_canon H).trans (h_rawS_eq_canon H).symm

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 0)
  let n3 : SymTerm := SymTerm.const (148)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n1 n4
  let n6 : SymTerm := SymTerm.const (256)
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n5 n6
  let n8 : SymTerm := SymTerm.const (2048)
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n7 n8
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n5 n6
  let n11 : SymTerm := SymTerm.const (8)
  let n12 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.M" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n13 : SymTerm := SymTerm.const (255)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n12 n13
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n14 n6
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n7 n11
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n15 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.min) (PtxSem.Symbolic.ZTy.int)) n11 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n10 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n19 n6
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n9 n20
  let n22 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n23 : SymTerm := SymTerm.const (3)
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n22 n23
  let n25 : SymTerm := SymTerm.const (2)
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n24 n25
  let n27 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.copyIndex 700000 0)
  let n28 : SymTerm := SymTerm.const (1)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n27 n28
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n26 n29
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n2 n28
  let n32 : SymTerm := SymTerm.const (16)
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n31 n32
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n30 n33
  let n35 : SymTerm := SymTerm.const (232)
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n34 n35
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n27 n23
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n37 n28
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n38 n2
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n39 n28
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n40 n11
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n36 n41
  let n43 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 1)
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n2 n43
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n44 n28
  let n46 : SymTerm := SymTerm.const (32)
  let n47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n45 n46
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n42 n47
  let n49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n43 n28
  let n50 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n2 n49
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n50 n28
  let n52 : SymTerm := SymTerm.const (64)
  let n53 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n51 n52
  let n54 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n48 n53
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n43 n25
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n2 n55
  let n57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n56 n28
  let n58 : SymTerm := SymTerm.const (128)
  let n59 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n57 n58
  let n60 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n54 n59
  let n61 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n21 n60
  let n62 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n0 n61
  let n63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n61 n12
  let n64 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n62 n63
  let n65 : SymTerm := SymTerm.const (4096)
  let n66 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n21 n0
  let n67 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.codes.problem.grouped_layout" (PtxSem.Symbolic.SpecElemTy.int)) n66
  let n68 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.max) (PtxSem.Symbolic.ZTy.int)) n0 n67
  let n69 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n10 n18
  let n70 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n69 n58
  let n71 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n22 n25
  let n72 : SymTerm := SymTerm.const (7)
  let n73 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n71 n72
  let n74 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n27 n28
  let n75 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n74 n23
  let n76 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n75 n11
  let n77 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n73 n76
  let n78 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n70 n77
  let n79 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n80 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n79 n0
  let n81 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n78 n80
  let n82 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n68 n81
  let n83 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.codes.problem.b" (PtxSem.Symbolic.SpecElemTy.real)) n82
  let n84 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n25
  let n85 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.log)) n84
  let n86 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n79 n72
  let n87 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n86 n28
  let n88 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n79 n11
  let n89 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n88 n28
  let n90 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 0 (PtxSem.Semantics.Width.w64))
  let n91 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n92 : SymTerm := SymTerm.const (140737488355328)
  let n93 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n91 n92
  let n94 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n93 n1
  let n95 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n96 : SymTerm := SymTerm.const (2147483648)
  let n97 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n95 n96
  let n98 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n94 n97
  let n99 : SymTerm := SymTerm.const (18446744073709551616)
  let n100 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n99
  let n101 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 136 (PtxSem.Semantics.Width.w32)) n98 n100
  let n102 : SymTerm := SymTerm.const (1024)
  let n103 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n101 n102
  let n104 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n90 n103
  let n105 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n104
  let n106 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.gt)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n105 n0
  let n107 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n105 n23
  let n108 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n106 n107 n0
  let n109 : SymTerm := SymTerm.const (9)
  let n110 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n79 n109
  let n111 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n108 n110
  let n112 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n111 n96
  let n113 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n112 n0
  let n114 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tmapDim 448 1)
  let n115 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n111 n114
  let n116 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n113 n115
  let n117 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n106 n105 n0
  let n118 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 131 (PtxSem.Semantics.Width.w16)) n98 n100
  let n119 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n118 n58
  let n120 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n119 n77
  let n121 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n110 n28
  let n122 : SymTerm := SymTerm.const (11)
  let n123 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n79 n122
  let n124 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n123 n28
  let n125 : SymTerm := SymTerm.const (4)
  let n126 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n124 n125
  let n127 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n121 n126
  let n128 : SymTerm := SymTerm.const (10)
  let n129 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n79 n128
  let n130 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n129 n28
  let n131 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n130 n25
  let n132 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n127 n131
  let n133 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n132 n0
  let n134 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n120 n133
  let n135 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n117 n134
  let n136 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.sfb" (PtxSem.Symbolic.SpecElemTy.nat)) n135
  let n137 : SymTerm := SymTerm.const (4294967296)
  let n138 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n136 n137
  let n139 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n116 n138 n0
  let n140 : SymTerm := SymTerm.const (24)
  let n141 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n139 n140
  let n142 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n139 n11
  let n143 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n142 n13
  let n144 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n89 n141 n143
  let n145 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n139 n32
  let n146 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n145 n13
  let n147 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n136 n6
  let n148 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n116 n147 n0
  let n149 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n89 n146 n148
  let n150 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n87 n144 n149
  let n151 : SymTerm := SymTerm.const (127)
  let n152 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n150 n151
  let n153 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n152
  let n154 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n153
  let n155 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n85 n154
  let n156 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n155
  let n157 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n83 n156
  let n158 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n57 n28
  let n159 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n45 n28
  let n160 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n51 n28
  let n161 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n159 n160
  let n162 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n101 n6
  let n163 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n34 n11
  let n164 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n163 n41
  let n165 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n162 n164
  let n166 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tmapDim 320 0)
  let n167 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n165 n166
  let n168 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n161 n167
  let n169 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n161
  let n170 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n45 n0
  let n171 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n170 n160
  let n172 : SymTerm := SymTerm.const (40)
  let n173 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n34 n172
  let n174 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n173 n41
  let n175 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n162 n174
  let n176 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n175 n166
  let n177 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n171 n176
  let n178 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n171
  let n179 : SymTerm := SymTerm.const (72)
  let n180 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n34 n179
  let n181 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n180 n41
  let n182 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n162 n181
  let n183 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n182 n166
  let n184 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n159 n183
  let n185 : SymTerm := SymTerm.const (104)
  let n186 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n34 n185
  let n187 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n186 n41
  let n188 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n162 n187
  let n189 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n188 n166
  let n190 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n170 n189
  let n191 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n184 n190
  let n192 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n178 n191
  let n193 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n177 n192
  let n194 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n169 n193
  let n195 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n168 n194
  let n196 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n158 n195
  let n197 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n57 n0
  let n198 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n24 n11
  let n199 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n29 n125
  let n200 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n198 n199
  let n201 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n31 n52
  let n202 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n200 n201
  let n203 : SymTerm := SymTerm.const (35)
  let n204 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n202 n203
  let n205 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n40 n46
  let n206 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n204 n205
  let n207 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n57 n125
  let n208 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n206 n207
  let n209 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n51 n25
  let n210 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n208 n209
  let n211 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n210 n45
  let n212 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n211 n25
  let n213 : SymTerm := SymTerm.const (31)
  let n214 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n212 n213
  let n215 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n162 n214
  let n216 : SymTerm := SymTerm.const (224)
  let n217 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n216 n47
  let n218 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n217 n53
  let n219 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n215 n218
  let n220 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n219 n166
  let n221 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n197 n220
  let n222 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n196 n221
  let n223 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.xor)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n45 n28
  let n224 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n223 n46
  let n225 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n224 n30
  let n226 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.xor)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n57 n28
  let n227 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n226 n58
  let n228 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n225 n227
  let n229 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n228 n33
  let n230 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n229 n162
  let n231 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.xor)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n51 n28
  let n232 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n231 n52
  let n233 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n230 n232
  let n234 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n233 n11
  let n235 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n234 n41
  let n236 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n235 n133
  let n237 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n236
  let n238 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.sfa" (PtxSem.Symbolic.SpecElemTy.nat)) n237
  let n239 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n238 n137
  let n240 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n222 n239 n0
  let n241 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n240 n140
  let n242 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n240 n11
  let n243 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n242 n13
  let n244 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n89 n241 n243
  let n245 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n240 n32
  let n246 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n245 n13
  let n247 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n187 n47
  let n248 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n247 n53
  let n249 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n31 n0
  let n250 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n0 n43
  let n251 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n203 n198
  let n252 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n251 n199
  let n253 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n252 n205
  let n254 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n250 n253
  let n255 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n254 n25
  let n256 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n255 n213
  let n257 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n43 n23
  let n258 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n257 n46
  let n259 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n216 n258
  let n260 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n256 n259
  let n261 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n43 n125
  let n262 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n30 n258
  let n263 : SymTerm := SymTerm.const (151)
  let n264 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n262 n263
  let n265 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n264 n41
  let n266 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n261 n265
  let n267 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n249 n260 n266
  let n268 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n158 n248 n267
  let n269 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n268 n162
  let n270 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n269 n133
  let n271 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n270
  let n272 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.sfa" (PtxSem.Symbolic.SpecElemTy.nat)) n271
  let n273 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n272 n6
  let n274 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n222 n273 n0
  let n275 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n89 n246 n274
  let n276 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n87 n244 n275
  let n277 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n276 n151
  let n278 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n277
  let n279 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n278
  let n280 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n85 n279
  let n281 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n280
  let n282 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n157 n281
  let n283 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n229 n9
  let n284 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n283 n20
  let n285 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n284 n232
  let n286 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n285 n11
  let n287 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n286 n41
  let n288 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n287 n80
  let n289 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.codes.problem.a" (PtxSem.Symbolic.SpecElemTy.real)) n288
  let n290 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n282 n289
  let n291 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n65 n290
  let n292 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n0
  let n293 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n64 n291 n292
  n293

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.const (47)
  let n2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n1
  let n3 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n2 n3
  let n5 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n6 : SymTerm := SymTerm.const (31)
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n6
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n4 n7
  let n9 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 0)
  let n10 : SymTerm := SymTerm.const (18446744073709551616)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n9 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 136 (PtxSem.Semantics.Width.w32)) n8 n11
  let n13 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt
  true
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) n12
  let n14 : SymTerm := SymTerm.const (1024)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n13 n14
  let n16 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 0 (PtxSem.Semantics.Width.w64))
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n15 n16
  let n18 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n17
  let n19 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n18
  let n20 : SymTerm := SymTerm.const (0)
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n19 n20
  let n22 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n21 n20 n19
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.max) (PtxSem.Symbolic.ZTy.int)) n22 n20
  let n24 : SymTerm := SymTerm.const (4)
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n23 n24
  let n26 : SymTerm := SymTerm.const (4096)
  let n27 : SymTerm := SymTerm.const (148)
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n9 n27
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n3 n28
  let n30 : SymTerm := SymTerm.const (256)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n29 n30
  let n32 : SymTerm := SymTerm.const (8)
  let n33 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.M" (PtxSem.Symbolic.SpecElemTy.nat)) n20
  let n34 : SymTerm := SymTerm.const (255)
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n33 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n35 n30
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n29 n30
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n37 n32
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n36 n38
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.min) (PtxSem.Symbolic.ZTy.int)) n32 n39
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n31 n40
  let n42 : SymTerm := SymTerm.const (128)
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n41 n42
  let n44 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n45 : SymTerm := SymTerm.const (2)
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n44 n45
  let n47 : SymTerm := SymTerm.const (7)
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n46 n47
  let n49 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.copyIndex 700000 0)
  let n50 : SymTerm := SymTerm.const (1)
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n49 n50
  let n52 : SymTerm := SymTerm.const (3)
  let n53 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n51 n52
  let n54 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n53 n32
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n48 n54
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n43 n55
  let n57 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n58 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n57 n20
  let n59 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n56 n58
  let n60 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n23 n59
  let n61 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.codes.problem.b" (PtxSem.Symbolic.SpecElemTy.real)) n60
  let n62 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n45
  let n63 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.log)) n62
  let n64 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n12 n32
  let n65 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n9 n50
  let n66 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n65 n20
  let n67 : SymTerm := SymTerm.const (224)
  let n68 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 1)
  let n69 : SymTerm := SymTerm.const (5)
  let n70 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n68 n69
  let n71 : SymTerm := SymTerm.const (16)
  let n72 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n70 n71
  let n73 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n66 n67 n72
  let n74 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n64 n73
  let n75 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n66 n70 n20
  let n76 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n74 n75
  let n77 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n44 n52
  let n78 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n77 n45
  let n79 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n32 n78
  let n80 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n49 n50
  let n81 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n79 n80
  let n82 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n49 n52
  let n83 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n82 n50
  let n84 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n83 n9
  let n85 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n84 n50
  let n86 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n85 n32
  let n87 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n81 n86
  let n88 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n76 n87
  let n89 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt
  true
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) n88
  let n90 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n33 n52
  let n91 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n90 n24
  let n92 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.nat)) n91 n24
  let n93 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n89 n92
  let n94 : SymTerm := SymTerm.const (0)
  let n95 : SymTerm := SymTerm.const (9)
  let n96 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n57 n95
  let n97 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n96 n50
  let n98 : SymTerm := SymTerm.const (11)
  let n99 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n57 n98
  let n100 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n99 n50
  let n101 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n100 n24
  let n102 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n97 n101
  let n103 : SymTerm := SymTerm.const (10)
  let n104 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n57 n103
  let n105 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n104 n50
  let n106 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n105 n45
  let n107 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n102 n106
  let n108 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n107 n20
  let n109 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n89 n108
  let n110 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n94 n109
  let n111 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.sfa" (PtxSem.Symbolic.SpecElemTy.nat)) n110
  let n112 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n93 n111 n20
  let n113 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n57 n47
  let n114 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n113 n52
  let n115 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.pow) (PtxSem.Symbolic.ZTy.nat)) n30 n114
  let n116 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n112 n115
  let n117 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.nat)) n116 n30
  let n118 : SymTerm := SymTerm.const (127)
  let n119 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n117 n118
  let n120 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n119
  let n121 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n63 n120
  let n122 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n121
  let n123 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n61 n122
  let n124 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n56 n108
  let n125 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n23 n124
  let n126 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.sfb" (PtxSem.Symbolic.SpecElemTy.nat)) n125
  let n127 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n126 n115
  let n128 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.nat)) n127 n30
  let n129 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n128 n118
  let n130 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n129
  let n131 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n63 n130
  let n132 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n131
  let n133 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n123 n132
  let n134 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n89 n58
  let n135 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.codes.problem.a" (PtxSem.Symbolic.SpecElemTy.real)) n134
  let n136 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n133 n135
  let n137 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n20 n26 n136
  let n138 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n20
  let n139 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n25 n137 n138
  n139

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_acd59b00c3.Functional.Write2_Site926_E0
