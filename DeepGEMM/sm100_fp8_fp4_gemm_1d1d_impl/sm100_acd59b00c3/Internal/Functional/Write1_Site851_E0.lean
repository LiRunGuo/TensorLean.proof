import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 1 staging 16 writes of group 7 (site 851): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 16
- Kernel steps: 979, Spec steps: 65, Join steps: 10
- Replay plan: 383 obligations, 559 condRules, 17 kernel stages, 17 spec stages -/

namespace DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_acd59b00c3.Functional.Write1_Site851_E0
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidX iter_0 tid copy_700000_0 iter_1 ctaidZ ctaidY tmapDim_320_0 p_0 tmapDim_448_1 p_8 tmapBase_448 tmapStride_448_1 tmapDim_448_0 tmapStride_320_1 tmapBase_320 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_320_0 var_PtxSem_Symbolic_Var_tmapBox_320_1 var_PtxSem_Symbolic_Var_tmapSwizzle_320 var_PtxSem_Symbolic_Var_tmapBox_448_0 var_PtxSem_Symbolic_Var_tmapBox_448_1 var_PtxSem_Symbolic_Var_tmapSwizzle_448 tmapDim_320_1 : ℤ)
    (e_sz_M : ℤ)
    (e_input_codes_problem_b : List ℤ → ℝ)
    (e_input_codes_problem_grouped_layout : List ℤ → ℤ)
    (e_input_sfa : List ℤ → ℤ)
    (e_input_sfb : List ℤ → ℤ)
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
  h_e_input_sfa_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_sfa xs
  h_e_input_sfb_nonneg : ∀ xs, (0 : ℤ) ≤ e_input_sfb xs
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
  htid_guard : (tid / (128 : ℤ)) % (2 : ℤ) = (1 : ℤ)
  h_copy_700000_0_lo : (0 : ℤ) ≤ copy_700000_0
  h_copy_700000_0_hi : copy_700000_0 < 16
  h_iter_1_lo : (0 : ℤ) ≤ iter_1
  h_iter_1_hi : iter_1 < 8
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_tmapDim_320_0_lo : (0 : ℤ) ≤ tmapDim_320_0
  h_tmapDim_320_0_hi : tmapDim_320_0 < (18446744073709551616 : ℤ)
  h_p_0_lo : (0 : ℤ) ≤ p_0
  h_p_0_hi : p_0 < (18446744073709551616 : ℤ)
  h_tmapDim_448_1_lo : (0 : ℤ) ≤ tmapDim_448_1
  h_tmapDim_448_1_hi : tmapDim_448_1 < (18446744073709551616 : ℤ)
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
  h_guard_5 : ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) ≠ (4 : ℤ))
  h_guard_6 : ((((((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ))
  h_guard_7 : ((0 : ℤ) ≤ iter_1)
  h_guard_8 : (iter_1 < (8 : ℤ))
  h_guard_9 : ((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)))))
  h_guard_10 : ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))
  h_guard_11 : ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))
  h_guard_12 : ((0 : ℤ) ≤ iter_0)
  h_guard_13 : (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_M)
  h_inView_2 : ((0 : ℤ) ≤ ((toSigned .w32 ((((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + ((((64 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((toSigned .w32 ((((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + ((((64 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_N)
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

private lemma h_w_sfa_guard_nk_site851 (m0 i1 t4 c0 d base dim : ℤ)
    (hm0 : 0 ≤ m0 ∧ m0 < 2) (hi1 : 0 ≤ i1 ∧ i1 < 8)
    (ht4 : 0 ≤ t4 ∧ t4 < 4) (hc0 : 0 ≤ c0 ∧ c0 < 2) (hd : 0 ≤ d ∧ d < 2)
    (hlt : base + ((t4 * 2 + c0) + (if m0 = 0 then 240 else i1 * 32) -
      (if m0 = 0 then i1 * 32 else 0) + 8 - d * 8) < dim) :
    ((((m0 + i1 / 4) % 2 = 1) ∧
      ((((m0 + i1) % 2 = 1 ∧ (m0 + i1 / 2) % 2 = 1) ∧
        (base + (((24 + t4 * 2 + c0) - m0 * 16) - d * 8) < dim)) ∨
       ((¬ ((m0 + i1) % 2 = 1 ∧ (m0 + i1 / 2) % 2 = 1)) ∧
        ((((m0 + i1) % 2 = 0 ∧ (m0 + i1 / 2) % 2 = 1) ∧
          (base + (((56 + t4 * 2 + c0) - m0 * 16) - d * 8) < dim)) ∨
         ((¬ ((m0 + i1) % 2 = 0 ∧ (m0 + i1 / 2) % 2 = 1)) ∧
          ((((m0 + i1) % 2 = 1) ∧
            (base + (((88 + t4 * 2 + c0) - m0 * 16) - d * 8) < dim)) ∨
           ((m0 + i1) % 2 = 0 ∧
            (base + (((120 + t4 * 2 + c0) - m0 * 16) - d * 8) < dim)))))))) ∨
     (((m0 + i1 / 4) % 2 = 0) ∧
      ((base + (((((((((99 + t4 * 8 + c0 * 4) - m0 * 64) - d * 32) -
          (m0 + i1 / 4) % 2 * 4) - (m0 + i1 / 2) % 2 * 2) - (m0 + i1) % 2) % 4294967296) / 4) % 32)) +
        ((224 - (m0 + i1) % 2 * 32) - (m0 + i1 / 2) % 2 * 64) < dim))) := by
  rcases hm0 with ⟨hm0a, hm0b⟩; rcases hi1 with ⟨hi1a, hi1b⟩
  interval_cases m0 <;> interval_cases i1 <;> (split_ifs at hlt <;> omega)

private lemma h_w_sfa_guard_kl_site851 (m0 i1 t4 c0 d base dim : ℤ)
    (hm0 : 0 ≤ m0 ∧ m0 < 2) (hi1 : 0 ≤ i1 ∧ i1 < 8)
    (ht4 : 0 ≤ t4 ∧ t4 < 4) (hc0 : 0 ≤ c0 ∧ c0 < 2) (hd : 0 ≤ d ∧ d < 2)
    (hb0 : 0 ≤ base) (hb1 : base + 256 < 4294967296)
    (hlt : base + ((t4 * 2 + c0) + (if m0 = 0 then 240 else i1 * 32) -
      (if m0 = 0 then i1 * 32 else 0) + 8 - d * 8) < dim) :
    ((((m0 + i1 / 4) % 2 = 1) ∧
      ((((m0 + i1) % 2 = 1 ∧ (m0 + i1 / 2) % 2 = 1) ∧
        ((((base + t4 * 2 + c0) + 24) - m0 * 16) - d * 8) % 4294967296 < dim) ∨
       ((¬ ((m0 + i1) % 2 = 1 ∧ (m0 + i1 / 2) % 2 = 1)) ∧
        ((((m0 + i1) % 2 = 0 ∧ (m0 + i1 / 2) % 2 = 1) ∧
          ((((base + t4 * 2 + c0) + 56) - m0 * 16) - d * 8) % 4294967296 < dim) ∨
         ((¬ ((m0 + i1) % 2 = 0 ∧ (m0 + i1 / 2) % 2 = 1)) ∧
          ((((m0 + i1) % 2 = 1 ∧ (m0 + i1 / 2) % 2 = 0) ∧
            ((((base + t4 * 2 + c0) + 88) - m0 * 16) - d * 8) % 4294967296 < dim) ∨
           ((¬ ((m0 + i1) % 2 = 1 ∧ (m0 + i1 / 2) % 2 = 0)) ∧
            ((((base + t4 * 2 + c0) + 120) - m0 * 16) - d * 8) % 4294967296 < dim))))))) ∨
     (((m0 + i1 / 4) % 2 = 0) ∧
      ((((((base + (((((((((t4 * 8 + c0 * 4 + 99) - m0 * 64) - d * 32) - (m0 + i1 / 4) % 2 * 4) -
          (m0 + i1 / 2) % 2 * 2) - (m0 + i1) % 2) % 4294967296) / 4) % 32)) + 224) -
        (m0 + i1) % 2 * 32) - (m0 + i1 / 2) % 2 * 64) % 4294967296) < dim))) := by
  rcases hm0 with ⟨hm0a, hm0b⟩; rcases hi1 with ⟨hi1a, hi1b⟩
  interval_cases m0 <;> interval_cases i1 <;> (split_ifs at hlt <;> omega)

private lemma h_w_sfa_kl_row_site851 (m0 i1 t4 c0 d base : ℤ)
    (hm0 : 0 ≤ m0 ∧ m0 < 2) (hi1 : 0 ≤ i1 ∧ i1 < 8)
    (ht4 : 0 ≤ t4 ∧ t4 < 4) (hc0 : 0 ≤ c0 ∧ c0 < 2) (hd : 0 ≤ d ∧ d < 2) :
    (if (m0 + i1 / 4) % 2 = 1 then
      if (m0 + i1) % 2 = 1 ∧ (m0 + i1 / 2) % 2 = 1 then
        if m0 = 0 then base + ((t4 * 2 + c0 + 24) - d * 8) % 18446744073709551616
        else base + ((t4 * 2 + c0 + 8) - d * 8) % 18446744073709551616
      else if (m0 + i1) % 2 = 0 ∧ (m0 + i1 / 2) % 2 = 1 then
        if m0 = 0 then base + ((t4 * 2 + c0 + 56) - d * 8) % 18446744073709551616
        else base + ((t4 * 2 + c0 + 40) - d * 8) % 18446744073709551616
      else if (m0 + i1) % 2 = 1 ∧ (m0 + i1 / 2) % 2 = 0 then
        if m0 = 0 then base + ((t4 * 2 + c0 + 88) - d * 8) % 18446744073709551616
        else base + ((t4 * 2 + c0 + 72) - d * 8) % 18446744073709551616
      else
        if m0 = 0 then base + ((t4 * 2 + c0 + 120) - d * 8) % 18446744073709551616
        else base + ((t4 * 2 + c0 + 104) - d * 8) % 18446744073709551616
    else if m0 = 0 then
      (base + PtxSem.Semantics.toSigned .w32 (((((t4 * 8 + c0 * 4 + 99) - i1 % 8) - d * 32) % 4294967296 / 4) % 4294967296) % 18446744073709551616) +
        (224 - i1 % 4 * 32) % 18446744073709551616
    else
      (base + PtxSem.Semantics.toSigned .w32 (((((((t4 * 8 + c0 * 4 + i1 % 8) + 28) - d * 32) % 4294967296 / 4) % 32) % 4294967296)) % 18446744073709551616) +
        (i1 % 4 * 32 + 128) % 18446744073709551616) =
    base + ((t4 * 2 + c0) + (if m0 = 0 then 240 else i1 * 32) - (if m0 = 0 then i1 * 32 else 0) + 8 - d * 8) := by
  rcases hm0 with ⟨hm0a, hm0b⟩; rcases hi1 with ⟨hi1a, hi1b⟩
  interval_cases m0 <;> interval_cases i1 <;> (unfold PtxSem.Semantics.toSigned; dsimp only [PtxSem.Semantics.Width.bits]; split_ifs <;> omega)

private lemma h_w_row_off_site851 (m0 i1 t4 c0 c8 : ℤ)
    (hm0 : 0 ≤ m0 ∧ m0 < 2) (hi1 : 0 ≤ i1 ∧ i1 < 8)
    (ht4 : 0 ≤ t4 ∧ t4 < 4) (hc0 : 0 ≤ c0 ∧ c0 < 2) (_hc8 : 0 ≤ c8 ∧ c8 < 2) :
    let d := (c8 + m0) % 2
    let r := (t4 * 2 + c0) + (if m0 = 0 then 240 else i1 * 32) - (if m0 = 0 then i1 * 32 else 0) + 8 - d * 8
    0 ≤ r ∧ r < 256 ∧
    (248 + t4 * 2 + c0 - m0 * 16 - d * 8 - (m0 + i1) % 2 * 32 - (m0 + i1 / 2) % 2 * 64 - (m0 + i1 / 4) % 2 * 128 = r) ∧
    ((1 - (m0 + i1) % 2) * 32 + (1 - (m0 + i1 / 4) % 2) * 128 + (1 - m0) * 16 + (1 - (m0 + i1 / 2) % 2) * 64 +
      (t4 * 2 + c0) + 8 - d * 8 = r) ∧
    ((if (m0 + i1 / 4) % 2 = 1 then
        (120 + t4 * 2 + c0 - m0 * 16 - d * 8) - (m0 + i1) % 2 * 32 - (m0 + i1 / 2) % 2 * 64
      else if m0 = 0 then
        (((99 + t4 * 8 + c0 * 4 - d * 32 - i1) / 4) % 18446744073709551616) + (224 - (i1 % 4) * 32)
      else
        ((((i1 + ((t4 * 8 + c0 * 4 + 28) - d * 32)) % 4294967296) / 4) % 32) + ((i1 % 4) * 32 + 128)) = r) := by
  rcases hm0 with ⟨hm0a, hm0b⟩; rcases hi1 with ⟨hi1a, hi1b⟩
  interval_cases m0 <;> interval_cases i1 <;> (dsimp only; split_ifs <;> omega)

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidX iter_0 tid copy_700000_0 iter_1 ctaidZ ctaidY tmapDim_320_0 p_0 tmapDim_448_1 p_8 tmapBase_448 tmapStride_448_1 tmapDim_448_0 tmapStride_320_1 tmapBase_320 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_320_0 var_PtxSem_Symbolic_Var_tmapBox_320_1 var_PtxSem_Symbolic_Var_tmapSwizzle_320 var_PtxSem_Symbolic_Var_tmapBox_448_0 var_PtxSem_Symbolic_Var_tmapBox_448_1 var_PtxSem_Symbolic_Var_tmapSwizzle_448 tmapDim_320_1 : ℤ}
  {e_sz_M : ℤ}
  {e_input_codes_problem_b : List ℤ → ℝ}
  {e_input_codes_problem_grouped_layout : List ℤ → ℤ}
  {e_input_sfa : List ℤ → ℤ}
  {e_input_sfb : List ℤ → ℤ}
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
  (H : CertHyps ctaidX iter_0 tid copy_700000_0 iter_1 ctaidZ ctaidY tmapDim_320_0 p_0 tmapDim_448_1 p_8 tmapBase_448 tmapStride_448_1 tmapDim_448_0 tmapStride_320_1 tmapBase_320 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_320_0 var_PtxSem_Symbolic_Var_tmapBox_320_1 var_PtxSem_Symbolic_Var_tmapSwizzle_320 var_PtxSem_Symbolic_Var_tmapBox_448_0 var_PtxSem_Symbolic_Var_tmapBox_448_1 var_PtxSem_Symbolic_Var_tmapSwizzle_448 tmapDim_320_1 e_sz_M e_input_codes_problem_b e_input_codes_problem_grouped_layout e_input_sfa e_input_sfb e_input_codes_problem_a e_input_codes_problem_mk_alignment e_sz_G e_sz_K e_sz_GA e_sz_N e_sz_GB mem_32 memReal_32 cut_136 cut_131)
include H


private lemma h_grouped_facts :
    let K : ℤ := ((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))
    let T : ℤ := iter_0 * (18446744073709551616 : ℤ)
    let c136 : ℤ := cut_136 K T
    let c131 : ℤ := cut_131 K T
    let rowOff : ℤ := (tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 240 else iter_1 * 32) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8
    let rowA : ℤ := c136 * 256 + rowOff
    let colB : ℤ := c131 * 128 + (((64 + (tid / 4) % 8) + ((tid / 32) % 2) * 32) + ((copy_700000_0 / 2) % 4) * 8)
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
    (192 ≤ tid ∧ tid < 256) := by
  intro K T c136 c131 rowOff rowA colB
  have hK : K % 18446744073709551616 = K := by
    have := H.h_ctaidZ_lo; have := H.h_ctaidZ_hi
    have := H.h_ctaidX_lo; have := H.h_ctaidX_hi
    have := H.h_ctaidY_lo; have := H.h_ctaidY_hi
    dsimp only [K]; omega
  have hg := And.intro (And.intro H.h_guard_0 H.h_guard_12) H.h_guard_13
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
          (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) +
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
  have htid_b : (192 ≤ tid ∧ tid < 256) := by
    have h0 := H.htid_lo; have h1 := H.htid_hi; have hg := H.htid_guard; have hg6 := H.h_guard_6; clear * - h0 h1 hg hg6; omega
  exact ⟨hK, hc136_b, hc136_eq, hc131_b, hc131_eq, haddr1, haddr2, h2.2, by rw [← hG] at h1; exact h1.1,
    hrowOff, hrowA, hcolB, ht320, ht448, hMhi, htid_b⟩

private lemma h_rawS_eq_canon :
    (if (((0 : ℤ) ≤ (if ((if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment) < e_sz_M) then (e_input_codes_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment)]) else (-1 : ℤ)) < (0 : ℤ)) then (0 : ℤ) else (if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment) < e_sz_M) then (e_input_codes_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment)]) else (-1 : ℤ)))) ∧ ((max ((if ((if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment) < e_sz_M) then (e_input_codes_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment)]) else (-1 : ℤ)) < (0 : ℤ)) then (0 : ℤ) else (if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment) < e_sz_M) then (e_input_codes_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment)]) else (-1 : ℤ)))) ((0 : ℤ))) < e_sz_G)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_K), (let _s0 : ℤ := ((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    let _s1 : ℤ := ((_s0 / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment);
    let _s2 : ℤ := (max ((if ((if (_s1 < e_sz_M) then (e_input_codes_problem_grouped_layout [_s1]) else (-1 : ℤ)) < (0 : ℤ)) then (0 : ℤ) else (if (_s1 < e_sz_M) then (e_input_codes_problem_grouped_layout [((_s0 / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment)]) else (-1 : ℤ)))) ((0 : ℤ)));
    let _s3 : ℤ := ((toSigned .w32 ((((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + ((((64 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    (((e_input_codes_problem_a [_s0, j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((if (_s0 < (((e_sz_M + (3 : ℤ)) / (4 : ℤ)) * (4 : ℤ))) then (if (((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GA))) < ((max (0 : ℤ) ((e_sz_K + ((4 : ℤ) * e_sz_GA)) - (1 : ℤ))) / ((4 : ℤ) * e_sz_GA))) then (e_input_sfa [(0 : ℤ), _s0, ((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GA)))]) else (0 : ℤ)) else (0 : ℤ)) / (((256 : ℤ)) ^ (((j_0 / e_sz_GA) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ))))) * ((e_input_codes_problem_b [_s2, _s3, j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((if (_s3 < (((e_sz_N + (3 : ℤ)) / (4 : ℤ)) * (4 : ℤ))) then (if (((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GB))) < ((max (0 : ℤ) ((e_sz_K + ((4 : ℤ) * e_sz_GB)) - (1 : ℤ))) / ((4 : ℤ) * e_sz_GB))) then (e_input_sfb [_s2, _s3, ((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GB)))]) else (0 : ℤ)) else (0 : ℤ)) / (((256 : ℤ)) ^ (((j_0 / e_sz_GB) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ)))))))) else ((((0 : ℤ)) : ℤ) : ℝ)) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)),
      e_input_codes_problem_a [
        cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256 +
        ((tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 240 else iter_1 * 32) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8), j_0] *
      Real.exp (Real.log ((2 : ℤ) : ℝ) *
        ((((e_input_sfa [0,
            cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256 +
            ((tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 240 else iter_1 * 32) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8), j_0 / 512] /
          ((256 : ℤ) ^ ((j_0 / 128) % 4).toNat)) % 256 - 127 : ℤ) : ℝ))) *
      (e_input_codes_problem_b [
        max (0 : ℤ) (e_input_codes_problem_grouped_layout [
          cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256]),
        cut_131 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 128 +
          (((64 + (tid / 4) % 8) + ((tid / 32) % 2) * 32) + ((copy_700000_0 / 2) % 4) * 8), j_0] *
       Real.exp (Real.log ((2 : ℤ) : ℝ) *
        ((((e_input_sfb [
            max (0 : ℤ) (e_input_codes_problem_grouped_layout [
              cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256]),
            cut_131 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 128 +
              (((64 + (tid / 4) % 8) + ((tid / 32) % 2) * 32) + ((copy_700000_0 / 2) % 4) * 8), j_0 / 512] /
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
      (if iter_0 % 2 = 0 then 240 else iter_1 * 32) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8
  set rowA : ℤ := c136 * 256 + rowOff
  set colB : ℤ := c131 * 128 + (((64 + (tid / 4) % 8) + ((tid / 32) % 2) * 32) + ((copy_700000_0 / 2) % 4) * 8)
  have hrow_expr : toSigned .w32 ((((tid % 4 * 2 + copy_700000_0 % 2) +
      ((((cut_136 (K % 18446744073709551616) T * 256 +
        (((copy_700000_0 / 8) % 18446744073709551616 + iter_0) % 2 * -8)) +
        (if iter_0 % 2 = 0 then (240 : ℤ) else (iter_1 * (32 : ℤ)))) +
        ((if iter_0 % 2 = 0 then iter_1 * 32 else 0) * -1)) + 8))) % 4294967296) % 18446744073709551616 = rowA := by
    rw [hK]
    have hc8 : (copy_700000_0 / 8) % 18446744073709551616 = copy_700000_0 / 8 := by
      have hc0 := H.h_copy_700000_0_lo; have hc1 := H.h_copy_700000_0_hi; clear * - hc0 hc1; omega
    rw [hc8]
    have heq : (((tid % 4 * 2 + copy_700000_0 % 2) +
        ((((cut_136 K T * 256 + (copy_700000_0 / 8 + iter_0) % 2 * -8) +
          (if iter_0 % 2 = 0 then (240 : ℤ) else (iter_1 * (32 : ℤ)))) +
          (if iter_0 % 2 = 0 then iter_1 * 32 else 0) * -1) + 8))) = rowA := by
      dsimp only [rowA, rowOff, c136]; ring
    have hrowA_hi : rowA < 2147483648 := by clear * - hrowA hMhi; omega
    rw [heq, h_w_toSigned32_eq rowA hrowA.1 hrowA_hi]
    exact Int.emod_eq_of_lt hrowA.1 (by clear * - hrowA_hi; omega)
  have hcol_expr : ((toSigned .w32 ((((cut_131 (K % 18446744073709551616) T) * 128) +
      ((((64 + (((tid / 4) % 18446744073709551616) % 8)) +
        ((((tid / 32) % 18446744073709551616) % 2) * 32)) +
        ((((copy_700000_0 / 2) % 18446744073709551616) % 4) * 8)))) % 4294967296)) % 18446744073709551616) = colB := by
    rw [hK]
    have ht4 : (tid / 4) % 18446744073709551616 = tid / 4 := by clear * - htid_b; omega
    have ht32 : (tid / 32) % 18446744073709551616 = tid / 32 := by clear * - htid_b; omega
    have hc2 : (copy_700000_0 / 2) % 18446744073709551616 = copy_700000_0 / 2 := by
      have hc0 := H.h_copy_700000_0_lo; have hc1 := H.h_copy_700000_0_hi; clear * - hc0 hc1; omega
    rw [ht4, ht32, hc2]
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
    (if ((max ((if ((toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))) < (0 : ℤ)) then (0 : ℤ) else (toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))))) ((0 : ℤ))) < (4 : ℤ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((((e_input_codes_problem_b [(max ((if ((toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))) < (0 : ℤ)) then (0 : ℤ) else (toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))))) ((0 : ℤ))), ((toSigned .w32 ((((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + ((((64 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((if (((toSigned .w32 ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) + ((((8 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < (((e_sz_M + (3 : ℤ)) / (4 : ℤ)) * (4 : ℤ))) then (e_input_sfa [(0 : ℤ), ((toSigned .w32 ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) + ((((8 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) else (0 : ℤ)) / (((256 : ℤ)) ^ ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ))))) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((e_input_sfb [(max ((if ((toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))) < (0 : ℤ)) then (0 : ℤ) else (toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))))) ((0 : ℤ))), ((toSigned .w32 ((((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + ((((64 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) / (((256 : ℤ)) ^ ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ))))) * (e_input_codes_problem_a [((toSigned .w32 ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) + ((((8 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) else ((((0 : ℤ)) : ℤ) : ℝ)) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)),
      e_input_codes_problem_a [
        cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256 +
        ((tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 240 else iter_1 * 32) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8), j_0] *
      Real.exp (Real.log ((2 : ℤ) : ℝ) *
        ((((e_input_sfa [0,
            cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256 +
            ((tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 240 else iter_1 * 32) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8), j_0 / 512] /
          ((256 : ℤ) ^ ((j_0 / 128) % 4).toNat)) % 256 - 127 : ℤ) : ℝ))) *
      (e_input_codes_problem_b [
        max (0 : ℤ) (e_input_codes_problem_grouped_layout [
          cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256]),
        cut_131 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 128 +
          (((64 + (tid / 4) % 8) + ((tid / 32) % 2) * 32) + ((copy_700000_0 / 2) % 4) * 8), j_0] *
       Real.exp (Real.log ((2 : ℤ) : ℝ) *
        ((((e_input_sfb [
            max (0 : ℤ) (e_input_codes_problem_grouped_layout [
              cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256]),
            cut_131 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 128 +
              (((64 + (tid / 4) % 8) + ((tid / 32) % 2) * 32) + ((copy_700000_0 / 2) % 4) * 8), j_0 / 512] /
          ((256 : ℤ) ^ ((j_0 / 128) % 4).toNat)) % 256 - 127 : ℤ) : ℝ))))) := by
  obtain ⟨hK, hc136_b, hc136_eq, hc131_b, hc131_eq, _, _, hmem_gl, hgl_rng, hrowOff, hrowA, hcolB, _, _, hMhi, htid_b⟩ := h_grouped_facts H
  set K : ℤ := ((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))
  set T : ℤ := iter_0 * (18446744073709551616 : ℤ)
  set c136 : ℤ := cut_136 K T
  set c131 : ℤ := cut_131 K T
  set rowOff : ℤ := (tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 240 else iter_1 * 32) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8
  set rowA : ℤ := c136 * 256 + rowOff
  set colB : ℤ := c131 * 128 + (((64 + (tid / 4) % 8) + ((tid / 32) % 2) * 32) + ((copy_700000_0 / 2) % 4) * 8)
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
      (if iter_0 % 2 = 0 then (240 : ℤ) else (iter_1 * (32 : ℤ)))) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0)) +
      (((8 + tid % 4 * 2) + copy_700000_0 % 2) -
        (((copy_700000_0 / 8) % 18446744073709551616 % 2 + iter_0) % 2) * 8)) % 4294967296)) % 18446744073709551616) = rowA := by
    rw [hK]
    have hc8 : ((copy_700000_0 / 8) % 18446744073709551616 % 2 + iter_0) % 2 = (copy_700000_0 / 8 + iter_0) % 2 := by
      have hc0 := H.h_copy_700000_0_lo; have hc1 := H.h_copy_700000_0_hi; clear * - hc0 hc1; omega
    rw [hc8]
    have heq : (((cut_136 K T * 256 + (if iter_0 % 2 = 0 then (240 : ℤ) else (iter_1 * (32 : ℤ)))) -
        (if iter_0 % 2 = 0 then iter_1 * 32 else 0)) +
        (((8 + tid % 4 * 2) + copy_700000_0 % 2) - ((copy_700000_0 / 8 + iter_0) % 2) * 8)) = rowA := by
      dsimp only [rowA, rowOff, c136]; ring
    have hrowA_hi : rowA < 2147483648 := by clear * - hrowA hMhi; omega
    rw [heq, h_w_toSigned32_eq rowA hrowA.1 hrowA_hi]
    exact Int.emod_eq_of_lt hrowA.1 (by clear * - hrowA_hi; omega)
  have hcol_expr : ((toSigned .w32 ((((cut_131 (K % 18446744073709551616) T) * 128) +
      ((((64 + (((tid / 4) % 18446744073709551616) % 8)) +
        ((((tid / 32) % 18446744073709551616) % 2) * 32)) +
        ((((copy_700000_0 / 2) % 18446744073709551616) % 4) * 8)))) % 4294967296)) % 18446744073709551616) = colB := by
    rw [hK]
    have ht4 : (tid / 4) % 18446744073709551616 = tid / 4 := by clear * - htid_b; omega
    have ht32 : (tid / 32) % 18446744073709551616 = tid / 32 := by clear * - htid_b; omega
    have hc2 : (copy_700000_0 / 2) % 18446744073709551616 = copy_700000_0 / 2 := by
      have hc0 := H.h_copy_700000_0_lo; have hc1 := H.h_copy_700000_0_hi; clear * - hc0 hc1; omega
    rw [ht4, ht32, hc2]
    change (toSigned .w32 (colB % 4294967296)) % 18446744073709551616 = colB
    rw [h_w_toSigned32_eq colB hcolB.1 (by clear * - hcolB; omega)]
    exact Int.emod_eq_of_lt hcolB.1 (by clear * - hcolB; omega)
  have hrow_pad : rowA < (e_sz_M + 3) / 4 * 4 := by clear * - hrowA; omega
  apply Finset.sum_congr rfl
  intro j_0 hj_0
  rw [Finset.mem_Ico] at hj_0
  have h128 : (j_0 / 128) % 18446744073709551616 = j_0 / 128 := by clear * - hj_0; omega
  simp only [hrow_expr, hcol_expr, if_pos hrow_pad, h_w_j512_bits j_0 hj_0.1 hj_0.2, h128]
  ring

private lemma h_normK_eq_canon :
    (if (((0 : ℤ) ≤ (((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((248 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ))))) ∧ ((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((248 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ)))) < e_sz_M)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := (_s0 * (2048 : ℤ));
    let _s2 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ));
    let _s3 : ℤ := (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s4 : ℤ := ((_s2 % _s3) * (256 : ℤ));
    let _s5 : ℤ := ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ));
    let _s6 : ℤ := (((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _p7 : Prop := (_s6 = (1 : ℤ));
    let _p8 : Prop := ((((iter_0 + iter_1)) % (2 : ℤ)) = (1 : ℤ));
    let _s9 : ℤ := (((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _p10 : Prop := (_s9 = (1 : ℤ));
    let _p11 : Prop := (_p8 ∧ _p10);
    let _s12 : ℤ := (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)));
    let _s13 : ℤ := (cut_136 (_s12) ((iter_0 * (18446744073709551616 : ℤ))));
    let _s14 : ℤ := (_s13 * (256 : ℤ));
    let _s15 : ℤ := ((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ));
    let _s16 : ℤ := (_s15 * (8 : ℤ));
    let _p17 : Prop := ((((iter_0 + iter_1)) % (2 : ℤ)) = (0 : ℤ));
    let _p18 : Prop := (_p17 ∧ _p10);
    let _s19 : ℤ := ((((((120 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s16);
    let _s20 : ℤ := ((((99 : ℤ) + (((tid) % (4 : ℤ)) * (8 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (4 : ℤ))) % (18446744073709551616 : ℤ));
    let _s21 : ℤ := (_s15 * (32 : ℤ));
    let _s22 : ℤ := ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ));
    let _s23 : ℤ := (_s9 * (64 : ℤ));
    let _p24 : Prop := ((_p7 ∧ ((_p11 ∧ ((_s14 + ((((((24 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s16)) < tmapDim_320_0)) ∨ ((¬ _p11) ∧ ((_p18 ∧ ((_s14 + ((((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s16)) < tmapDim_320_0)) ∨ ((¬ _p18) ∧ ((_p8 ∧ ((_s14 + ((((((88 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s16)) < tmapDim_320_0)) ∨ (_p17 ∧ ((_s14 + _s19) < tmapDim_320_0)))))))) ∨ ((_s6 = (0 : ℤ)) ∧ (((_s14 + ((((((((((_s20 - (((iter_0) % (2 : ℤ)) * (64 : ℤ))) - _s21) - (_s6 * (4 : ℤ))) - (_s9 * (2 : ℤ))) - (((iter_0 + iter_1)) % (2 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ))) + (((224 : ℤ) - _s22) - _s23)) < tmapDim_320_0)));
    let _s25 : ℤ := (((((((BitVec.ofNat 64 (((((iter_0 + iter_1)) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (32 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ))) + (((((BitVec.ofNat 64 ((_s6) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (128 : ℤ)));
    let _s26 : ℤ := (((((BitVec.ofNat 64 ((((iter_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (16 : ℤ));
    let _s27 : ℤ := (((((BitVec.ofNat 64 ((_s9) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (64 : ℤ));
    let _s28 : ℤ := (if _p24 then ((e_input_sfa [(0 : ℤ), (((((_s25 + _s26) + _s14) + _s27) + (8 : ℤ)) - _s16), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) % (4294967296 : ℤ)) else (0 : ℤ));
    let _s29 : ℤ := (mem_32 (((p_0 + (_s13 * (1024 : ℤ))) % (18446744073709551616 : ℤ))));
    let _p30 : Prop := ((toSigned .w32 (_s29)) > (0 : ℤ));
    let _s31 : ℤ := (((if _p30 then (_s29 * (8 : ℤ)) else (0 : ℤ)) + (((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ));
    let _p32 : Prop := (((((_s31) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s31 < tmapDim_448_1));
    let _s33 : ℤ := (e_input_sfb [(if _p30 then _s29 else (0 : ℤ)), (_s5 + ((cut_131 (_s12) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]);
    let _s34 : ℤ := (if _p32 then (_s33 % (4294967296 : ℤ)) else (0 : ℤ));
    ((((e_input_codes_problem_b [(max ((0 : ℤ)) ((e_input_codes_problem_grouped_layout [(_s1 + _s4)]))), (((_s2 / _s3) * (128 : ℤ)) + _s5), j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * ((((toSigned .w32 (((if ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s28) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s28) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((((_s28) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p24 then ((e_input_sfa [(0 : ℤ), ((if _p7 then ((_s19 - _s22) - _s23) else (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then ((((((_s20 - _s21) - iter_1)) / (4 : ℤ)) % (18446744073709551616 : ℤ)) + ((224 : ℤ) - (((iter_1) % (4 : ℤ)) * (32 : ℤ)))) else (((((((iter_1 + ((((((tid) % (4 : ℤ)) * (8 : ℤ)) + (((copy_700000_0) % (2 : ℤ)) * (4 : ℤ))) + (28 : ℤ)) - _s21)) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ)) + ((((iter_1) % (4 : ℤ)) * (32 : ℤ)) + (128 : ℤ))))) + _s14), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ))))) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * ((((toSigned .w32 (((if ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s34) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s34) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((((_s34) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p32 then (_s33 % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ))))) * (e_input_codes_problem_a [((((((_s25 + _s1) + _s4) + _s26) + _s27) + (8 : ℤ)) - _s16), j_0])))) else ((((0 : ℤ)) : ℤ) : ℝ)) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)),
      e_input_codes_problem_a [
        cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256 +
        ((tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 240 else iter_1 * 32) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8), j_0] *
      Real.exp (Real.log ((2 : ℤ) : ℝ) *
        ((((e_input_sfa [0,
            cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256 +
            ((tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 240 else iter_1 * 32) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8), j_0 / 512] /
          ((256 : ℤ) ^ ((j_0 / 128) % 4).toNat)) % 256 - 127 : ℤ) : ℝ))) *
      (e_input_codes_problem_b [
        max (0 : ℤ) (e_input_codes_problem_grouped_layout [
          cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256]),
        cut_131 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 128 +
          (((64 + (tid / 4) % 8) + ((tid / 32) % 2) * 32) + ((copy_700000_0 / 2) % 4) * 8), j_0] *
       Real.exp (Real.log ((2 : ℤ) : ℝ) *
        ((((e_input_sfb [
            max (0 : ℤ) (e_input_codes_problem_grouped_layout [
              cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256]),
            cut_131 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 128 +
              (((64 + (tid / 4) % 8) + ((tid / 32) % 2) * 32) + ((copy_700000_0 / 2) % 4) * 8), j_0 / 512] /
          ((256 : ℤ) ^ ((j_0 / 128) % 4).toNat)) % 256 - 127 : ℤ) : ℝ))))) := by
  obtain ⟨hK, hc136_b, hc136_eq, hc131_b, hc131_eq, haddr1, _, hmem_gl, hgl_rng, hrowOff, hrowA, hcolB, ht320, ht448, hMhi, htid_b⟩ := h_grouped_facts H
  have hc0 := H.h_copy_700000_0_lo; have hc1 := H.h_copy_700000_0_hi
  have hi10 := H.h_iter_1_lo; have hi11 := H.h_iter_1_hi
  set K : ℤ := ((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))
  set T : ℤ := iter_0 * (18446744073709551616 : ℤ)
  set c136 : ℤ := cut_136 K T
  set c131 : ℤ := cut_131 K T
  set rowOff : ℤ := (tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 240 else iter_1 * 32) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8
  set rowA : ℤ := c136 * 256 + rowOff
  set colB : ℤ := c131 * 128 + (((64 + (tid / 4) % 8) + ((tid / 32) % 2) * 32) + ((copy_700000_0 / 2) % 4) * 8)
  have hro_all := h_w_row_off_site851 (iter_0 % 2) iter_1 (tid % 4) (copy_700000_0 % 2) (copy_700000_0 / 8)
    (by clear * -; omega) ⟨hi10, hi11⟩ (by clear * -; omega) (by clear * -; omega) (by clear * - hc0 hc1; omega)
  have hd_eq : (copy_700000_0 / 8 + iter_0) % 2 = (copy_700000_0 / 8 + iter_0 % 2) % 2 := by clear * -; omega
  have hd_eq2 : ((copy_700000_0 / 8) % 18446744073709551616 % 2 + iter_0) % 2 = (copy_700000_0 / 8 + iter_0 % 2) % 2 := by clear * - hc0 hc1; omega
  have hi01_eq : (iter_0 + iter_1) % 2 = (iter_0 % 2 + iter_1) % 2 := by clear * -; omega
  have hi02_eq : (iter_0 + (iter_1 / 2) % 18446744073709551616) % 2 = (iter_0 % 2 + iter_1 / 2) % 2 := by clear * - hi10 hi11; omega
  have hi04_eq : (iter_0 + (iter_1 / 4) % 18446744073709551616) % 2 = (iter_0 % 2 + iter_1 / 4) % 2 := by clear * - hi10 hi11; omega
  have hrowOff_eq : rowOff = (tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 240 else iter_1 * 32) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0 % 2) % 2) * 8 := by dsimp only [rowOff]; rw [hd_eq]
  have hc136_256 : (((ctaidX + iter_0 * 148) / 256) * 2048 +
      (((ctaidX + iter_0 * 148) % 256) % min 8 ((e_sz_M + 255) / 256 - (ctaidX + iter_0 * 148) / 256 * 8)) * 256) = c136 * 256 := by
    rw [hc136_eq]; ring
  have hcond_row : (((((ctaidX + iter_0 * 148) / 256 * 2048 +
      (ctaidX + iter_0 * 148) % 256 % min 8 ((e_sz_M + 255) / 256 - (ctaidX + iter_0 * 148) / 256 * 8) * 256) +
      (((((((248 + tid % 4 * 2) + copy_700000_0 % 2) % 18446744073709551616 - iter_0 % 2 * 16) -
        ((copy_700000_0 / 8) % 18446744073709551616 % 2 + iter_0) % 2 * 8) -
        (iter_0 + iter_1) % 2 * 32) -
        (iter_0 + (iter_1 / 2) % 18446744073709551616) % 2 * 64) -
        (iter_0 + (iter_1 / 4) % 18446744073709551616) % 2 * 128)))) = rowA := by
    rw [hc136_256, hd_eq2, hi01_eq, hi02_eq, hi04_eq]
    have hm248 : (248 + tid % 4 * 2 + copy_700000_0 % 2) % 18446744073709551616 = 248 + tid % 4 * 2 + copy_700000_0 % 2 := by clear * - htid_b hc0 hc1; omega
    rw [hm248]
    dsimp only [rowA]; rw [hrowOff_eq]; linarith only [hro_all.2.2.1]
  rw [hcond_row, if_pos hrowA]
  apply Finset.sum_congr rfl
  intro j_0 hj_0
  rw [Finset.mem_Ico] at hj_0
  extract_lets s0 s1 s2 s3 s4 s5 s6 p7 p8 s9 p10 p11 s12 s13 s14 s15 s16 p17 p18 s19 s20 s21 s22 s23 p24 s25 s26 s27 s28 s29 p30 s31 p32 s33 s34
  have hs14_grp : s1 + s4 = c136 * 256 := hc136_256
  have hs5_eq : s5 = (((64 + (tid / 4) % 8) + ((tid / 32) % 2) * 32) + ((copy_700000_0 / 2) % 4) * 8) := by
    dsimp only [s5]
    rw [show (tid / 4) % 18446744073709551616 = tid / 4 by clear * - htid_b; omega,
        show (tid / 32) % 18446744073709551616 = tid / 32 by clear * - htid_b; omega,
        show (copy_700000_0 / 2) % 18446744073709551616 = copy_700000_0 / 2 by clear * - hc0 hc1; omega]
    have hm64 : (((tid / 4) % 8 + ((tid / 32) % 4) * 32) + ((copy_700000_0 / 2) % 4) * 8) % 18446744073709551616 =
        ((tid / 4) % 8 + ((tid / 32) % 4) * 32) + ((copy_700000_0 / 2) % 4) * 8 := by clear * - htid_b hc0 hc1; omega
    rw [hm64]; clear * - htid_b hc0 hc1; omega
  have hb_col : s2 / s3 * 128 + s5 = colB := by
    rw [hs5_eq]; change ((ctaidX + iter_0 * 148) % 256 / min 8 ((e_sz_M + 255) / 256 - (ctaidX + iter_0 * 148) / 256 * 8)) * 128 + _ = colB
    rw [← hc131_eq]
  have hs6_eq : s6 = (iter_0 % 2 + iter_1 / 4) % 2 := hi04_eq
  have hs9_eq : s9 = (iter_0 % 2 + iter_1 / 2) % 2 := hi02_eq
  have hs13_eq : s13 = c136 := rfl
  have hs14_eq : s14 = c136 * 256 := rfl
  have hs15_eq : s15 = (copy_700000_0 / 8 + iter_0 % 2) % 2 := hd_eq2
  have hs16_eq : s16 = (copy_700000_0 / 8 + iter_0 % 2) % 2 * 8 := by dsimp only [s16]; rw [hs15_eq]
  have hs21_eq : s21 = (copy_700000_0 / 8 + iter_0 % 2) % 2 * 32 := by dsimp only [s21]; rw [hs15_eq]
  have hs22_eq : s22 = (iter_0 % 2 + iter_1) % 2 * 32 := by dsimp only [s22]; rw [hi01_eq]
  have hs23_eq : s23 = (iter_0 % 2 + iter_1 / 2) % 2 * 64 := by dsimp only [s23]; rw [hs9_eq]
  have hs20_eq : s20 = 99 + tid % 4 * 8 + copy_700000_0 % 2 * 4 := by dsimp only [s20]; clear * - htid_b hc0 hc1; omega
  have hs19_eq : s19 = ((120 + tid % 4 * 2 + copy_700000_0 % 2) - iter_0 % 2 * 16) - (copy_700000_0 / 8 + iter_0 % 2) % 2 * 8 := by
    dsimp only [s19]; rw [hs16_eq]
    rw [show (120 + tid % 4 * 2 + copy_700000_0 % 2) % 18446744073709551616 = 120 + tid % 4 * 2 + copy_700000_0 % 2 by clear * - htid_b hc0 hc1; omega]
  have hs25_eq : s25 = (1 - (iter_0 % 2 + iter_1) % 2) * 32 + (tid % 4 * 2 + copy_700000_0 % 2) + (1 - (iter_0 % 2 + iter_1 / 4) % 2) * 128 := by
    dsimp only [s25]; rw [hs6_eq, hi01_eq, h_w_bv64_xor1 _ (by clear * -; omega) (by clear * -; omega), h_w_bv64_xor1 _ (by clear * -; omega) (by clear * -; omega)]
    rw [show (tid % 4 * 2 + copy_700000_0 % 2) % 18446744073709551616 = tid % 4 * 2 + copy_700000_0 % 2 by clear * - htid_b hc0 hc1; omega]
  have hs26_eq : s26 = (1 - iter_0 % 2) * 16 := by
    dsimp only [s26]; rw [h_w_bv64_xor1 _ (by clear * -; omega) (by clear * -; omega)]
  have hs27_eq : s27 = (1 - (iter_0 % 2 + iter_1 / 2) % 2) * 64 := by
    dsimp only [s27]; rw [hs9_eq, h_w_bv64_xor1 _ (by clear * -; omega) (by clear * -; omega)]
  have hrow_a_bv : (((((s25 + s1) + s4) + s26) + s27) + 8) - s16 = rowA := by
    rw [hs25_eq, hs26_eq, hs27_eq, hs16_eq]
    have hsum : (((((((1 - (iter_0 % 2 + iter_1) % 2) * 32 + (tid % 4 * 2 + copy_700000_0 % 2) +
        (1 - (iter_0 % 2 + iter_1 / 4) % 2) * 128) + s1) + s4) + (1 - iter_0 % 2) * 16) +
        (1 - (iter_0 % 2 + iter_1 / 2) % 2) * 64) + 8) - (copy_700000_0 / 8 + iter_0 % 2) % 2 * 8 =
      (s1 + s4) + ((1 - (iter_0 % 2 + iter_1) % 2) * 32 + (1 - (iter_0 % 2 + iter_1 / 4) % 2) * 128 +
        (1 - iter_0 % 2) * 16 + (1 - (iter_0 % 2 + iter_1 / 2) % 2) * 64 +
        (tid % 4 * 2 + copy_700000_0 % 2) + 8 - (copy_700000_0 / 8 + iter_0 % 2) % 2 * 8) := by ring
    rw [hsum, hs14_grp, hro_all.2.2.2.1]; dsimp only [rowA]; rw [hrowOff_eq]
  have hrow_sfa_bv : ((((s25 + s26) + s14) + s27) + 8) - s16 = rowA := by
    rw [hs25_eq, hs26_eq, hs27_eq, hs14_eq, hs16_eq]; dsimp only [rowA]; rw [hrowOff_eq]; linarith only [hro_all.2.2.2.1]
  have hrow_pad : rowA < tmapDim_320_0 := by rw [ht320]; clear * - hrowA; omega
  have hp24_true : p24 := by
    dsimp only [p24, p7, p11, p8, p10, p18, p17]
    rw [hs6_eq, hs9_eq, hs14_eq, hs16_eq, hs19_eq, hs20_eq, hs21_eq, hs22_eq, hs23_eq, hi01_eq]
    rw [show (24 + tid % 4 * 2 + copy_700000_0 % 2) % 18446744073709551616 = 24 + tid % 4 * 2 + copy_700000_0 % 2 by clear * - htid_b hc0 hc1; omega,
        show (56 + tid % 4 * 2 + copy_700000_0 % 2) % 18446744073709551616 = 56 + tid % 4 * 2 + copy_700000_0 % 2 by clear * - htid_b hc0 hc1; omega,
        show (88 + tid % 4 * 2 + copy_700000_0 % 2) % 18446744073709551616 = 88 + tid % 4 * 2 + copy_700000_0 % 2 by clear * - htid_b hc0 hc1; omega]
    exact h_w_sfa_guard_nk_site851 (iter_0 % 2) iter_1 (tid % 4) (copy_700000_0 % 2) ((copy_700000_0 / 8 + iter_0 % 2) % 2) (c136 * 256) tmapDim_320_0
      (by clear * -; omega) ⟨hi10, hi11⟩ (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
      (by dsimp only [rowA] at hrow_pad; rw [hrowOff_eq] at hrow_pad; exact hrow_pad)
  have hs28_eq : s28 = e_input_sfa [0, rowA, j_0 / 512] % 4294967296 := by
    dsimp only [s28]; rw [if_pos hp24_true, hrow_sfa_bv, h_w_j512_bits j_0 hj_0.1 hj_0.2]
  have hsfa_inner_row : ((if p7 then (s19 - s22) - s23
      else if iter_0 % 2 = 0 then (((s20 - s21) - iter_1) / 4) % 18446744073709551616 + (224 - iter_1 % 4 * 32)
      else ((((iter_1 + (((tid % 4 * 8 + copy_700000_0 % 2 * 4) + 28) - s21)) % 4294967296) / 4) % 32) + (iter_1 % 4 * 32 + 128)) + s14) = rowA := by
    dsimp only [p7]; simp only [hs6_eq, hs14_eq, hs19_eq, hs20_eq, hs21_eq, hs22_eq, hs23_eq]
    dsimp only [rowA]; rw [hrowOff_eq]; linarith only [hro_all.2.2.2.2]
  have hm_rng := H.h_mem_32_range (p_0 + c136 * 256 * 4)
  have hs29_eq : s29 = mem_32 (p_0 + c136 * 256 * 4) := by dsimp only [s29]; rw [hs13_eq, haddr1]
  have hsfb_grp : (if p30 then s29 else 0) = max (0 : ℤ) (e_input_codes_problem_grouped_layout [c136 * 256]) := by
    dsimp only [p30]; rw [hs29_eq]
    split_ifs with hpos
    · have hm_eq := h_w_toSigned32_pos_eq _ hm_rng.1 hm_rng.2 hpos
      rw [hmem_gl] at hpos; rw [← hm_eq, hmem_gl]; clear * - hpos hgl_rng; rcases hgl_rng with h | h <;> omega
    · rw [hmem_gl] at hpos; clear * - hpos hgl_rng; rcases hgl_rng with h | h <;> omega
  have hp32_true : p32 := by
    dsimp only [p32, s31, p30]; rw [hs29_eq, ht448]
    split_ifs with hpos
    · have hm_eq := h_w_toSigned32_pos_eq _ hm_rng.1 hm_rng.2 hpos
      have hm_lt4 : mem_32 (p_0 + c136 * 256 * 4) < 4 := by
        rw [← hm_eq, hmem_gl]; clear * - hgl_rng; rcases hgl_rng with h | h <;> omega
      clear * - hm_rng hm_lt4 hj_0; omega
    · clear * - hj_0; omega
  have hs33_eq : s33 = e_input_sfb [max (0 : ℤ) (e_input_codes_problem_grouped_layout [c136 * 256]), colB, j_0 / 512] := by
    dsimp only [s33]; rw [hsfb_grp, hs5_eq, h_w_j512_bits j_0 hj_0.1 hj_0.2]; rw [add_comm _ (c131 * 128)]; try rfl
  have hs34_eq : s34 = e_input_sfb [max (0 : ℤ) (e_input_codes_problem_grouped_layout [c136 * 256]), colB, j_0 / 512] % 4294967296 := by
    dsimp only [s34]; rw [if_pos hp32_true, hs33_eq]
  rw [hs14_grp, hb_col, hrow_a_bv, hs28_eq, if_pos hp24_true, hsfa_inner_row, h_w_j512_bits j_0 hj_0.1 hj_0.2,
      hs34_eq, if_pos hp32_true, hs33_eq]
  rw [h_w_byte_extract (e_input_sfa [0, rowA, j_0 / 512]) j_0 hj_0.1 hj_0.2,
      h_w_byte_extract (e_input_sfb [max 0 (e_input_codes_problem_grouped_layout [c136 * 256]), colB, j_0 / 512]) j_0 hj_0.1 hj_0.2]
  ring

private lemma h_kl_eq_canon :
    (if (((0 : ℤ) ≤ (((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (248 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ)))) ∧ ((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (248 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((8 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((512 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ));
    let _s2 : ℤ := (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s3 : ℤ := ((_s0 * (2048 : ℤ)) + ((_s1 % _s2) * (256 : ℤ)));
    let _s4 : ℤ := ((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ));
    let _s5 : ℤ := ((_s4 * (8 : ℤ)) % (4294967296 : ℤ));
    let _s6 : ℤ := (((((((copy_700000_0) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1048576 : ℤ)) % (18446744073709551616 : ℤ));
    let _s7 : ℤ := (((((((((((((((((BitVec.ofNat 32 ((((((((((iter_0) % (2 : ℤ)) * (244 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + (8 : ℤ)) - _s5) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((_s6) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) / (65536 : ℤ))) % (32 : ℤ)) * (32 : ℤ)) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ))) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (1024 : ℤ))) + ((j_1) % (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (256 : ℤ))) - (4096 : ℤ)) % (4294967296 : ℤ))) / (32 : ℤ));
    let _s8 : ℤ := ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ));
    let _s9 : ℤ := (cut_136 (_s8) ((iter_0 * (18446744073709551616 : ℤ))));
    let _s10 : ℤ := (mem_32 ((((((_s9 * (256 : ℤ)) % (4294967296 : ℤ)) * (4 : ℤ)) + p_0) % (18446744073709551616 : ℤ))));
    let _p11 : Prop := ((toSigned .w32 (_s10)) > (0 : ℤ));
    let _s12 : ℤ := ((j_0 + (if _p11 then (_s10 * (8 : ℤ)) else (0 : ℤ))) % (4294967296 : ℤ));
    let _p13 : Prop := (((((_s12) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s12 < tmapDim_448_1));
    let _s14 : ℤ := (if _p11 then ((toSigned .w32 _s10) % (18446744073709551616 : ℤ)) else (0 : ℤ));
    let _s15 : ℤ := ((toSigned .w32 ((((((((BitVec.ofNat 32 (((((((((iter_0) % (2 : ℤ)) * (244 : ℤ)) + (248 : ℤ)) - (iter_1 * (32 : ℤ))) - _s5) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((_s6) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) / (65536 : ℤ))) % (32 : ℤ))) % (18446744073709551616 : ℤ));
    let _s16 : ℤ := ((toSigned .w32 ((((((((BitVec.ofNat 32 (((((((iter_1 * (32 : ℤ)) + (((iter_0) % (2 : ℤ)) * (244 : ℤ))) + (8 : ℤ)) - _s5) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((_s6) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) / (65536 : ℤ))) % (32 : ℤ))) % (18446744073709551616 : ℤ));
    let _s17 : ℤ := (((toSigned .w32 (((cut_131 (_s8) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) * (128 : ℤ)) % (18446744073709551616 : ℤ));
    let _s18 : ℤ := (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) - (128 : ℤ)) % (18446744073709551616 : ℤ));
    let _s19 : ℤ := (if _p13 then ((e_input_sfb [_s14, (((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then _s15 else _s16) + _s17) + _s18), j_0]) % (4294967296 : ℤ)) else (0 : ℤ));
    let _s20 : ℤ := (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ));
    let _s21 : ℤ := ((_s4 * (8 : ℤ)) % (18446744073709551616 : ℤ));
    let _s22 : ℤ := (((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _s23 : ℤ := (((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _s24 : ℤ := (((((((_s20 + (248 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s21) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - (_s22 * (64 : ℤ))) - (_s23 * (128 : ℤ))) % (18446744073709551616 : ℤ));
    let _p25 : Prop := (_s23 = (1 : ℤ));
    let _p26 : Prop := ((((iter_0 + iter_1)) % (2 : ℤ)) = (1 : ℤ));
    let _p27 : Prop := (_s22 = (1 : ℤ));
    let _p28 : Prop := (_p26 ∧ _p27);
    let _s29 : ℤ := ((_s9 * (256 : ℤ)) % (4294967296 : ℤ));
    let _s30 : ℤ := (((_s29 + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (4294967296 : ℤ));
    let _p31 : Prop := (((((iter_0 + iter_1)) % (2 : ℤ)) = (0 : ℤ)) ∧ _p27);
    let _p32 : Prop := (_p26 ∧ (_s22 = (0 : ℤ)));
    let _s33 : ℤ := (((((tid) % (4 : ℤ)) * (8 : ℤ)) + (((copy_700000_0) % (2 : ℤ)) * (4 : ℤ))) % (4294967296 : ℤ));
    let _s34 : ℤ := ((_s33 + (99 : ℤ)) % (4294967296 : ℤ));
    let _s35 : ℤ := ((_s4 * (32 : ℤ)) % (4294967296 : ℤ));
    let _p36 : Prop := ((_p25 ∧ ((_p28 ∧ (((((_s30 + (24 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)) ∨ ((¬ _p28) ∧ ((_p31 ∧ (((((_s30 + (56 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)) ∨ ((¬ _p31) ∧ ((_p32 ∧ (((((_s30 + (88 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)) ∨ ((¬ _p32) ∧ (((((_s30 + (120 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)))))))) ∨ ((_s23 = (0 : ℤ)) ∧ ((((((_s29 + ((((((((((_s34 - (((iter_0) % (2 : ℤ)) * (64 : ℤ))) - _s35) - (_s23 * (4 : ℤ))) - (_s22 * (2 : ℤ))) - (((iter_0 + iter_1)) % (2 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ))) + (224 : ℤ)) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - (_s22 * (64 : ℤ))) % (4294967296 : ℤ)) < tmapDim_320_0)));
    let _s37 : ℤ := ((toSigned .w32 ((_s9) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    let _s38 : ℤ := ((_s37 * (256 : ℤ)) % (18446744073709551616 : ℤ));
    let _s39 : ℤ := (if _p36 then ((e_input_sfa [(0 : ℤ), (_s38 + _s24), j_0]) % (4294967296 : ℤ)) else (0 : ℤ));
    let _s40 : ℤ := (_s37 * (256 : ℤ));
    (((e_input_codes_problem_b [(max ((0 : ℤ)) ((e_input_codes_problem_grouped_layout [_s3]))), (((_s1 / _s2) * (128 : ℤ)) + (((((((BitVec.ofNat 32 ((((((((((_s7) % (128 : ℤ)) * (128 : ℤ)) + ((((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16384 : ℤ))) + ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) * (32768 : ℤ))) + ((j_1) % (128 : ℤ))) + (139264 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((((_s7) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (8192 : ℤ)) % (16384 : ℤ)) / (128 : ℤ))), ((j_1 + (j_0 * (512 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp ((((((toSigned .w32 (((if ((((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s19) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s19) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((_s19) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p13 then ((((e_input_sfb [_s14, (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then ((_s15 + _s17) + _s18) else ((_s16 + _s17) + _s18)), j_0]) % (4294967296 : ℤ))) % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ) * (Real.log (((((2 : ℤ)) : ℤ) : ℝ))))))) * ((e_input_codes_problem_a [(_s3 + _s24), ((j_1 + (j_0 * (512 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp ((((((toSigned .w32 (((if ((((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s39) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s39) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((_s39) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p36 then ((((e_input_sfa [(0 : ℤ), (if _p25 then (if _p28 then (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s38 + (((_s20 + (24 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s38 + (((_s20 + (8 : ℤ)) - _s21) % (18446744073709551616 : ℤ)))) else (if _p31 then (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s38 + (((_s20 + (56 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s38 + (((_s20 + (40 : ℤ)) - _s21) % (18446744073709551616 : ℤ)))) else (if _p32 then (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s38 + (((_s20 + (88 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s38 + (((_s20 + (72 : ℤ)) - _s21) % (18446744073709551616 : ℤ)))) else (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s38 + (((_s20 + (120 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s38 + (((_s20 + (104 : ℤ)) - _s21) % (18446744073709551616 : ℤ))))))) else (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then ((_s40 + ((toSigned .w32 (((((((_s34 - ((iter_1) % (8 : ℤ))) - _s35) % (4294967296 : ℤ))) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) + (((224 : ℤ) - (((iter_1) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) else ((_s40 + ((toSigned .w32 ((((((((((_s33 + ((iter_1) % (8 : ℤ))) + (28 : ℤ)) - _s35) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) + (((((iter_1) % (4 : ℤ)) * (32 : ℤ)) + (128 : ℤ)) % (18446744073709551616 : ℤ))))), j_0]) % (4294967296 : ℤ))) % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ) * (Real.log (((((2 : ℤ)) : ℤ) : ℝ))))))))))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((8 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((512 : ℤ)), ((((0 : ℤ)) : ℤ) : ℝ)))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)),
      e_input_codes_problem_a [
        cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256 +
        ((tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 240 else iter_1 * 32) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8), j_0] *
      Real.exp (Real.log ((2 : ℤ) : ℝ) *
        ((((e_input_sfa [0,
            cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256 +
            ((tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 240 else iter_1 * 32) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8), j_0 / 512] /
          ((256 : ℤ) ^ ((j_0 / 128) % 4).toNat)) % 256 - 127 : ℤ) : ℝ))) *
      (e_input_codes_problem_b [
        max (0 : ℤ) (e_input_codes_problem_grouped_layout [
          cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256]),
        cut_131 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 128 +
          (((64 + (tid / 4) % 8) + ((tid / 32) % 2) * 32) + ((copy_700000_0 / 2) % 4) * 8), j_0] *
       Real.exp (Real.log ((2 : ℤ) : ℝ) *
        ((((e_input_sfb [
            max (0 : ℤ) (e_input_codes_problem_grouped_layout [
              cut_136 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256]),
            cut_131 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 128 +
              (((64 + (tid / 4) % 8) + ((tid / 32) % 2) * 32) + ((copy_700000_0 / 2) % 4) * 8), j_0 / 512] /
          ((256 : ℤ) ^ ((j_0 / 128) % 4).toNat)) % 256 - 127 : ℤ) : ℝ))))) := by
  obtain ⟨hK, hc136_b, hc136_eq, hc131_b, hc131_eq, _, haddr2, hmem_gl, hgl_rng, hrowOff, hrowA, hcolB, ht320, ht448, hMhi, htid_b⟩ := h_grouped_facts H
  have hc0 := H.h_copy_700000_0_lo; have hc1 := H.h_copy_700000_0_hi
  have hi10 := H.h_iter_1_lo; have hi11 := H.h_iter_1_hi
  set K : ℤ := ((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))
  set T : ℤ := iter_0 * (18446744073709551616 : ℤ)
  set c136 : ℤ := cut_136 K T
  set c131 : ℤ := cut_131 K T
  set rowOff : ℤ := (tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 240 else iter_1 * 32) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0) % 2) * 8
  set rowA : ℤ := c136 * 256 + rowOff
  set colB : ℤ := c131 * 128 + (((64 + (tid / 4) % 8) + ((tid / 32) % 2) * 32) + ((copy_700000_0 / 2) % 4) * 8)
  have hro_all := h_w_row_off_site851 (iter_0 % 2) iter_1 (tid % 4) (copy_700000_0 % 2) (copy_700000_0 / 8)
    (by clear * -; omega) ⟨hi10, hi11⟩ (by clear * -; omega) (by clear * -; omega) (by clear * - hc0 hc1; omega)
  have hd_eq : (copy_700000_0 / 8 + iter_0) % 2 = (copy_700000_0 / 8 + iter_0 % 2) % 2 := by clear * -; omega
  have hd_eq_kl : ((copy_700000_0 / 8) % 18446744073709551616 + iter_0) % 2 = (copy_700000_0 / 8 + iter_0 % 2) % 2 := by clear * - hc0 hc1; omega
  have hi01_eq : (iter_0 + iter_1) % 2 = (iter_0 % 2 + iter_1) % 2 := by clear * -; omega
  have hi02_eq : (iter_0 + (iter_1 / 2) % 18446744073709551616) % 2 = (iter_0 % 2 + iter_1 / 2) % 2 := by clear * - hi10 hi11; omega
  have hi04_eq : (iter_0 + (iter_1 / 4) % 18446744073709551616) % 2 = (iter_0 % 2 + iter_1 / 4) % 2 := by clear * - hi10 hi11; omega
  have hrowOff_eq : rowOff = (tid % 4 * 2 + copy_700000_0 % 2) +
      (if iter_0 % 2 = 0 then 240 else iter_1 * 32) -
      (if iter_0 % 2 = 0 then iter_1 * 32 else 0) + 8 -
      ((copy_700000_0 / 8 + iter_0 % 2) % 2) * 8 := by dsimp only [rowOff]; rw [hd_eq]
  have hc136_256 : (((ctaidX + iter_0 * 148) / 256) * 2048 +
      (((ctaidX + iter_0 * 148) % 256) % min 8 ((e_sz_M + 255) / 256 - (ctaidX + iter_0 * 148) / 256 * 8)) * 256) = c136 * 256 := by
    rw [hc136_eq]; ring
  have hrowOff_sub : (((((((tid % 4 * 2 + copy_700000_0 % 2) + 248) - iter_0 % 2 * 16) -
      ((copy_700000_0 / 8) % 18446744073709551616 + iter_0) % 2 * 8) -
      (iter_0 + iter_1) % 2 * 32) -
      (iter_0 + (iter_1 / 2) % 18446744073709551616) % 2 * 64) -
      (iter_0 + (iter_1 / 4) % 18446744073709551616) % 2 * 128) % 18446744073709551616 = rowOff := by
    rw [hd_eq_kl, hi01_eq, hi02_eq, hi04_eq]
    have heq : (((((((tid % 4 * 2 + copy_700000_0 % 2) + 248) - iter_0 % 2 * 16) -
        (copy_700000_0 / 8 + iter_0 % 2) % 2 * 8) -
        (iter_0 % 2 + iter_1) % 2 * 32) -
        (iter_0 % 2 + iter_1 / 2) % 2 * 64) -
        (iter_0 % 2 + iter_1 / 4) % 2 * 128) = rowOff := by
      rw [hrowOff_eq]; linarith only [hro_all.2.2.1]
    rw [heq]; exact Int.emod_eq_of_lt hrowOff.1 (by clear * - hrowOff; omega)
  have houter_row : (((ctaidX + iter_0 * 148) / 256 * 2048 +
      (ctaidX + iter_0 * 148) % 256 % min 8 ((e_sz_M + 255) / 256 - (ctaidX + iter_0 * 148) / 256 * 8) * 256) +
      (((((((tid % 4 * 2 + copy_700000_0 % 2) + 248) - iter_0 % 2 * 16) -
        ((copy_700000_0 / 8) % 18446744073709551616 + iter_0) % 2 * 8) -
        (iter_0 + iter_1) % 2 * 32) -
        (iter_0 + (iter_1 / 2) % 18446744073709551616) % 2 * 64) -
        (iter_0 + (iter_1 / 4) % 18446744073709551616) % 2 * 128) % 18446744073709551616) = rowA := by
    rw [hc136_256, hrowOff_sub]
  rw [houter_row, if_pos hrowA]
  apply h_w_sum_flatten_8_512
  intro j_0 hj0_lo hj0_hi j_1 hj1_lo hj1_hi
  extract_lets s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 p11 s12 p13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 p25 p26 p27 p28 s29 s30 p31 p32 s33 s34 s35 p36 s37 s38 s39 s40
  have hs3 : s3 = c136 * 256 := hc136_256
  have hs1div : s1 / s2 = c131 := hc131_eq.symm
  have hs4 : s4 = (copy_700000_0 / 8 + iter_0 % 2) % 2 := hd_eq_kl
  have hs5 : s5 = ((copy_700000_0 / 8 + iter_0 % 2) % 2) * 8 := by dsimp only [s5]; rw [hs4]; clear * -; omega
  have hs6_b : ((copy_700000_0 / 4) % 18446744073709551616) % 2 = (copy_700000_0 / 4) % 2 := by clear * - hc0 hc1; omega
  have hs6_eq : s6 = ((copy_700000_0 / 4) % 2 * 1048576) % 18446744073709551616 := by dsimp only [s6]; rw [hs6_b]
  have hbv7 : (((BitVec.ofNat 32 (((((((iter_0 % 2 * 244 + (if iter_0 % 2 = 0 then 240 else iter_1 * 32)) + 8) -
        s5) - (if iter_0 % 2 = 0 then iter_1 * 32 else 0)) % 4294967296) % 4294967296).toNat) |||
      BitVec.ofNat 32 (s6 % 4294967296).toNat).toNat : ℤ) / 65536) % 32 =
      ((copy_700000_0 / 4) % 2) * 16 := by
    rw [hs6_eq, h_w_bv_or_1048576 _ _ (by rw [hs5]; clear * - hi10 hi11; split_ifs <;> omega) (by rw [hs5]; clear * - hi10 hi11; split_ifs <;> omega) (by clear * -; omega) (by clear * -; omega)]
  have hbv15 : (((BitVec.ofNat 32 ((((((iter_0 % 2 * 244 + 248) - iter_1 * 32) - s5) % 4294967296) % 4294967296).toNat) |||
      BitVec.ofNat 32 (s6 % 4294967296).toNat).toNat : ℤ) / 65536) % 32 =
      ((copy_700000_0 / 4) % 2) * 16 := by
    rw [hs6_eq, h_w_bv_or_1048576 _ _ (by rw [hs5]; clear * - hi10 hi11; omega) (by rw [hs5]; clear * - hi10 hi11; omega) (by clear * -; omega) (by clear * -; omega)]
  have hbv16 : (((BitVec.ofNat 32 ((((((iter_1 * 32 + iter_0 % 2 * 244) + 8) - s5) % 4294967296) % 4294967296).toNat) |||
      BitVec.ofNat 32 (s6 % 4294967296).toNat).toNat : ℤ) / 65536) % 32 =
      ((copy_700000_0 / 4) % 2) * 16 := by
    rw [hs6_eq, h_w_bv_or_1048576 _ _ (by rw [hs5]; clear * - hi10 hi11; omega) (by rw [hs5]; clear * - hi10 hi11; omega) (by clear * -; omega) (by clear * -; omega)]
  set colOff : ℤ := (((64 + (tid / 4) % 8) + ((tid / 32) % 2) * 32) + ((copy_700000_0 / 2) % 4) * 8)
  have hcolOff_b : 0 ≤ colOff ∧ colOff < 128 := by dsimp only [colOff]; clear * - htid_b hc0 hc1; omega
  have hs7_eq : s7 = colOff := by
    dsimp only [s7]; rw [hbv7]
    rw [show (tid / 4) % 18446744073709551616 = tid / 4 by clear * - htid_b; omega,
        show (copy_700000_0 / 2) % 18446744073709551616 = copy_700000_0 / 2 by clear * - hc0 hc1; omega]
    try rw [show (tid / 32) % 18446744073709551616 = tid / 32 by clear * - htid_b; omega]
    rw [Int.emod_eq_of_lt (by clear * - htid_b hc0 hc1 hj1_lo hj1_hi; omega) (by clear * - htid_b hc0 hc1 hj1_lo hj1_hi; omega)]
    dsimp only [colOff]; clear * - htid_b hc0 hc1 hj1_lo hj1_hi; omega
  have hb_col_kl : (s1 / s2 * 128 +
      ((((BitVec.ofNat 32 (((((((s7 % 128) * 128 + ((j_1 / 128) % 18446744073709551616 % 2) * 16384) +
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
  have hs18_eq : s18 = ((tid / 4) % 8 + (tid / 32) * 32 + ((copy_700000_0 / 2) % 2) * 8) - 128 := by
    dsimp only [s18]; clear * - htid_b hc0 hc1; omega
  have hsfb_col_kl : ((((copy_700000_0 / 4) % 2) * 16 + c131 * 128) + (((tid / 4) % 8 + (tid / 32) * 32 + ((copy_700000_0 / 2) % 2) * 8) - 128)) = colB := by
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
    have heq : (((((((tid % 4 * 2 + copy_700000_0 % 2) + 248) - iter_0 % 2 * 16) -
        (copy_700000_0 / 8 + iter_0 % 2) % 2 * 8) - (iter_0 % 2 + iter_1) % 2 * 32) -
        (iter_0 % 2 + iter_1 / 2) % 2 * 64) - (iter_0 % 2 + iter_1 / 4) % 2 * 128) = rowOff := by
      rw [hrowOff_eq]; linarith only [hro_all.2.2.1]
    rw [heq]; exact Int.emod_eq_of_lt hrowOff.1 (by clear * - hrowOff; omega)
  have hs37_eq : s37 = c136 := by
    dsimp only [s37]; rw [hs9_eq]
    have hc136_hi : c136 < 2147483648 := by clear * - hc136_b hMhi; omega
    rw [h_w_toSigned32_eq c136 hc136_b.1 hc136_hi]; exact Int.emod_eq_of_lt hc136_b.1 (by clear * - hc136_hi; omega)
  have hs38_eq : s38 = c136 * 256 := by dsimp only [s38]; rw [hs37_eq]; clear * - hc136_b hMhi; omega
  have hs40_eq : s40 = c136 * 256 := by dsimp only [s40]; rw [hs37_eq]
  have hs29_eq : s29 = c136 * 256 := by dsimp only [s29]; rw [hs9_eq]; clear * - hc136_b hMhi; omega
  have hs30_eq : s30 = c136 * 256 + tid % 4 * 2 + copy_700000_0 % 2 := by
    dsimp only [s30]; rw [hs29_eq]; clear * - hc136_b hMhi htid_b hc0 hc1; omega
  have hs33_eq : s33 = tid % 4 * 8 + copy_700000_0 % 2 * 4 := by dsimp only [s33]; clear * - htid_b hc0 hc1; omega
  have hs34_eq : s34 = tid % 4 * 8 + copy_700000_0 % 2 * 4 + 99 := by dsimp only [s34]; rw [hs33_eq]; clear * - htid_b hc0 hc1; omega
  have hs35_eq : s35 = ((copy_700000_0 / 8 + iter_0 % 2) % 2) * 32 := by dsimp only [s35]; rw [hs4]; clear * -; omega
  have hrow_pad : rowA < tmapDim_320_0 := by rw [ht320]; clear * - hrowA; omega
  have hp36_true : p36 := by
    dsimp only [p36, p25, p28, p26, p27, p31, p32]
    rw [hs22_eq, hs23_eq, hs29_eq, hs30_eq, hs34_eq, hs35_eq, hs5, hi01_eq]
    exact h_w_sfa_guard_kl_site851 (iter_0 % 2) iter_1 (tid % 4) (copy_700000_0 % 2) ((copy_700000_0 / 8 + iter_0 % 2) % 2) (c136 * 256) tmapDim_320_0
      (by clear * -; omega) ⟨hi10, hi11⟩ (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
      (by clear * - hc136_b; omega) (by clear * - hc136_b hMhi; omega)
      (by dsimp only [rowA] at hrow_pad; rw [hrowOff_eq] at hrow_pad; exact hrow_pad)
  have hs39_eq : s39 = e_input_sfa [0, rowA, j_0] % 4294967296 := by
    dsimp only [s39]; rw [if_pos hp36_true, hs38_eq, hs24_eq]
  have hsfa_kl_row :
      (if p25 then
        if p28 then (if iter_0 % 2 = 0 then s38 + ((s20 + 24) - s21) % 18446744073709551616 else s38 + ((s20 + 8) - s21) % 18446744073709551616)
        else if p31 then (if iter_0 % 2 = 0 then s38 + ((s20 + 56) - s21) % 18446744073709551616 else s38 + ((s20 + 40) - s21) % 18446744073709551616)
        else if p32 then (if iter_0 % 2 = 0 then s38 + ((s20 + 88) - s21) % 18446744073709551616 else s38 + ((s20 + 72) - s21) % 18446744073709551616)
        else (if iter_0 % 2 = 0 then s38 + ((s20 + 120) - s21) % 18446744073709551616 else s38 + ((s20 + 104) - s21) % 18446744073709551616)
      else if iter_0 % 2 = 0 then
        (s40 + toSigned .w32 (((((s34 - iter_1 % 8) - s35) % 4294967296) / 4) % 4294967296) % 18446744073709551616) +
          (224 - iter_1 % 4 * 32) % 18446744073709551616
      else
        (s40 + toSigned .w32 (((((((s33 + iter_1 % 8) + 28) - s35) % 4294967296) / 4) % 32) % 4294967296) % 18446744073709551616) +
          (iter_1 % 4 * 32 + 128) % 18446744073709551616) = rowA := by
    dsimp only [p25, p28, p26, p27, p31, p32]
    simp only [hs20_eq, hs21_eq, hs22_eq, hs23_eq, hs33_eq, hs34_eq, hs35_eq, hs38_eq, hs40_eq, hi01_eq]
    dsimp only [rowA]; rw [hrowOff_eq]
    exact h_w_sfa_kl_row_site851 (iter_0 % 2) iter_1 (tid % 4) (copy_700000_0 % 2) ((copy_700000_0 / 8 + iter_0 % 2) % 2) (c136 * 256)
      (by clear * -; omega) ⟨hi10, hi11⟩ (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
  have hsfb_kl_col : (if iter_0 % 2 = 0 then (s15 + s17) + s18 else (s16 + s17) + s18) = colB := by
    rw [hs15_eq, hs16_eq, hs17_eq, hs18_eq, ite_self, hsfb_col_kl]
  have hj_idx : (j_1 + j_0 * 512) % 18446744073709551616 = j_0 * 512 + j_1 := by clear * - hj0_lo hj0_hi hj1_lo hj1_hi; omega
  have hj_div512 : (j_0 * 512 + j_1) / 512 = j_0 := by clear * - hj0_lo hj0_hi hj1_lo hj1_hi; omega
  have hj_div128 : ((j_0 * 512 + j_1) / 128) % 4 = (j_1 / 128) % 4 := by clear * - hj0_lo hj0_hi hj1_lo hj1_hi; omega
  rw [hb_col_kl, hs3, hs24_eq, hs19_eq, hs39_eq, if_pos hp13_true, if_pos hp36_true, hs14_eq, hsfb_kl_col, hsfa_kl_row,
      hj_idx, hj_div512, hj_div128]
  rw [h_w_byte_extract_kl (e_input_sfb [max 0 (e_input_codes_problem_grouped_layout [c136 * 256]), colB, j_0]) j_1 hj1_lo hj1_hi,
      h_w_byte_extract_kl (e_input_sfa [0, rowA, j_0]) j_1 hj1_lo hj1_hi,
      mul_comm (_ : ℝ) (Real.log _), mul_comm (_ : ℝ) (Real.log _)]
  ring

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if (((0 : ℤ) ≤ (((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (248 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ)))) ∧ ((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (248 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((8 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((512 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ));
    let _s2 : ℤ := (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s3 : ℤ := ((_s0 * (2048 : ℤ)) + ((_s1 % _s2) * (256 : ℤ)));
    let _s4 : ℤ := ((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ));
    let _s5 : ℤ := ((_s4 * (8 : ℤ)) % (4294967296 : ℤ));
    let _s6 : ℤ := (((((((copy_700000_0) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1048576 : ℤ)) % (18446744073709551616 : ℤ));
    let _s7 : ℤ := (((((((((((((((((BitVec.ofNat 32 ((((((((((iter_0) % (2 : ℤ)) * (244 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + (8 : ℤ)) - _s5) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((_s6) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) / (65536 : ℤ))) % (32 : ℤ)) * (32 : ℤ)) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ))) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (1024 : ℤ))) + ((j_1) % (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (256 : ℤ))) - (4096 : ℤ)) % (4294967296 : ℤ))) / (32 : ℤ));
    let _s8 : ℤ := ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ));
    let _s9 : ℤ := (cut_136 (_s8) ((iter_0 * (18446744073709551616 : ℤ))));
    let _s10 : ℤ := (mem_32 ((((((_s9 * (256 : ℤ)) % (4294967296 : ℤ)) * (4 : ℤ)) + p_0) % (18446744073709551616 : ℤ))));
    let _p11 : Prop := ((toSigned .w32 (_s10)) > (0 : ℤ));
    let _s12 : ℤ := ((j_0 + (if _p11 then (_s10 * (8 : ℤ)) else (0 : ℤ))) % (4294967296 : ℤ));
    let _p13 : Prop := (((((_s12) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s12 < tmapDim_448_1));
    let _s14 : ℤ := (if _p11 then ((toSigned .w32 _s10) % (18446744073709551616 : ℤ)) else (0 : ℤ));
    let _s15 : ℤ := ((toSigned .w32 ((((((((BitVec.ofNat 32 (((((((((iter_0) % (2 : ℤ)) * (244 : ℤ)) + (248 : ℤ)) - (iter_1 * (32 : ℤ))) - _s5) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((_s6) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) / (65536 : ℤ))) % (32 : ℤ))) % (18446744073709551616 : ℤ));
    let _s16 : ℤ := ((toSigned .w32 ((((((((BitVec.ofNat 32 (((((((iter_1 * (32 : ℤ)) + (((iter_0) % (2 : ℤ)) * (244 : ℤ))) + (8 : ℤ)) - _s5) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((_s6) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) / (65536 : ℤ))) % (32 : ℤ))) % (18446744073709551616 : ℤ));
    let _s17 : ℤ := (((toSigned .w32 (((cut_131 (_s8) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) * (128 : ℤ)) % (18446744073709551616 : ℤ));
    let _s18 : ℤ := (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) - (128 : ℤ)) % (18446744073709551616 : ℤ));
    let _s19 : ℤ := (if _p13 then ((e_input_sfb [_s14, (((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then _s15 else _s16) + _s17) + _s18), j_0]) % (4294967296 : ℤ)) else (0 : ℤ));
    let _s20 : ℤ := (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ));
    let _s21 : ℤ := ((_s4 * (8 : ℤ)) % (18446744073709551616 : ℤ));
    let _s22 : ℤ := (((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _s23 : ℤ := (((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _s24 : ℤ := (((((((_s20 + (248 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s21) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - (_s22 * (64 : ℤ))) - (_s23 * (128 : ℤ))) % (18446744073709551616 : ℤ));
    let _p25 : Prop := (_s23 = (1 : ℤ));
    let _p26 : Prop := ((((iter_0 + iter_1)) % (2 : ℤ)) = (1 : ℤ));
    let _p27 : Prop := (_s22 = (1 : ℤ));
    let _p28 : Prop := (_p26 ∧ _p27);
    let _s29 : ℤ := ((_s9 * (256 : ℤ)) % (4294967296 : ℤ));
    let _s30 : ℤ := (((_s29 + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (4294967296 : ℤ));
    let _p31 : Prop := (((((iter_0 + iter_1)) % (2 : ℤ)) = (0 : ℤ)) ∧ _p27);
    let _p32 : Prop := (_p26 ∧ (_s22 = (0 : ℤ)));
    let _s33 : ℤ := (((((tid) % (4 : ℤ)) * (8 : ℤ)) + (((copy_700000_0) % (2 : ℤ)) * (4 : ℤ))) % (4294967296 : ℤ));
    let _s34 : ℤ := ((_s33 + (99 : ℤ)) % (4294967296 : ℤ));
    let _s35 : ℤ := ((_s4 * (32 : ℤ)) % (4294967296 : ℤ));
    let _p36 : Prop := ((_p25 ∧ ((_p28 ∧ (((((_s30 + (24 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)) ∨ ((¬ _p28) ∧ ((_p31 ∧ (((((_s30 + (56 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)) ∨ ((¬ _p31) ∧ ((_p32 ∧ (((((_s30 + (88 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)) ∨ ((¬ _p32) ∧ (((((_s30 + (120 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)))))))) ∨ ((_s23 = (0 : ℤ)) ∧ ((((((_s29 + ((((((((((_s34 - (((iter_0) % (2 : ℤ)) * (64 : ℤ))) - _s35) - (_s23 * (4 : ℤ))) - (_s22 * (2 : ℤ))) - (((iter_0 + iter_1)) % (2 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ))) + (224 : ℤ)) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - (_s22 * (64 : ℤ))) % (4294967296 : ℤ)) < tmapDim_320_0)));
    let _s37 : ℤ := ((toSigned .w32 ((_s9) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    let _s38 : ℤ := ((_s37 * (256 : ℤ)) % (18446744073709551616 : ℤ));
    let _s39 : ℤ := (if _p36 then ((e_input_sfa [(0 : ℤ), (_s38 + _s24), j_0]) % (4294967296 : ℤ)) else (0 : ℤ));
    let _s40 : ℤ := (_s37 * (256 : ℤ));
    (((e_input_codes_problem_b [(max ((0 : ℤ)) ((e_input_codes_problem_grouped_layout [_s3]))), (((_s1 / _s2) * (128 : ℤ)) + (((((((BitVec.ofNat 32 ((((((((((_s7) % (128 : ℤ)) * (128 : ℤ)) + ((((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16384 : ℤ))) + ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) * (32768 : ℤ))) + ((j_1) % (128 : ℤ))) + (139264 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((((_s7) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (8192 : ℤ)) % (16384 : ℤ)) / (128 : ℤ))), ((j_1 + (j_0 * (512 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp ((((((toSigned .w32 (((if ((((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s19) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s19) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((_s19) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p13 then ((((e_input_sfb [_s14, (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then ((_s15 + _s17) + _s18) else ((_s16 + _s17) + _s18)), j_0]) % (4294967296 : ℤ))) % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ) * (Real.log (((((2 : ℤ)) : ℤ) : ℝ))))))) * ((e_input_codes_problem_a [(_s3 + _s24), ((j_1 + (j_0 * (512 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp ((((((toSigned .w32 (((if ((((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s39) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s39) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((_s39) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p36 then ((((e_input_sfa [(0 : ℤ), (if _p25 then (if _p28 then (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s38 + (((_s20 + (24 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s38 + (((_s20 + (8 : ℤ)) - _s21) % (18446744073709551616 : ℤ)))) else (if _p31 then (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s38 + (((_s20 + (56 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s38 + (((_s20 + (40 : ℤ)) - _s21) % (18446744073709551616 : ℤ)))) else (if _p32 then (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s38 + (((_s20 + (88 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s38 + (((_s20 + (72 : ℤ)) - _s21) % (18446744073709551616 : ℤ)))) else (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s38 + (((_s20 + (120 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s38 + (((_s20 + (104 : ℤ)) - _s21) % (18446744073709551616 : ℤ))))))) else (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then ((_s40 + ((toSigned .w32 (((((((_s34 - ((iter_1) % (8 : ℤ))) - _s35) % (4294967296 : ℤ))) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) + (((224 : ℤ) - (((iter_1) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) else ((_s40 + ((toSigned .w32 ((((((((((_s33 + ((iter_1) % (8 : ℤ))) + (28 : ℤ)) - _s35) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) + (((((iter_1) % (4 : ℤ)) * (32 : ℤ)) + (128 : ℤ)) % (18446744073709551616 : ℤ))))), j_0]) % (4294967296 : ℤ))) % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ) * (Real.log (((((2 : ℤ)) : ℤ) : ℝ))))))))))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((8 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((512 : ℤ)), ((((0 : ℤ)) : ℤ) : ℝ)))) =
    (if (((0 : ℤ) ≤ (((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((248 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ))))) ∧ ((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((248 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ)))) < e_sz_M)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := (_s0 * (2048 : ℤ));
    let _s2 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ));
    let _s3 : ℤ := (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s4 : ℤ := ((_s2 % _s3) * (256 : ℤ));
    let _s5 : ℤ := ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ));
    let _s6 : ℤ := (((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _p7 : Prop := (_s6 = (1 : ℤ));
    let _p8 : Prop := ((((iter_0 + iter_1)) % (2 : ℤ)) = (1 : ℤ));
    let _s9 : ℤ := (((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _p10 : Prop := (_s9 = (1 : ℤ));
    let _p11 : Prop := (_p8 ∧ _p10);
    let _s12 : ℤ := (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)));
    let _s13 : ℤ := (cut_136 (_s12) ((iter_0 * (18446744073709551616 : ℤ))));
    let _s14 : ℤ := (_s13 * (256 : ℤ));
    let _s15 : ℤ := ((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ));
    let _s16 : ℤ := (_s15 * (8 : ℤ));
    let _p17 : Prop := ((((iter_0 + iter_1)) % (2 : ℤ)) = (0 : ℤ));
    let _p18 : Prop := (_p17 ∧ _p10);
    let _s19 : ℤ := ((((((120 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s16);
    let _s20 : ℤ := ((((99 : ℤ) + (((tid) % (4 : ℤ)) * (8 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (4 : ℤ))) % (18446744073709551616 : ℤ));
    let _s21 : ℤ := (_s15 * (32 : ℤ));
    let _s22 : ℤ := ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ));
    let _s23 : ℤ := (_s9 * (64 : ℤ));
    let _p24 : Prop := ((_p7 ∧ ((_p11 ∧ ((_s14 + ((((((24 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s16)) < tmapDim_320_0)) ∨ ((¬ _p11) ∧ ((_p18 ∧ ((_s14 + ((((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s16)) < tmapDim_320_0)) ∨ ((¬ _p18) ∧ ((_p8 ∧ ((_s14 + ((((((88 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s16)) < tmapDim_320_0)) ∨ (_p17 ∧ ((_s14 + _s19) < tmapDim_320_0)))))))) ∨ ((_s6 = (0 : ℤ)) ∧ (((_s14 + ((((((((((_s20 - (((iter_0) % (2 : ℤ)) * (64 : ℤ))) - _s21) - (_s6 * (4 : ℤ))) - (_s9 * (2 : ℤ))) - (((iter_0 + iter_1)) % (2 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ))) + (((224 : ℤ) - _s22) - _s23)) < tmapDim_320_0)));
    let _s25 : ℤ := (((((((BitVec.ofNat 64 (((((iter_0 + iter_1)) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (32 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ))) + (((((BitVec.ofNat 64 ((_s6) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (128 : ℤ)));
    let _s26 : ℤ := (((((BitVec.ofNat 64 ((((iter_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (16 : ℤ));
    let _s27 : ℤ := (((((BitVec.ofNat 64 ((_s9) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (64 : ℤ));
    let _s28 : ℤ := (if _p24 then ((e_input_sfa [(0 : ℤ), (((((_s25 + _s26) + _s14) + _s27) + (8 : ℤ)) - _s16), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) % (4294967296 : ℤ)) else (0 : ℤ));
    let _s29 : ℤ := (mem_32 (((p_0 + (_s13 * (1024 : ℤ))) % (18446744073709551616 : ℤ))));
    let _p30 : Prop := ((toSigned .w32 (_s29)) > (0 : ℤ));
    let _s31 : ℤ := (((if _p30 then (_s29 * (8 : ℤ)) else (0 : ℤ)) + (((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ));
    let _p32 : Prop := (((((_s31) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s31 < tmapDim_448_1));
    let _s33 : ℤ := (e_input_sfb [(if _p30 then _s29 else (0 : ℤ)), (_s5 + ((cut_131 (_s12) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]);
    let _s34 : ℤ := (if _p32 then (_s33 % (4294967296 : ℤ)) else (0 : ℤ));
    ((((e_input_codes_problem_b [(max ((0 : ℤ)) ((e_input_codes_problem_grouped_layout [(_s1 + _s4)]))), (((_s2 / _s3) * (128 : ℤ)) + _s5), j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * ((((toSigned .w32 (((if ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s28) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s28) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((((_s28) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p24 then ((e_input_sfa [(0 : ℤ), ((if _p7 then ((_s19 - _s22) - _s23) else (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then ((((((_s20 - _s21) - iter_1)) / (4 : ℤ)) % (18446744073709551616 : ℤ)) + ((224 : ℤ) - (((iter_1) % (4 : ℤ)) * (32 : ℤ)))) else (((((((iter_1 + ((((((tid) % (4 : ℤ)) * (8 : ℤ)) + (((copy_700000_0) % (2 : ℤ)) * (4 : ℤ))) + (28 : ℤ)) - _s21)) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ)) + ((((iter_1) % (4 : ℤ)) * (32 : ℤ)) + (128 : ℤ))))) + _s14), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ))))) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * ((((toSigned .w32 (((if ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s34) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s34) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((((_s34) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p32 then (_s33 % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ))))) * (e_input_codes_problem_a [((((((_s25 + _s1) + _s4) + _s26) + _s27) + (8 : ℤ)) - _s16), j_0])))) else ((((0 : ℤ)) : ℤ) : ℝ)) :=
  (h_kl_eq_canon H).trans (h_normK_eq_canon H).symm

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if (((0 : ℤ) ≤ (((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((248 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ))))) ∧ ((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((248 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ)))) < e_sz_M)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := (_s0 * (2048 : ℤ));
    let _s2 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ));
    let _s3 : ℤ := (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s4 : ℤ := ((_s2 % _s3) * (256 : ℤ));
    let _s5 : ℤ := ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ));
    let _s6 : ℤ := (((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _p7 : Prop := (_s6 = (1 : ℤ));
    let _p8 : Prop := ((((iter_0 + iter_1)) % (2 : ℤ)) = (1 : ℤ));
    let _s9 : ℤ := (((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _p10 : Prop := (_s9 = (1 : ℤ));
    let _p11 : Prop := (_p8 ∧ _p10);
    let _s12 : ℤ := (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)));
    let _s13 : ℤ := (cut_136 (_s12) ((iter_0 * (18446744073709551616 : ℤ))));
    let _s14 : ℤ := (_s13 * (256 : ℤ));
    let _s15 : ℤ := ((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ));
    let _s16 : ℤ := (_s15 * (8 : ℤ));
    let _p17 : Prop := ((((iter_0 + iter_1)) % (2 : ℤ)) = (0 : ℤ));
    let _p18 : Prop := (_p17 ∧ _p10);
    let _s19 : ℤ := ((((((120 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s16);
    let _s20 : ℤ := ((((99 : ℤ) + (((tid) % (4 : ℤ)) * (8 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (4 : ℤ))) % (18446744073709551616 : ℤ));
    let _s21 : ℤ := (_s15 * (32 : ℤ));
    let _s22 : ℤ := ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ));
    let _s23 : ℤ := (_s9 * (64 : ℤ));
    let _p24 : Prop := ((_p7 ∧ ((_p11 ∧ ((_s14 + ((((((24 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s16)) < tmapDim_320_0)) ∨ ((¬ _p11) ∧ ((_p18 ∧ ((_s14 + ((((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s16)) < tmapDim_320_0)) ∨ ((¬ _p18) ∧ ((_p8 ∧ ((_s14 + ((((((88 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s16)) < tmapDim_320_0)) ∨ (_p17 ∧ ((_s14 + _s19) < tmapDim_320_0)))))))) ∨ ((_s6 = (0 : ℤ)) ∧ (((_s14 + ((((((((((_s20 - (((iter_0) % (2 : ℤ)) * (64 : ℤ))) - _s21) - (_s6 * (4 : ℤ))) - (_s9 * (2 : ℤ))) - (((iter_0 + iter_1)) % (2 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ))) + (((224 : ℤ) - _s22) - _s23)) < tmapDim_320_0)));
    let _s25 : ℤ := (((((((BitVec.ofNat 64 (((((iter_0 + iter_1)) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (32 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ))) + (((((BitVec.ofNat 64 ((_s6) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (128 : ℤ)));
    let _s26 : ℤ := (((((BitVec.ofNat 64 ((((iter_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (16 : ℤ));
    let _s27 : ℤ := (((((BitVec.ofNat 64 ((_s9) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * (64 : ℤ));
    let _s28 : ℤ := (if _p24 then ((e_input_sfa [(0 : ℤ), (((((_s25 + _s26) + _s14) + _s27) + (8 : ℤ)) - _s16), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) % (4294967296 : ℤ)) else (0 : ℤ));
    let _s29 : ℤ := (mem_32 (((p_0 + (_s13 * (1024 : ℤ))) % (18446744073709551616 : ℤ))));
    let _p30 : Prop := ((toSigned .w32 (_s29)) > (0 : ℤ));
    let _s31 : ℤ := (((if _p30 then (_s29 * (8 : ℤ)) else (0 : ℤ)) + (((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ));
    let _p32 : Prop := (((((_s31) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s31 < tmapDim_448_1));
    let _s33 : ℤ := (e_input_sfb [(if _p30 then _s29 else (0 : ℤ)), (_s5 + ((cut_131 (_s12) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]);
    let _s34 : ℤ := (if _p32 then (_s33 % (4294967296 : ℤ)) else (0 : ℤ));
    ((((e_input_codes_problem_b [(max ((0 : ℤ)) ((e_input_codes_problem_grouped_layout [(_s1 + _s4)]))), (((_s2 / _s3) * (128 : ℤ)) + _s5), j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * ((((toSigned .w32 (((if ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s28) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s28) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((((_s28) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p24 then ((e_input_sfa [(0 : ℤ), ((if _p7 then ((_s19 - _s22) - _s23) else (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then ((((((_s20 - _s21) - iter_1)) / (4 : ℤ)) % (18446744073709551616 : ℤ)) + ((224 : ℤ) - (((iter_1) % (4 : ℤ)) * (32 : ℤ)))) else (((((((iter_1 + ((((((tid) % (4 : ℤ)) * (8 : ℤ)) + (((copy_700000_0) % (2 : ℤ)) * (4 : ℤ))) + (28 : ℤ)) - _s21)) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ)) + ((((iter_1) % (4 : ℤ)) * (32 : ℤ)) + (128 : ℤ))))) + _s14), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ))))) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * ((((toSigned .w32 (((if ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s34) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s34) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((((_s34) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p32 then (_s33 % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ))))) * (e_input_codes_problem_a [((((((_s25 + _s1) + _s4) + _s26) + _s27) + (8 : ℤ)) - _s16), j_0])))) else ((((0 : ℤ)) : ℤ) : ℝ)) =
    (if ((max ((if ((toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))) < (0 : ℤ)) then (0 : ℤ) else (toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))))) ((0 : ℤ))) < (4 : ℤ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((((e_input_codes_problem_b [(max ((if ((toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))) < (0 : ℤ)) then (0 : ℤ) else (toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))))) ((0 : ℤ))), ((toSigned .w32 ((((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + ((((64 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((if (((toSigned .w32 ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) + ((((8 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < (((e_sz_M + (3 : ℤ)) / (4 : ℤ)) * (4 : ℤ))) then (e_input_sfa [(0 : ℤ), ((toSigned .w32 ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) + ((((8 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) else (0 : ℤ)) / (((256 : ℤ)) ^ ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ))))) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((e_input_sfb [(max ((if ((toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))) < (0 : ℤ)) then (0 : ℤ) else (toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))))) ((0 : ℤ))), ((toSigned .w32 ((((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + ((((64 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) / (((256 : ℤ)) ^ ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ))))) * (e_input_codes_problem_a [((toSigned .w32 ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) + ((((8 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) else ((((0 : ℤ)) : ℤ) : ℝ)) :=
  (h_normK_eq_canon H).trans (h_normS_eq_canon H).symm

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    (if ((max ((if ((toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))) < (0 : ℤ)) then (0 : ℤ) else (toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))))) ((0 : ℤ))) < (4 : ℤ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((((e_input_codes_problem_b [(max ((if ((toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))) < (0 : ℤ)) then (0 : ℤ) else (toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))))) ((0 : ℤ))), ((toSigned .w32 ((((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + ((((64 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((if (((toSigned .w32 ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) + ((((8 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < (((e_sz_M + (3 : ℤ)) / (4 : ℤ)) * (4 : ℤ))) then (e_input_sfa [(0 : ℤ), ((toSigned .w32 ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) + ((((8 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) else (0 : ℤ)) / (((256 : ℤ)) ^ ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ))))) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((e_input_sfb [(max ((if ((toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))) < (0 : ℤ)) then (0 : ℤ) else (toSigned .w32 (mem_32 (((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + p_0)))))) ((0 : ℤ))), ((toSigned .w32 ((((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + ((((64 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), (((((((j_0) / (512 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + ((((((j_0) / (2048 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ)))]) / (((256 : ℤ)) ^ ((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ))))) * (e_input_codes_problem_a [((toSigned .w32 ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) + ((((8 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) - (((((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) else ((((0 : ℤ)) : ℤ) : ℝ)) =
    (if (((0 : ℤ) ≤ (if ((if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment) < e_sz_M) then (e_input_codes_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment)]) else (-1 : ℤ)) < (0 : ℤ)) then (0 : ℤ) else (if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment) < e_sz_M) then (e_input_codes_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment)]) else (-1 : ℤ)))) ∧ ((max ((if ((if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment) < e_sz_M) then (e_input_codes_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment)]) else (-1 : ℤ)) < (0 : ℤ)) then (0 : ℤ) else (if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment) < e_sz_M) then (e_input_codes_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment)]) else (-1 : ℤ)))) ((0 : ℤ))) < e_sz_G)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_K), (let _s0 : ℤ := ((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    let _s1 : ℤ := ((_s0 / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment);
    let _s2 : ℤ := (max ((if ((if (_s1 < e_sz_M) then (e_input_codes_problem_grouped_layout [_s1]) else (-1 : ℤ)) < (0 : ℤ)) then (0 : ℤ) else (if (_s1 < e_sz_M) then (e_input_codes_problem_grouped_layout [((_s0 / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment)]) else (-1 : ℤ)))) ((0 : ℤ)));
    let _s3 : ℤ := ((toSigned .w32 ((((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + ((((64 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    (((e_input_codes_problem_a [_s0, j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((if (_s0 < (((e_sz_M + (3 : ℤ)) / (4 : ℤ)) * (4 : ℤ))) then (if (((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GA))) < ((max (0 : ℤ) ((e_sz_K + ((4 : ℤ) * e_sz_GA)) - (1 : ℤ))) / ((4 : ℤ) * e_sz_GA))) then (e_input_sfa [(0 : ℤ), _s0, ((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GA)))]) else (0 : ℤ)) else (0 : ℤ)) / (((256 : ℤ)) ^ (((j_0 / e_sz_GA) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ))))) * ((e_input_codes_problem_b [_s2, _s3, j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((if (_s3 < (((e_sz_N + (3 : ℤ)) / (4 : ℤ)) * (4 : ℤ))) then (if (((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GB))) < ((max (0 : ℤ) ((e_sz_K + ((4 : ℤ) * e_sz_GB)) - (1 : ℤ))) / ((4 : ℤ) * e_sz_GB))) then (e_input_sfb [_s2, _s3, ((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GB)))]) else (0 : ℤ)) else (0 : ℤ)) / (((256 : ℤ)) ^ (((j_0 / e_sz_GB) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ)))))))) else ((((0 : ℤ)) : ℤ) : ℝ)) :=
  (h_normS_eq_canon H).trans (h_rawS_eq_canon H).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if (((0 : ℤ) ≤ (((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (248 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ)))) ∧ ((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (248 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (8 : ℤ))) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - ((((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) - ((((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((8 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((512 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ));
    let _s2 : ℤ := (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s3 : ℤ := ((_s0 * (2048 : ℤ)) + ((_s1 % _s2) * (256 : ℤ)));
    let _s4 : ℤ := ((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ));
    let _s5 : ℤ := ((_s4 * (8 : ℤ)) % (4294967296 : ℤ));
    let _s6 : ℤ := (((((((copy_700000_0) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1048576 : ℤ)) % (18446744073709551616 : ℤ));
    let _s7 : ℤ := (((((((((((((((((BitVec.ofNat 32 ((((((((((iter_0) % (2 : ℤ)) * (244 : ℤ)) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + (8 : ℤ)) - _s5) - (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((_s6) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) / (65536 : ℤ))) % (32 : ℤ)) * (32 : ℤ)) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (32 : ℤ))) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (1024 : ℤ))) + ((j_1) % (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (256 : ℤ))) - (4096 : ℤ)) % (4294967296 : ℤ))) / (32 : ℤ));
    let _s8 : ℤ := ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ));
    let _s9 : ℤ := (cut_136 (_s8) ((iter_0 * (18446744073709551616 : ℤ))));
    let _s10 : ℤ := (mem_32 ((((((_s9 * (256 : ℤ)) % (4294967296 : ℤ)) * (4 : ℤ)) + p_0) % (18446744073709551616 : ℤ))));
    let _p11 : Prop := ((toSigned .w32 (_s10)) > (0 : ℤ));
    let _s12 : ℤ := ((j_0 + (if _p11 then (_s10 * (8 : ℤ)) else (0 : ℤ))) % (4294967296 : ℤ));
    let _p13 : Prop := (((((_s12) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s12 < tmapDim_448_1));
    let _s14 : ℤ := (if _p11 then ((toSigned .w32 _s10) % (18446744073709551616 : ℤ)) else (0 : ℤ));
    let _s15 : ℤ := ((toSigned .w32 ((((((((BitVec.ofNat 32 (((((((((iter_0) % (2 : ℤ)) * (244 : ℤ)) + (248 : ℤ)) - (iter_1 * (32 : ℤ))) - _s5) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((_s6) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) / (65536 : ℤ))) % (32 : ℤ))) % (18446744073709551616 : ℤ));
    let _s16 : ℤ := ((toSigned .w32 ((((((((BitVec.ofNat 32 (((((((iter_1 * (32 : ℤ)) + (((iter_0) % (2 : ℤ)) * (244 : ℤ))) + (8 : ℤ)) - _s5) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ||| (BitVec.ofNat 32 ((_s6) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) / (65536 : ℤ))) % (32 : ℤ))) % (18446744073709551616 : ℤ));
    let _s17 : ℤ := (((toSigned .w32 (((cut_131 (_s8) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) * (128 : ℤ)) % (18446744073709551616 : ℤ));
    let _s18 : ℤ := (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) - (128 : ℤ)) % (18446744073709551616 : ℤ));
    let _s19 : ℤ := (if _p13 then ((e_input_sfb [_s14, (((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then _s15 else _s16) + _s17) + _s18), j_0]) % (4294967296 : ℤ)) else (0 : ℤ));
    let _s20 : ℤ := (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ));
    let _s21 : ℤ := ((_s4 * (8 : ℤ)) % (18446744073709551616 : ℤ));
    let _s22 : ℤ := (((iter_0 + (((iter_1) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _s23 : ℤ := (((iter_0 + (((iter_1) / (4 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _s24 : ℤ := (((((((_s20 + (248 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s21) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - (_s22 * (64 : ℤ))) - (_s23 * (128 : ℤ))) % (18446744073709551616 : ℤ));
    let _p25 : Prop := (_s23 = (1 : ℤ));
    let _p26 : Prop := ((((iter_0 + iter_1)) % (2 : ℤ)) = (1 : ℤ));
    let _p27 : Prop := (_s22 = (1 : ℤ));
    let _p28 : Prop := (_p26 ∧ _p27);
    let _s29 : ℤ := ((_s9 * (256 : ℤ)) % (4294967296 : ℤ));
    let _s30 : ℤ := (((_s29 + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (4294967296 : ℤ));
    let _p31 : Prop := (((((iter_0 + iter_1)) % (2 : ℤ)) = (0 : ℤ)) ∧ _p27);
    let _p32 : Prop := (_p26 ∧ (_s22 = (0 : ℤ)));
    let _s33 : ℤ := (((((tid) % (4 : ℤ)) * (8 : ℤ)) + (((copy_700000_0) % (2 : ℤ)) * (4 : ℤ))) % (4294967296 : ℤ));
    let _s34 : ℤ := ((_s33 + (99 : ℤ)) % (4294967296 : ℤ));
    let _s35 : ℤ := ((_s4 * (32 : ℤ)) % (4294967296 : ℤ));
    let _p36 : Prop := ((_p25 ∧ ((_p28 ∧ (((((_s30 + (24 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)) ∨ ((¬ _p28) ∧ ((_p31 ∧ (((((_s30 + (56 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)) ∨ ((¬ _p31) ∧ ((_p32 ∧ (((((_s30 + (88 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)) ∨ ((¬ _p32) ∧ (((((_s30 + (120 : ℤ)) - (((iter_0) % (2 : ℤ)) * (16 : ℤ))) - _s5) % (4294967296 : ℤ)) < tmapDim_320_0)))))))) ∨ ((_s23 = (0 : ℤ)) ∧ ((((((_s29 + ((((((((((_s34 - (((iter_0) % (2 : ℤ)) * (64 : ℤ))) - _s35) - (_s23 * (4 : ℤ))) - (_s22 * (2 : ℤ))) - (((iter_0 + iter_1)) % (2 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ))) + (224 : ℤ)) - ((((iter_0 + iter_1)) % (2 : ℤ)) * (32 : ℤ))) - (_s22 * (64 : ℤ))) % (4294967296 : ℤ)) < tmapDim_320_0)));
    let _s37 : ℤ := ((toSigned .w32 ((_s9) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    let _s38 : ℤ := ((_s37 * (256 : ℤ)) % (18446744073709551616 : ℤ));
    let _s39 : ℤ := (if _p36 then ((e_input_sfa [(0 : ℤ), (_s38 + _s24), j_0]) % (4294967296 : ℤ)) else (0 : ℤ));
    let _s40 : ℤ := (_s37 * (256 : ℤ));
    (((e_input_codes_problem_b [(max ((0 : ℤ)) ((e_input_codes_problem_grouped_layout [_s3]))), (((_s1 / _s2) * (128 : ℤ)) + (((((((BitVec.ofNat 32 ((((((((((_s7) % (128 : ℤ)) * (128 : ℤ)) + ((((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16384 : ℤ))) + ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) * (32768 : ℤ))) + ((j_1) % (128 : ℤ))) + (139264 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((((_s7) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (8192 : ℤ)) % (16384 : ℤ)) / (128 : ℤ))), ((j_1 + (j_0 * (512 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp ((((((toSigned .w32 (((if ((((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s19) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s19) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((_s19) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p13 then ((((e_input_sfb [_s14, (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then ((_s15 + _s17) + _s18) else ((_s16 + _s17) + _s18)), j_0]) % (4294967296 : ℤ))) % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ) * (Real.log (((((2 : ℤ)) : ℤ) : ℝ))))))) * ((e_input_codes_problem_a [(_s3 + _s24), ((j_1 + (j_0 * (512 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp ((((((toSigned .w32 (((if ((((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s39) / (16777216 : ℤ)) % (4294967296 : ℤ)) else (((((_s39) / (256 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ))) else (if ((((j_1) / (256 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((_s39) / (65536 : ℤ)) % (4294967296 : ℤ))) % (256 : ℤ)) else (if _p36 then ((((e_input_sfa [(0 : ℤ), (if _p25 then (if _p28 then (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s38 + (((_s20 + (24 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s38 + (((_s20 + (8 : ℤ)) - _s21) % (18446744073709551616 : ℤ)))) else (if _p31 then (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s38 + (((_s20 + (56 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s38 + (((_s20 + (40 : ℤ)) - _s21) % (18446744073709551616 : ℤ)))) else (if _p32 then (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s38 + (((_s20 + (88 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s38 + (((_s20 + (72 : ℤ)) - _s21) % (18446744073709551616 : ℤ)))) else (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (_s38 + (((_s20 + (120 : ℤ)) - _s21) % (18446744073709551616 : ℤ))) else (_s38 + (((_s20 + (104 : ℤ)) - _s21) % (18446744073709551616 : ℤ))))))) else (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then ((_s40 + ((toSigned .w32 (((((((_s34 - ((iter_1) % (8 : ℤ))) - _s35) % (4294967296 : ℤ))) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) + (((224 : ℤ) - (((iter_1) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) else ((_s40 + ((toSigned .w32 ((((((((((_s33 + ((iter_1) % (8 : ℤ))) + (28 : ℤ)) - _s35) % (4294967296 : ℤ))) / (4 : ℤ))) % (32 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) + (((((iter_1) % (4 : ℤ)) * (32 : ℤ)) + (128 : ℤ)) % (18446744073709551616 : ℤ))))), j_0]) % (4294967296 : ℤ))) % (256 : ℤ)) else (0 : ℤ)))) - (127 : ℤ)) % (4294967296 : ℤ)))) : ℤ) : ℝ) * (Real.log (((((2 : ℤ)) : ℤ) : ℝ))))))))))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((8 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((512 : ℤ)), ((((0 : ℤ)) : ℤ) : ℝ)))) =
    (if (((0 : ℤ) ≤ (if ((if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment) < e_sz_M) then (e_input_codes_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment)]) else (-1 : ℤ)) < (0 : ℤ)) then (0 : ℤ) else (if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment) < e_sz_M) then (e_input_codes_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment)]) else (-1 : ℤ)))) ∧ ((max ((if ((if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment) < e_sz_M) then (e_input_codes_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment)]) else (-1 : ℤ)) < (0 : ℤ)) then (0 : ℤ) else (if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment) < e_sz_M) then (e_input_codes_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment)]) else (-1 : ℤ)))) ((0 : ℤ))) < e_sz_G)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_K), (let _s0 : ℤ := ((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((((copy_700000_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + iter_0)) % (2 : ℤ)) * (-8 : ℤ))) + (if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (240 : ℤ) else (iter_1 * (32 : ℤ)))) + ((if (((iter_0) % (2 : ℤ)) = (0 : ℤ)) then (iter_1 * (32 : ℤ)) else (0 : ℤ)) * (-1 : ℤ))) + (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    let _s1 : ℤ := ((_s0 / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment);
    let _s2 : ℤ := (max ((if ((if (_s1 < e_sz_M) then (e_input_codes_problem_grouped_layout [_s1]) else (-1 : ℤ)) < (0 : ℤ)) then (0 : ℤ) else (if (_s1 < e_sz_M) then (e_input_codes_problem_grouped_layout [((_s0 / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment)]) else (-1 : ℤ)))) ((0 : ℤ)));
    let _s3 : ℤ := ((toSigned .w32 ((((cut_131 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + ((((64 : ℤ) + (((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    (((e_input_codes_problem_a [_s0, j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((if (_s0 < (((e_sz_M + (3 : ℤ)) / (4 : ℤ)) * (4 : ℤ))) then (if (((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GA))) < ((max (0 : ℤ) ((e_sz_K + ((4 : ℤ) * e_sz_GA)) - (1 : ℤ))) / ((4 : ℤ) * e_sz_GA))) then (e_input_sfa [(0 : ℤ), _s0, ((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GA)))]) else (0 : ℤ)) else (0 : ℤ)) / (((256 : ℤ)) ^ (((j_0 / e_sz_GA) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ))))) * ((e_input_codes_problem_b [_s2, _s3, j_0]) * (Real.exp (((Real.log (((((2 : ℤ)) : ℤ) : ℝ))) * (((((((if (_s3 < (((e_sz_N + (3 : ℤ)) / (4 : ℤ)) * (4 : ℤ))) then (if (((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GB))) < ((max (0 : ℤ) ((e_sz_K + ((4 : ℤ) * e_sz_GB)) - (1 : ℤ))) / ((4 : ℤ) * e_sz_GB))) then (e_input_sfb [_s2, _s3, ((0 : ℤ) + (j_0 / ((4 : ℤ) * e_sz_GB)))]) else (0 : ℤ)) else (0 : ℤ)) / (((256 : ℤ)) ^ (((j_0 / e_sz_GB) % (4 : ℤ))).toNat)) % (256 : ℤ)) - (127 : ℤ))) : ℤ) : ℝ)))))))) else ((((0 : ℤ)) : ℤ) : ℝ)) :=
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
  let n22 : SymTerm := SymTerm.const (248)
  let n23 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n24 : SymTerm := SymTerm.const (3)
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n23 n24
  let n26 : SymTerm := SymTerm.const (2)
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n25 n26
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n22 n27
  let n29 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.copyIndex 700000 0)
  let n30 : SymTerm := SymTerm.const (1)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n29 n30
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n28 n31
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n2 n30
  let n34 : SymTerm := SymTerm.const (16)
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n33 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n32 n35
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n29 n24
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n37 n30
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n38 n2
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n39 n30
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n40 n11
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n36 n41
  let n43 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 1)
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n2 n43
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n44 n30
  let n46 : SymTerm := SymTerm.const (32)
  let n47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n45 n46
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n42 n47
  let n49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n43 n30
  let n50 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n2 n49
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n50 n30
  let n52 : SymTerm := SymTerm.const (64)
  let n53 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n51 n52
  let n54 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n48 n53
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n43 n26
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n2 n55
  let n57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n56 n30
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
  let n71 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n23 n26
  let n72 : SymTerm := SymTerm.const (7)
  let n73 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n71 n72
  let n74 : SymTerm := SymTerm.const (5)
  let n75 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n23 n74
  let n76 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n75 n24
  let n77 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n76 n46
  let n78 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n73 n77
  let n79 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n29 n30
  let n80 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n79 n24
  let n81 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n80 n11
  let n82 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n78 n81
  let n83 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n70 n82
  let n84 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n85 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n84 n0
  let n86 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n83 n85
  let n87 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n68 n86
  let n88 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.codes.problem.b" (PtxSem.Symbolic.SpecElemTy.real)) n87
  let n89 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n26
  let n90 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.log)) n89
  let n91 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n84 n72
  let n92 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n91 n30
  let n93 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n84 n11
  let n94 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n93 n30
  let n95 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n57 n30
  let n96 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n45 n30
  let n97 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n51 n30
  let n98 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n96 n97
  let n99 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n100 : SymTerm := SymTerm.const (140737488355328)
  let n101 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n99 n100
  let n102 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n101 n1
  let n103 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n104 : SymTerm := SymTerm.const (2147483648)
  let n105 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n103 n104
  let n106 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n102 n105
  let n107 : SymTerm := SymTerm.const (18446744073709551616)
  let n108 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n107
  let n109 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 136 (PtxSem.Semantics.Width.w32)) n106 n108
  let n110 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n109 n6
  let n111 : SymTerm := SymTerm.const (24)
  let n112 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n111 n27
  let n113 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n112 n31
  let n114 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n113 n35
  let n115 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n114 n41
  let n116 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n110 n115
  let n117 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tmapDim 320 0)
  let n118 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n116 n117
  let n119 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n98 n118
  let n120 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n98
  let n121 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n45 n0
  let n122 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n121 n97
  let n123 : SymTerm := SymTerm.const (56)
  let n124 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n123 n27
  let n125 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n124 n31
  let n126 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n125 n35
  let n127 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n126 n41
  let n128 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n110 n127
  let n129 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n128 n117
  let n130 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n122 n129
  let n131 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n122
  let n132 : SymTerm := SymTerm.const (88)
  let n133 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n132 n27
  let n134 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n133 n31
  let n135 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n134 n35
  let n136 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n135 n41
  let n137 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n110 n136
  let n138 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n137 n117
  let n139 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n96 n138
  let n140 : SymTerm := SymTerm.const (120)
  let n141 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n140 n27
  let n142 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n141 n31
  let n143 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n142 n35
  let n144 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n143 n41
  let n145 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n110 n144
  let n146 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n145 n117
  let n147 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n121 n146
  let n148 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n139 n147
  let n149 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n131 n148
  let n150 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n130 n149
  let n151 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n120 n150
  let n152 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n119 n151
  let n153 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n95 n152
  let n154 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n57 n0
  let n155 : SymTerm := SymTerm.const (99)
  let n156 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n25 n11
  let n157 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n155 n156
  let n158 : SymTerm := SymTerm.const (4)
  let n159 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n31 n158
  let n160 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n157 n159
  let n161 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n33 n52
  let n162 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n160 n161
  let n163 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n40 n46
  let n164 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n162 n163
  let n165 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n57 n158
  let n166 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n164 n165
  let n167 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n51 n26
  let n168 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n166 n167
  let n169 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n168 n45
  let n170 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n169 n26
  let n171 : SymTerm := SymTerm.const (31)
  let n172 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n170 n171
  let n173 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n110 n172
  let n174 : SymTerm := SymTerm.const (224)
  let n175 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n174 n47
  let n176 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n175 n53
  let n177 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n173 n176
  let n178 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n177 n117
  let n179 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n154 n178
  let n180 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n153 n179
  let n181 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.xor)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n45 n30
  let n182 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n181 n46
  let n183 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n27 n31
  let n184 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n182 n183
  let n185 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.xor)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n57 n30
  let n186 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n185 n58
  let n187 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n184 n186
  let n188 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.xor)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n33 n30
  let n189 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n188 n34
  let n190 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n187 n189
  let n191 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n190 n110
  let n192 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.xor)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n51 n30
  let n193 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n192 n52
  let n194 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n191 n193
  let n195 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n194 n11
  let n196 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n195 n41
  let n197 : SymTerm := SymTerm.const (9)
  let n198 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n84 n197
  let n199 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n198 n30
  let n200 : SymTerm := SymTerm.const (11)
  let n201 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n84 n200
  let n202 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n201 n30
  let n203 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n202 n158
  let n204 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n199 n203
  let n205 : SymTerm := SymTerm.const (10)
  let n206 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n84 n205
  let n207 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n206 n30
  let n208 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n207 n26
  let n209 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n204 n208
  let n210 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n209 n0
  let n211 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n196 n210
  let n212 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n211
  let n213 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.sfa" (PtxSem.Symbolic.SpecElemTy.nat)) n212
  let n214 : SymTerm := SymTerm.const (4294967296)
  let n215 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n213 n214
  let n216 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n180 n215 n0
  let n217 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n216 n111
  let n218 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n216 n11
  let n219 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n218 n13
  let n220 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n94 n217 n219
  let n221 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n216 n34
  let n222 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n221 n13
  let n223 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n144 n47
  let n224 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n223 n53
  let n225 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n33 n0
  let n226 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n160 n163
  let n227 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n226 n43
  let n228 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n227 n26
  let n229 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n43 n24
  let n230 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n229 n46
  let n231 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n174 n230
  let n232 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n228 n231
  let n233 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n156 n159
  let n234 : SymTerm := SymTerm.const (28)
  let n235 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n233 n234
  let n236 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n235 n163
  let n237 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n43 n236
  let n238 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n237 n26
  let n239 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n238 n171
  let n240 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n230 n58
  let n241 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n239 n240
  let n242 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n225 n232 n241
  let n243 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n95 n224 n242
  let n244 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n243 n110
  let n245 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n244 n210
  let n246 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n245
  let n247 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.sfa" (PtxSem.Symbolic.SpecElemTy.nat)) n246
  let n248 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n247 n6
  let n249 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n180 n248 n0
  let n250 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n94 n222 n249
  let n251 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n92 n220 n250
  let n252 : SymTerm := SymTerm.const (127)
  let n253 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n251 n252
  let n254 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n253
  let n255 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n254
  let n256 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n90 n255
  let n257 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n256
  let n258 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n88 n257
  let n259 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 0 (PtxSem.Semantics.Width.w64))
  let n260 : SymTerm := SymTerm.const (1024)
  let n261 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n109 n260
  let n262 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n259 n261
  let n263 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n262
  let n264 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.gt)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n263 n0
  let n265 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n263 n24
  let n266 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n264 n265 n0
  let n267 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n266 n198
  let n268 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n267 n104
  let n269 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n268 n0
  let n270 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tmapDim 448 1)
  let n271 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n267 n270
  let n272 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n269 n271
  let n273 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n264 n263 n0
  let n274 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 131 (PtxSem.Semantics.Width.w16)) n106 n108
  let n275 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n274 n58
  let n276 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n82 n275
  let n277 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n276 n210
  let n278 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n273 n277
  let n279 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.sfb" (PtxSem.Symbolic.SpecElemTy.nat)) n278
  let n280 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n279 n214
  let n281 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n272 n280 n0
  let n282 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n281 n111
  let n283 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n281 n11
  let n284 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n283 n13
  let n285 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n94 n282 n284
  let n286 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n281 n34
  let n287 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n286 n13
  let n288 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n279 n6
  let n289 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n272 n288 n0
  let n290 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n94 n287 n289
  let n291 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n92 n285 n290
  let n292 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n291 n252
  let n293 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt true (PtxSem.Semantics.Width.w32) true (PtxSem.Semantics.Width.w64) (PtxSem.Semantics.Width.w64)) n292
  let n294 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n293
  let n295 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n90 n294
  let n296 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n295
  let n297 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n258 n296
  let n298 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n187 n9
  let n299 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n298 n20
  let n300 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n299 n189
  let n301 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n300 n193
  let n302 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n301 n11
  let n303 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n302 n41
  let n304 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n303 n85
  let n305 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.codes.problem.a" (PtxSem.Symbolic.SpecElemTy.real)) n304
  let n306 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n297 n305
  let n307 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n65 n306
  let n308 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n0
  let n309 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n64 n307 n308
  n309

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
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 131 (PtxSem.Semantics.Width.w16)) n8 n11
  let n28 : SymTerm := SymTerm.const (128)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.mulWide { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w16 }) n27 n28
  let n30 : SymTerm := SymTerm.const (64)
  let n31 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n32 : SymTerm := SymTerm.const (2)
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n31 n32
  let n34 : SymTerm := SymTerm.const (7)
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n33 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n30 n35
  let n37 : SymTerm := SymTerm.const (5)
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n31 n37
  let n39 : SymTerm := SymTerm.const (1)
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n38 n39
  let n41 : SymTerm := SymTerm.const (32)
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n40 n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n36 n42
  let n44 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.copyIndex 700000 0)
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n44 n39
  let n46 : SymTerm := SymTerm.const (3)
  let n47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n45 n46
  let n48 : SymTerm := SymTerm.const (8)
  let n49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n47 n48
  let n50 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n43 n49
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n29 n50
  let n52 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt
  true
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) n51
  let n53 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n54 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n53 n20
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n52 n54
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n23 n55
  let n57 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.codes.problem.b" (PtxSem.Symbolic.SpecElemTy.real)) n56
  let n58 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n32
  let n59 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.log)) n58
  let n60 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n12 n48
  let n61 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n9 n39
  let n62 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n61 n20
  let n63 : SymTerm := SymTerm.const (240)
  let n64 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 1)
  let n65 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n64 n37
  let n66 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n62 n63 n65
  let n67 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n60 n66
  let n68 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n62 n65 n20
  let n69 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n67 n68
  let n70 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n31 n46
  let n71 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n70 n32
  let n72 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n48 n71
  let n73 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n44 n39
  let n74 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n72 n73
  let n75 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n44 n46
  let n76 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n75 n39
  let n77 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n76 n9
  let n78 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n77 n39
  let n79 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n78 n48
  let n80 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n74 n79
  let n81 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n69 n80
  let n82 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt
  true
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) n81
  let n83 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.M" (PtxSem.Symbolic.SpecElemTy.nat)) n20
  let n84 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n83 n46
  let n85 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n84 n24
  let n86 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.nat)) n85 n24
  let n87 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n82 n86
  let n88 : SymTerm := SymTerm.const (0)
  let n89 : SymTerm := SymTerm.const (9)
  let n90 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n53 n89
  let n91 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n90 n39
  let n92 : SymTerm := SymTerm.const (11)
  let n93 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n53 n92
  let n94 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n93 n39
  let n95 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n94 n24
  let n96 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n91 n95
  let n97 : SymTerm := SymTerm.const (10)
  let n98 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n53 n97
  let n99 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n98 n39
  let n100 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n99 n32
  let n101 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n96 n100
  let n102 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n101 n20
  let n103 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n82 n102
  let n104 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n88 n103
  let n105 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.sfa" (PtxSem.Symbolic.SpecElemTy.nat)) n104
  let n106 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n87 n105 n20
  let n107 : SymTerm := SymTerm.const (256)
  let n108 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n53 n34
  let n109 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n108 n46
  let n110 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.pow) (PtxSem.Symbolic.ZTy.nat)) n107 n109
  let n111 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n106 n110
  let n112 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.nat)) n111 n107
  let n113 : SymTerm := SymTerm.const (127)
  let n114 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n112 n113
  let n115 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n114
  let n116 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n59 n115
  let n117 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n116
  let n118 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n57 n117
  let n119 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n52 n102
  let n120 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n23 n119
  let n121 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.sfb" (PtxSem.Symbolic.SpecElemTy.nat)) n120
  let n122 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n121 n110
  let n123 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.nat)) n122 n107
  let n124 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n123 n113
  let n125 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n124
  let n126 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n59 n125
  let n127 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n126
  let n128 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n118 n127
  let n129 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n82 n54
  let n130 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.codes.problem.a" (PtxSem.Symbolic.SpecElemTy.real)) n129
  let n131 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n128 n130
  let n132 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n20 n26 n131
  let n133 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n20
  let n134 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n25 n132 n133
  n134

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_acd59b00c3.Functional.Write1_Site851_E0
