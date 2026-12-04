import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 2 staging 8 writes of site 667 group 6 (site 667): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 158, Spec steps: 23, Join steps: 5
- Replay plan: 79 obligations, 100 condRules, 13 kernel stages, 10 spec stages -/

namespace DeepGEMM.sm100_bf16_gemm_impl.sm100_6ffe46a79e.Functional.Write2_Site667_E0
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidX iter_0 iter_1 tid copy_700000_0 ctaidZ ctaidY p_8 p_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_sz_M : ℤ)
    (e_input_problem_a : List ℤ → ℝ)
    (e_input_problem_b : List ℤ → ℝ)
    (e_input_problem_grouped_layout : List ℤ → ℤ)
    (e_input_problem_mk_alignment : ℤ)
    (e_sz_G : ℤ)
    (e_sz_K : ℤ)
    (e_sz_N : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (cut_112 : ℤ → ℤ → ℤ)
    (cut_107 : ℤ → ℤ → ℤ) : Prop where
  h_e_sz_M_nonneg : (0 : ℤ) ≤ e_sz_M
  h_e_input_problem_mk_alignment_nonneg : (0 : ℤ) ≤ e_input_problem_mk_alignment
  h_e_sz_G_nonneg : (0 : ℤ) ≤ e_sz_G
  h_e_sz_K_nonneg : (0 : ℤ) ≤ e_sz_K
  h_e_sz_N_nonneg : (0 : ℤ) ≤ e_sz_N
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  htid_guard : (tid / (32 : ℤ)) % (8 : ℤ) = (4 : ℤ)
  h_copy_700000_0_lo : (0 : ℤ) ≤ copy_700000_0
  h_copy_700000_0_hi : copy_700000_0 < 8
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
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_0_lo : (0 : ℤ) ≤ p_0
  h_p_0_hi : p_0 < (18446744073709551616 : ℤ)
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
  h_guard_0 : (¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ))))
  h_guard_1 : (¬ ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) = (2 : ℤ)))
  h_guard_2 : (¬ ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) = (1 : ℤ)))
  h_guard_3 : ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) ≠ (0 : ℤ))
  h_guard_4 : (¬ ((toSigned .w32 (((((((tid) / (32 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) * (4 : ℤ)))) ≠ (4 : ℤ)))
  h_guard_5 : (¬ ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) ≠ (4 : ℤ)))
  h_guard_6 : ((0 : ℤ) ≤ iter_1)
  h_guard_7 : (iter_1 < (8 : ℤ))
  h_guard_8 : ((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)))))
  h_guard_9 : ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))
  h_guard_10 : ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))
  h_guard_11 : ((0 : ℤ) ≤ iter_0)
  h_guard_12 : (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_M)
  h_inView_2 : ((0 : ℤ) ≤ ((toSigned .w32 ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) + ((cut_107 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((toSigned .w32 ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) + ((cut_107 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_N)
  h_assert_0 : ((0 : ℤ) ≤ (cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))))
  h_assert_1 : ((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) < (4294967296 : ℤ))
  h_assert_2 : ((if ((2147483648 : ℤ) ≤ (cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then ((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) - (4294967296 : ℤ)) else (cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_assert_3 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((0 : ℤ) ≤ (if ((2147483648 : ℤ) ≤ (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))))
  h_assert_4 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((if ((2147483648 : ℤ) ≤ (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) < ((p_8 + (255 : ℤ)) / (256 : ℤ))))
  h_assert_5 : ((0 : ℤ) ≤ (cut_107 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))))
  h_assert_6 : ((cut_107 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) < (65536 : ℤ))
  h_assert_7 : ((if ((32768 : ℤ) ≤ (cut_107 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then ((cut_107 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) - (65536 : ℤ)) else (cut_107 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) = (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))))
  h_assert_8 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((0 : ℤ) ≤ (if ((32768 : ℤ) ≤ (cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (65536 : ℤ)) else (cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))))
  h_assert_9 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((if ((32768 : ℤ) ≤ (cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (65536 : ℤ)) else (cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) < (32 : ℤ)))
  h_assert_10 : ((0 : ℤ) ≤ (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))
  h_assert_11 : ((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) < (4294967296 : ℤ))
  h_assert_12 : ((if ((2147483648 : ℤ) ≤ (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_assert_13 : ((0 : ℤ) ≤ (cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))
  h_assert_14 : ((cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) < (65536 : ℤ))
  h_assert_15 : ((if ((32768 : ℤ) ≤ (cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (65536 : ℤ)) else (cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) = (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))))
  h_pre_0 : ((0 : ℤ) < e_input_problem_mk_alignment)
  h_pre_1 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_M), ((((e_input_problem_grouped_layout [j_0]) = (-1 : ℤ)) ∨ (((0 : ℤ) ≤ (e_input_problem_grouped_layout [j_0])) ∧ ((e_input_problem_grouped_layout [j_0]) < e_sz_G))) ∧ ((¬ ((0 : ℤ) ≤ (e_input_problem_grouped_layout [j_0]))) ∨ ((if (((j_0 / e_input_problem_mk_alignment) * e_input_problem_mk_alignment) < e_sz_M) then (e_input_problem_grouped_layout [((j_0 / e_input_problem_mk_alignment) * e_input_problem_mk_alignment)]) else (-1 : ℤ)) = (e_input_problem_grouped_layout [j_0])))))
  h_pre_2 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_M), ((¬ ((p_0 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_0 + (j_0 * (4 : ℤ)))))) = (e_input_problem_grouped_layout [j_0]))))
  h_pre_3 : ((256 : ℤ) = e_input_problem_mk_alignment)
  h_pre_4 : (p_8 = e_sz_M)
  h_pre_5 : ((4096 : ℤ) = e_sz_N)
  h_pre_6 : ((4096 : ℤ) = e_sz_K)
  h_pre_7 : ((4 : ℤ) = e_sz_G)
  h_pre_8 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (148 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (1 : ℤ)))))
  h_pre_9 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_10 : ((0 : ℤ) < p_8)
  h_pre_11 : (p_8 < (2147483648 : ℤ))
  h_pre_12 : (ntidX = (256 : ℤ))
  h_pre_13 : (ntidY = (1 : ℤ))
  h_pre_14 : (ntidZ = (1 : ℤ))
  h_pre_15 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_M), (((0 : ℤ) ≤ (p_0 + (j_0 * (4 : ℤ)))) ∧ (((p_0 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))

private lemma h_6ffe_toSigned32_eq (x : ℤ) (hx0 : 0 ≤ x) (hx1 : x < 2147483648) :
    PtxSem.Semantics.toSigned .w32 (x % 4294967296) = x := by
  unfold PtxSem.Semantics.toSigned; simp only [PtxSem.Semantics.Width.bits]; omega

private lemma h_6ffe_toSigned64_eq (x : ℤ) (hx0 : 0 ≤ x) (hx1 : x < 9223372036854775808) :
    PtxSem.Semantics.toSigned .w64 x = x := by
  unfold PtxSem.Semantics.toSigned; simp only [PtxSem.Semantics.Width.bits]; omega

private lemma h_6ffe_bv_or_64 (n : ℤ) (hn0 : 0 ≤ n) (hn1 : n < 32) :
    ((BitVec.ofNat 32 (((n * (128 : ℤ)) % (4294967296 : ℤ)) % (4294967296 : ℤ)).toNat |||
      BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat).toNat : ℤ) = n * 128 + 64 := by
  interval_cases n <;> decide

private lemma h_6ffe_bv_div128 (A r B : Nat) (hA : A < 33554432) (hr : r < 128) (hB : B < 8) :
    ((BitVec.ofNat 32 (128 * A + r) ^^^ BitVec.ofNat 32 (16 * B)).toNat : ℤ) / 128 = (A : ℤ) := by
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  suffices h : ((128 * A + r) ^^^ (16 * B)) / 128 = A by exact_mod_cast h
  apply Nat.eq_of_testBit_eq; intro i
  rw [show (128 : Nat) = 2 ^ 7 by decide, Nat.testBit_div_two_pow, Nat.testBit_xor]
  have hB0 : (16 * B).testBit (i + 7) = false := Nat.testBit_lt_two_pow (by
    have : 2 ^ 7 ≤ 2 ^ (i + 7) := Nat.pow_le_pow_right (by decide) (by omega); omega)
  rw [hB0, Bool.xor_false, ← Nat.testBit_div_two_pow, show 2 ^ 7 = 128 by decide]
  have hdiv : (128 * A + r) / 128 = A := by omega
  rw [hdiv]

private lemma h_6ffe_col_div (x : ℤ) : ((x / 2 + 4096) % 8192) / 64 = (x / 128 + 64) % 128 := by
  omega

private lemma h_6ffe_branch_eq (c jhi x : ℤ) (hc : 0 ≤ c ∧ c < 128) (hjhi : 0 ≤ jhi ∧ jhi < 2)
    (hx : 128 * c + 32768 * jhi + 155648 ≤ x ∧ x < 128 * c + 32768 * jhi + 155776) :
    ((x % 4294967296) / 128 + 64) % 128 = c := by
  have h1 : x % 4294967296 = x := Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : x / 128 = 1216 + c + 256 * jhi := by omega
  rw [h1, h2]; omega

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidX iter_0 iter_1 tid copy_700000_0 ctaidZ ctaidY p_8 p_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_sz_M : ℤ}
  {e_input_problem_a : List ℤ → ℝ}
  {e_input_problem_b : List ℤ → ℝ}
  {e_input_problem_grouped_layout : List ℤ → ℤ}
  {e_input_problem_mk_alignment : ℤ}
  {e_sz_G : ℤ}
  {e_sz_K : ℤ}
  {e_sz_N : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {cut_112 : ℤ → ℤ → ℤ}
  {cut_107 : ℤ → ℤ → ℤ}
  (H : CertHyps ctaidX iter_0 iter_1 tid copy_700000_0 ctaidZ ctaidY p_8 p_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_sz_M e_input_problem_a e_input_problem_b e_input_problem_grouped_layout e_input_problem_mk_alignment e_sz_G e_sz_K e_sz_N mem_32 memReal_32 cut_112 cut_107)
include H

private lemma h_grouped_facts :
    ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ) =
      (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ∧
    ((0 : ℤ) ≤ cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) ∧
      cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) < (e_sz_M + 255) / 256) ∧
    (cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) =
      ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) +
        (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) %
          (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))))) ∧
    ((0 : ℤ) ≤ cut_107 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) ∧
      cut_107 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) < 32) ∧
    (cut_107 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) =
      (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) /
        (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) ∧
    (e_sz_M < 2147483648) ∧ (e_sz_K = 4096) ∧ (e_sz_G = 4) ∧ (e_input_problem_mk_alignment = 256) ∧
    (e_input_problem_grouped_layout [cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) * 256] = -1 ∨
      (0 ≤ e_input_problem_grouped_layout [cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) * 256] ∧
       e_input_problem_grouped_layout [cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) * 256] < 4)) ∧
    (cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) * 256 + (iter_1 * 32 + 16 + (tid % 4) * 2 + copy_700000_0 % 2) < e_sz_M) := by
  let K : ℤ := ((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))
  let T : ℤ := iter_0 * (18446744073709551616 : ℤ)
  have hK : K % 18446744073709551616 = K := by
    have := H.h_ctaidZ_lo; have := H.h_ctaidZ_hi
    have := H.h_ctaidX_lo; have := H.h_ctaidX_hi
    have := H.h_ctaidY_lo; have := H.h_ctaidY_hi
    dsimp only [K]; omega
  have hKcomm : (ctaidZ * 140737488355328) + ((ctaidY * 2147483648) + ctaidX) = K := by dsimp only [K]; ring
  have hTcomm : (0 : ℤ) + (18446744073709551616 : ℤ) * iter_0 = T := by dsimp only [T]; ring
  have hg := And.intro H.h_guard_0 (And.intro (And.intro (And.intro H.h_guard_8 H.h_guard_9) H.h_guard_10) (And.intro H.h_guard_11 H.h_guard_12))
  have h3 := H.h_assert_3.resolve_left (not_not.mpr hg)
  have h4 := H.h_assert_4.resolve_left (not_not.mpr hg)
  have h8 := H.h_assert_8.resolve_left (not_not.mpr hg)
  have h9 := H.h_assert_9.resolve_left (not_not.mpr hg)
  have ha0 := H.h_assert_0; have ha1 := H.h_assert_1; have ha2 := H.h_assert_2
  have ha5 := H.h_assert_5; have ha6 := H.h_assert_6; have ha7 := H.h_assert_7
  rw [hKcomm, hTcomm, hK] at h3 h4 h8 h9
  rw [show (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % 18446744073709551616 = K from hK] at ha0 ha1 ha2 ha5 ha6 ha7
  have hp8 : p_8 = e_sz_M := H.h_pre_4
  have hM_lo : 0 < e_sz_M := by rw [← hp8]; exact H.h_pre_10
  have hM_hi : e_sz_M < 2147483648 := by rw [← hp8]; exact H.h_pre_11
  have hc112_b : 0 ≤ cut_112 K T ∧ cut_112 K T < (e_sz_M + 255) / 256 := by
    rw [hp8] at h4
    set c : ℤ := cut_112 K T; clear_value c
    split_ifs at h3 h4 <;> clear * - ha0 ha1 h3 h4 hM_lo hM_hi <;> omega
  have hc112_eq : cut_112 K T = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) +
      (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) %
        (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) := by
    rw [hp8] at ha2
    have hlt : ¬ ((2147483648 : ℤ) ≤ cut_112 K T) := by clear * - hc112_b hM_hi; omega
    rw [if_neg hlt] at ha2; exact ha2
  have hc107_b : 0 ≤ cut_107 K T ∧ cut_107 K T < 32 := by
    set c : ℤ := cut_107 K T; clear_value c
    split_ifs at h8 h9 <;> clear * - ha5 ha6 h8 h9 <;> omega
  have hc107_eq : cut_107 K T = (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) /
      (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) := by
    rw [hp8] at ha7
    have hlt : ¬ ((32768 : ℤ) ≤ cut_107 K T) := by clear * - hc107_b; omega
    rw [if_neg hlt] at ha7; exact ha7
  have hj_mem : cut_112 K T * 256 ∈ Finset.Ico (0 : ℤ) e_sz_M := by
    rw [Finset.mem_Ico]; clear * - hc112_b hM_lo; omega
  have h1 := H.h_pre_1 (cut_112 K T * 256) hj_mem
  have hG : e_sz_G = 4 := H.h_pre_7.symm
  have hK_sz : e_sz_K = 4096 := H.h_pre_6.symm
  have hAlign : e_input_problem_mk_alignment = 256 := H.h_pre_3.symm
  have hrow_lt : cut_112 K T * 256 + (iter_1 * 32 + 16 + (tid % 4) * 2 + copy_700000_0 % 2) < e_sz_M := by
    have hiv := H.h_inView_1
    have hi1_0 := H.h_iter_1_lo; have hi1_1 := H.h_iter_1_hi
    have ht0 := H.htid_lo; have ht1 := H.htid_hi
    have hcp0 := H.h_copy_700000_0_lo; have hcp1 := H.h_copy_700000_0_hi
    rw [show (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % 18446744073709551616 = K from hK] at hiv
    have hrew : ((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 K T) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ)) =
        cut_112 K T * 256 + (iter_1 * 32 + 16 + (tid % 4) * 2 + copy_700000_0 % 2) := by ring
    rw [hrew] at hiv
    rw [h_6ffe_toSigned32_eq _ (by clear * - hc112_b hi1_0 hi1_1 ht0 ht1 hcp0 hcp1; omega)
        (by clear * - hc112_b hM_hi hi1_0 hi1_1 ht0 ht1 hcp0 hcp1; omega)] at hiv
    rw [Int.emod_eq_of_lt (by clear * - hc112_b hi1_0 hi1_1 ht0 ht1 hcp0 hcp1; omega)
        (by clear * - hc112_b hM_hi hi1_0 hi1_1 ht0 ht1 hcp0 hcp1; omega)] at hiv
    exact hiv
  exact ⟨hK, hc112_b, hc112_eq, hc107_b, hc107_eq, hM_hi, hK_sz, hG, hAlign, by rw [hG] at h1; exact h1.1, hrow_lt⟩


theorem milestone_kl_eq_normK :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (if (((((((((((((((((((Int.tdiv ((toSigned .w64 (((((((((iter_1 * (32 : ℤ)) + (((iter_0) % (2 : ℤ)) * (256 : ℤ))) + (16 : ℤ))) % (65536 : ℤ)) * (16 : ℤ)) - (((iter_0) % (2 : ℤ)) * (4096 : ℤ))) % (4294967296 : ℤ))))) ((128 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + (((tid) % (4 : ℤ)) * (288 : ℤ))) + (((j_0) % (8 : ℤ)) * (2 : ℤ))) + ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (32768 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) + (((((((j_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + copy_700000_0)) % (2 : ℤ)) * (16 : ℤ))) + (if ((((((j_0) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (((((tid) % (2 : ℤ)) * (288 : ℤ)) + ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (448 : ℤ))) + (64 : ℤ)) else (0 : ℤ))) + (if ((((((j_0) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (((((tid) % (2 : ℤ)) * (224 : ℤ)) + ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) + (32 : ℤ)) else (0 : ℤ))) + (8192 : ℤ)) - (if ((((((j_0) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (((tid) % (4 : ℤ)) * (288 : ℤ)) else (0 : ℤ))) - (if ((((((j_0) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (((tid) % (4 : ℤ)) * (288 : ℤ)) else (0 : ℤ))) % (4294967296 : ℤ)) + (24576 : ℤ)) / (32768 : ℤ)) - (1 : ℤ)) = (((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ))) ∧ ((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((iter_1) % (8 : ℤ)) * (32 : ℤ))) + (16 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M)) then ((e_input_problem_b [(max ((0 : ℤ)) ((e_input_problem_grouped_layout [((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)))]))), ((((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((((((iter_1 * (32 : ℤ)) + ((((copy_700000_0) / (4 : ℤ)) % (18446744073709551616 : ℤ)) * (1048576 : ℤ))) + (((iter_0) % (2 : ℤ)) * (256 : ℤ))) + (16 : ℤ)) % (4294967296 : ℤ))) / (65536 : ℤ))) % (32 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) - (32 : ℤ)) % (18446744073709551616 : ℤ))), j_0]) * (e_input_problem_a [(((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((iter_1) % (8 : ℤ)) * (32 : ℤ))) + (16 : ℤ)) % (18446744073709551616 : ℤ))), j_0])) else (((0 : ℤ)) : ℝ))) =
    (if (((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + (iter_1 * (32 : ℤ))) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + ((((16 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_problem_a [(((((((16 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ))) + (iter_1 * (32 : ℤ))) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))), j_0]) * (e_input_problem_b [(max ((0 : ℤ)) ((e_input_problem_grouped_layout [((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)))]))), (((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))), j_0]))) else (((0 : ℤ)) : ℝ)) := by
  obtain ⟨_, hc112_b, hc112_eq, hc107_b, hc107_eq, hM_hi, _, _, _, _, hrow_lt⟩ := h_grouped_facts H
  have htid_lo := H.htid_lo; have htid_hi := H.htid_hi; have htg := H.htid_guard
  have htid_range : 128 ≤ tid ∧ tid < 160 := by clear * - htid_lo htid_hi htg; omega
  have hi1_0 := H.h_iter_1_lo; have hi1_1 := H.h_iter_1_hi
  have hcp0 := H.h_copy_700000_0_lo; have hcp1 := H.h_copy_700000_0_hi
  set m_tile : ℤ := (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) +
      (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) %
        (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))
  set n_tile : ℤ := ((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) /
      (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))
  have hm_b : 0 ≤ m_tile ∧ m_tile < (e_sz_M + 255) / 256 := by rw [← hc112_eq]; exact hc112_b
  have hn_b : 0 ≤ n_tile ∧ n_tile < 32 := by rw [← hc107_eq]; exact hc107_b
  have hrow_lt' : m_tile * 256 + (iter_1 * 32 + 16 + (tid % 4) * 2 + copy_700000_0 % 2) < e_sz_M := by rw [← hc112_eq]; exact hrow_lt
  have hcond_nk : ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + (iter_1 * (32 : ℤ))) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)) + (((16 : ℤ) + (tid % 4) * 2 + copy_700000_0 % 2) % 18446744073709551616) < e_sz_M := by
    have htile_eq : ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + (iter_1 * (32 : ℤ))) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)) = m_tile * 256 + iter_1 * 32 := by
      dsimp only [m_tile]; ring
    rw [htile_eq]; clear * - hm_b hrow_lt' hi1_0 hi1_1 htid_range hcp0 hcp1; omega
  rw [if_pos hcond_nk]
  refine Finset.sum_congr rfl fun j_0 hj => ?_
  rw [Finset.mem_Ico] at hj; obtain ⟨hj0, hj1⟩ := hj
  have htdiv_val : (Int.tdiv (PtxSem.Semantics.toSigned .w64 ((((((iter_1 * 32 + (iter_0 % 2) * 256) + 16) % 65536) * 16) - (iter_0 % 2) * 4096) % 4294967296)) 128) % 18446744073709551616 = iter_1 * 4 + 2 := by
    have h1 : (((((iter_1 * 32 + (iter_0 % 2) * 256) + 16) % 65536) * 16) - (iter_0 % 2) * 4096) % 4294967296 = iter_1 * 512 + 256 := by
      clear * - hi1_0 hi1_1; omega
    rw [h1, h_6ffe_toSigned64_eq _ (by clear * - hi1_0; omega) (by clear * - hi1_1; omega),
        Int.tdiv_eq_ediv_of_nonneg (by clear * - hi1_0; omega)]
    clear * - hi1_0 hi1_1; omega
  have hkl_c1 : ((((((((((((((((Int.tdiv (PtxSem.Semantics.toSigned .w64 ((((((iter_1 * 32 + (iter_0 % 2) * 256) + 16) % 65536) * 16) - (iter_0 % 2) * 4096) % 4294967296)) 128) % 18446744073709551616) * 1024 + (tid % 4) * 288) + (j_0 % 8) * 2) + (((j_0 / 64) % 18446744073709551616) % 4) * 32768) + (copy_700000_0 % 2) * 128) + (((j_0 / 8) % 18446744073709551616 + copy_700000_0) % 2) * 16) +
      (if ((j_0 / 32) % 18446744073709551616) % 2 = 1 then (((tid % 2) * 288 + (((tid / 2) % 18446744073709551616) % 2) * 448) + 64) else 0)) +
      (if ((j_0 / 16) % 18446744073709551616) % 2 = 1 then (((tid % 2) * 224 + (((tid / 2) % 18446744073709551616) % 2) * 576) + 32) else 0)) + 8192) -
      (if ((j_0 / 32) % 18446744073709551616) % 2 = 1 then (tid % 4) * 288 else 0)) -
      (if ((j_0 / 16) % 18446744073709551616) % 2 = 1 then (tid % 4) * 288 else 0)) % 4294967296) + 24576) / 32768) - 1) =
      ((j_0 / 64) % 18446744073709551616) % 4 := by
    rw [htdiv_val]
    set j64 : ℤ := ((j_0 / 64) % 18446744073709551616) % 4
    set j8b : ℤ := ((j_0 / 8) % 18446744073709551616 + copy_700000_0) % 2
    have hj64 : 0 ≤ j64 ∧ j64 < 4 := by dsimp only [j64]; clear * - hj0 hj1; omega
    have hj8b : 0 ≤ j8b ∧ j8b < 2 := by dsimp only [j8b]; clear * - hj0 hj1 hcp0 hcp1; omega
    clear_value j64 j8b
    have ht2 : ((tid / 2) % 18446744073709551616) % 2 = (tid % 4) / 2 := by clear * - htid_range; omega
    have ht1 : tid % 2 = (tid % 4) % 2 := by clear * - htid_range; omega
    rw [ht2, ht1]
    set t4 : ℤ := tid % 4
    have ht4 : 0 ≤ t4 ∧ t4 < 4 := by dsimp only [t4]; clear * - htid_range; omega
    clear_value t4
    split_ifs <;> (
      rw [Int.emod_eq_of_lt (by clear * - hi1_0 hi1_1 ht4 hcp0 hcp1 hj0 hj1 hj64 hj8b; omega)
          (by clear * - hi1_0 hi1_1 ht4 hcp0 hcp1 hj0 hj1 hj64 hj8b; omega)]
      clear * - hi1_0 hi1_1 ht4 hcp0 hcp1 hj0 hj1 hj64 hj8b; omega)
  have hkl_c2 : (((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + ((((((tid % 4) * 2 + copy_700000_0 % 2) + (iter_1 % 8) * 32) + 16) % 18446744073709551616))) < e_sz_M := by
    have htile_eq : (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)) = m_tile * 256 := by
      dsimp only [m_tile]; ring
    rw [htile_eq]; clear * - hm_b hrow_lt' hi1_0 hi1_1 htid_range hcp0 hcp1; omega
  rw [if_pos ⟨hkl_c1, hkl_c2⟩, mul_comm]
  congr 1
  · congr 1; simp only [List.cons.injEq, and_true]
    have hmod_r : ∀ x : ℤ, 0 ≤ x → x < 18446744073709551616 → x % 18446744073709551616 = x := fun _ h0 h1 => Int.emod_eq_of_lt h0 h1
    have hi1_m : iter_1 % 8 = iter_1 := by clear * - hi1_0 hi1_1; omega
    rw [hi1_m, hmod_r _ (by clear * - hi1_0 hi1_1 htid_range hcp0 hcp1; omega) (by clear * - hi1_0 hi1_1 htid_range hcp0 hcp1; omega),
        hmod_r _ (by clear * - hi1_0 hi1_1 htid_range hcp0 hcp1; omega) (by clear * - hi1_0 hi1_1 htid_range hcp0 hcp1; omega)]
    ring
  · congr 1; simp only [List.cons.injEq, and_true, true_and]
    have hnt_rew : ((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) /
        (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))) = n_tile := rfl
    have hcol_rhs : (((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))) = n_tile * 128 + ((tid / 4) % 8 + ((copy_700000_0 / 2) % 4) * 8) := by
      rw [hnt_rew]; clear * - hn_b htid_range hcp0 hcp1; omega
    rw [hcol_rhs]
    try rw [hnt_rew]
    have hs4 : ((((iter_1 * 32 + ((copy_700000_0 / 4) % 18446744073709551616) * 1048576) + (iter_0 % 2) * 256) + 16) % 4294967296) / 65536 % 32 = (copy_700000_0 / 4) * 16 := by
      clear * - hi1_0 hi1_1 hcp0 hcp1; omega
    rw [hs4]; clear * - htid_range hcp0 hcp1; omega

theorem milestone_normK_eq_normS :
    (if (((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + (iter_1 * (32 : ℤ))) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + ((((16 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_problem_a [(((((((16 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ))) + (iter_1 * (32 : ℤ))) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))), j_0]) * (e_input_problem_b [(max ((0 : ℤ)) ((e_input_problem_grouped_layout [((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)))]))), (((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))), j_0]))) else (((0 : ℤ)) : ℝ)) =
    (if ((max ((if ((e_input_problem_grouped_layout [(((toSigned .w32 (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ))]) < (0 : ℤ)) then (0 : ℤ) else (e_input_problem_grouped_layout [(((toSigned .w32 (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ))]))) ((0 : ℤ))) < (4 : ℤ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_problem_a [((toSigned .w32 (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (iter_1 * (32 : ℤ))) + (((16 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_problem_b [(max ((if ((e_input_problem_grouped_layout [(((toSigned .w32 (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ))]) < (0 : ℤ)) then (0 : ℤ) else (e_input_problem_grouped_layout [(((toSigned .w32 (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ))]))) ((0 : ℤ))), (((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))), j_0]))) else (((0 : ℤ)) : ℝ)) := by
  obtain ⟨hK, hc112_b, hc112_eq, hc107_b, hc107_eq, hM_hi, _, _, _, hgl_rng, hrow_lt⟩ := h_grouped_facts H
  have htid_lo := H.htid_lo; have htid_hi := H.htid_hi; have htg := H.htid_guard
  have htid_range : 128 ≤ tid ∧ tid < 160 := by clear * - htid_lo htid_hi htg; omega
  have hi1_0 := H.h_iter_1_lo; have hi1_1 := H.h_iter_1_hi
  have hcp0 := H.h_copy_700000_0_lo; have hcp1 := H.h_copy_700000_0_hi
  rw [hK]
  set K : ℤ := ((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))
  set T : ℤ := iter_0 * (18446744073709551616 : ℤ)
  set c112 : ℤ := cut_112 K T
  set c107 : ℤ := cut_107 K T
  have hts_c112 : PtxSem.Semantics.toSigned .w32 (c112 % 4294967296) % 18446744073709551616 = c112 := by
    rw [h_6ffe_toSigned32_eq _ hc112_b.1 (by clear * - hc112_b hM_hi; omega)]; clear * - hc112_b hM_hi; omega
  have hcond_nk : ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + (iter_1 * (32 : ℤ))) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)) + (((16 : ℤ) + (tid % 4) * 2 + copy_700000_0 % 2) % 18446744073709551616) < e_sz_M := by
    have htile_eq : ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + (iter_1 * (32 : ℤ))) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)) = c112 * 256 + iter_1 * 32 := by
      rw [hc112_eq]; ring
    rw [htile_eq]; clear * - hc112_b hrow_lt hi1_0 hi1_1 htid_range hcp0 hcp1; omega
  have hcond_ns : max (if e_input_problem_grouped_layout [c112 * 256] < 0 then 0 else e_input_problem_grouped_layout [c112 * 256]) 0 < 4 := by
    rcases hgl_rng with h | ⟨h0, h1⟩
    · rw [h]; split_ifs <;> omega
    · split_ifs <;> omega
  rw [hts_c112]
  rw [if_pos hcond_nk, if_pos hcond_ns]
  refine Finset.sum_congr rfl fun j_0 hj => ?_
  congr 1
  · congr 1; simp only [List.cons.injEq, and_true]
    have htile_eq : ((((16 : ℤ) + (tid % 4) * 2 + copy_700000_0 % 2) % 18446744073709551616 + ((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + (iter_1 * (32 : ℤ))) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)) = c112 * 256 + (iter_1 * 32 + 16 + (tid % 4) * 2 + copy_700000_0 % 2) := by
      have hm1 : ((16 : ℤ) + (tid % 4) * 2 + copy_700000_0 % 2) % 18446744073709551616 = 16 + (tid % 4) * 2 + copy_700000_0 % 2 := by clear * - htid_range hcp0 hcp1; omega
      rw [hm1]; rw [hc112_eq]; ring
    rw [htile_eq]
    have hts_row : PtxSem.Semantics.toSigned .w32 ((c112 * 256 + (iter_1 * 32 + 16 + (tid % 4) * 2 + copy_700000_0 % 2)) % 4294967296) % 18446744073709551616 = c112 * 256 + (iter_1 * 32 + 16 + (tid % 4) * 2 + copy_700000_0 % 2) := by
      rw [h_6ffe_toSigned32_eq _ (by clear * - hc112_b hi1_0 hi1_1 htid_range hcp0 hcp1; omega) (by clear * - hc112_b hM_hi hi1_0 hi1_1 htid_range hcp0 hcp1; omega)]
      clear * - hc112_b hM_hi hi1_0 hi1_1 htid_range hcp0 hcp1; omega
    have hrew_r : ∀ x : ℤ, x = c112 * 256 + (iter_1 * 32 + 16 + (tid % 4) * 2 + copy_700000_0 % 2) → PtxSem.Semantics.toSigned .w32 (x % 4294967296) % 18446744073709551616 = c112 * 256 + (iter_1 * 32 + 16 + (tid % 4) * 2 + copy_700000_0 % 2) := by
      intro x hx; rw [hx]; exact hts_row
    rw [hrew_r _ (by ring)]
  · congr 1; simp only [List.cons.injEq, and_true]
    have htile_eq : (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)) = c112 * 256 := by
      rw [hc112_eq]; ring
    rw [htile_eq]; split_ifs <;> omega

theorem milestone_normS_eq_rawS :
    (if ((max ((if ((e_input_problem_grouped_layout [(((toSigned .w32 (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ))]) < (0 : ℤ)) then (0 : ℤ) else (e_input_problem_grouped_layout [(((toSigned .w32 (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ))]))) ((0 : ℤ))) < (4 : ℤ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_problem_a [((toSigned .w32 (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (iter_1 * (32 : ℤ))) + (((16 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_problem_b [(max ((if ((e_input_problem_grouped_layout [(((toSigned .w32 (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ))]) < (0 : ℤ)) then (0 : ℤ) else (e_input_problem_grouped_layout [(((toSigned .w32 (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ))]))) ((0 : ℤ))), (((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))), j_0]))) else (((0 : ℤ)) : ℝ)) =
    ((((1 : ℤ)) : ℝ) * (if (((0 : ℤ) ≤ (if ((if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment) < e_sz_M) then (e_input_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment)]) else (-1 : ℤ)) < (0 : ℤ)) then (0 : ℤ) else (if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment) < e_sz_M) then (e_input_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment)]) else (-1 : ℤ)))) ∧ ((max ((if ((if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment) < e_sz_M) then (e_input_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment)]) else (-1 : ℤ)) < (0 : ℤ)) then (0 : ℤ) else (if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment) < e_sz_M) then (e_input_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment)]) else (-1 : ℤ)))) ((0 : ℤ))) < e_sz_G)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_K), ((e_input_problem_a [((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_problem_b [(max ((if ((if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment) < e_sz_M) then (e_input_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment)]) else (-1 : ℤ)) < (0 : ℤ)) then (0 : ℤ) else (if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment) < e_sz_M) then (e_input_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment)]) else (-1 : ℤ)))) ((0 : ℤ))), ((toSigned .w32 ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) + ((cut_107 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) else (((0 : ℤ)) : ℝ))) := by
  obtain ⟨hK, hc112_b, _, hc107_b, hc107_eq, hM_hi, hK_sz, hG, hAlign, hgl_rng, hrow_lt⟩ := h_grouped_facts H
  have htid_lo := H.htid_lo; have htid_hi := H.htid_hi; have htg := H.htid_guard
  have htid_range : 128 ≤ tid ∧ tid < 160 := by clear * - htid_lo htid_hi htg; omega
  have hi1_0 := H.h_iter_1_lo; have hi1_1 := H.h_iter_1_hi
  have hcp0 := H.h_copy_700000_0_lo; have hcp1 := H.h_copy_700000_0_hi
  rw [hK, hK_sz, hG, hAlign, show ((1 : ℤ) : ℝ) = 1 by norm_num, one_mul]
  set K : ℤ := ((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))
  set T : ℤ := iter_0 * (18446744073709551616 : ℤ)
  set c112 : ℤ := cut_112 K T
  set c107 : ℤ := cut_107 K T
  have hts_c112 : PtxSem.Semantics.toSigned .w32 (c112 % 4294967296) % 18446744073709551616 = c112 := by
    rw [h_6ffe_toSigned32_eq _ hc112_b.1 (by clear * - hc112_b hM_hi; omega)]; clear * - hc112_b hM_hi; omega
  have hts_row : PtxSem.Semantics.toSigned .w32 ((c112 * 256 + (iter_1 * 32 + 16 + (tid % 4) * 2 + copy_700000_0 % 2)) % 4294967296) % 18446744073709551616 = c112 * 256 + (iter_1 * 32 + 16 + (tid % 4) * 2 + copy_700000_0 % 2) := by
    rw [h_6ffe_toSigned32_eq _ (by clear * - hc112_b hi1_0 hi1_1 htid_range hcp0 hcp1; omega) (by clear * - hc112_b hM_hi hi1_0 hi1_1 htid_range hcp0 hcp1; omega)]
    clear * - hc112_b hM_hi hi1_0 hi1_1 htid_range hcp0 hcp1; omega
  have hrew_r : ∀ x : ℤ, x = c112 * 256 + (iter_1 * 32 + 16 + (tid % 4) * 2 + copy_700000_0 % 2) → PtxSem.Semantics.toSigned .w32 (x % 4294967296) % 18446744073709551616 = c112 * 256 + (iter_1 * 32 + 16 + (tid % 4) * 2 + copy_700000_0 % 2) := by
    intro x hx; rw [hx]; exact hts_row
  have hrew_r1 := hrew_r (((c112 * 256) + (iter_1 * 32)) + ((16 + (tid % 4) * 2) + copy_700000_0 % 2)) (by ring)
  have hrew_r2 := hrew_r ((((tid % 4) * 2) + copy_700000_0 % 2) + (((c112 * 16 + iter_1 * 2) + 1) * 16)) (by ring)
  have halign_eq : (c112 * 256 + (iter_1 * 32 + 16 + (tid % 4) * 2 + copy_700000_0 % 2)) / 256 * 256 = c112 * 256 := by clear * - hc112_b hi1_0 hi1_1 htid_range hcp0 hcp1; omega
  have hc112_lt : c112 * 256 < e_sz_M := by clear * - hrow_lt hi1_0 hi1_1 htid_range hcp0 hcp1; omega
  simp only [hts_c112, hrew_r1, hrew_r2]
  rw [halign_eq, if_pos hc112_lt]
  have hcond_ns : max (if e_input_problem_grouped_layout [c112 * 256] < 0 then 0 else e_input_problem_grouped_layout [c112 * 256]) 0 < 4 := by
    rcases hgl_rng with h | ⟨h0, h1⟩
    · rw [h]; split_ifs <;> omega
    · split_ifs <;> omega
  have hcond_rs : 0 ≤ (if e_input_problem_grouped_layout [c112 * 256] < 0 then 0 else e_input_problem_grouped_layout [c112 * 256]) ∧
      max (if e_input_problem_grouped_layout [c112 * 256] < 0 then 0 else e_input_problem_grouped_layout [c112 * 256]) 0 < 4 :=
    ⟨by split_ifs <;> omega, hcond_ns⟩
  rw [if_pos hcond_ns, if_pos hcond_rs]
  refine Finset.sum_congr rfl fun j_0 hj => ?_
  congr 1; congr 1; simp only [List.cons.injEq, and_true, true_and]
  have ht4_m : (tid / 4) % 18446744073709551616 = tid / 4 := Int.emod_eq_of_lt (by clear * - htid_range; omega) (by clear * - htid_range; omega)
  have ht32_m : (tid / 32) % 18446744073709551616 = tid / 32 := Int.emod_eq_of_lt (by clear * - htid_range; omega) (by clear * - htid_range; omega)
  have hcp2_m : (copy_700000_0 / 2) % 18446744073709551616 = copy_700000_0 / 2 := Int.emod_eq_of_lt (by clear * - hcp0; omega) (by clear * - hcp1; omega)
  have hmod64 : ∀ x : ℤ, 0 ≤ x → x < 18446744073709551616 → x % 18446744073709551616 = x := fun _ h0 h1 => Int.emod_eq_of_lt h0 h1
  rw [h_6ffe_toSigned32_eq _ (by simp only [ht4_m, ht32_m, hcp2_m]; clear * - hc107_b htid_range hcp0 hcp1; omega) (by simp only [ht4_m, ht32_m, hcp2_m]; clear * - hc107_b htid_range hcp0 hcp1; omega)]
  try rw [h_6ffe_toSigned32_eq _ (by simp only [ht4_m, ht32_m, hcp2_m]; clear * - hc107_b htid_range hcp0 hcp1; omega) (by simp only [ht4_m, ht32_m, hcp2_m]; clear * - hc107_b htid_range hcp0 hcp1; omega)]
  try rw [← hc107_eq]
  simp only [ht4_m, ht32_m, hcp2_m]
  try rw [hmod64 _ (by clear * - hc107_b htid_range hcp0 hcp1; omega) (by clear * - hc107_b htid_range hcp0 hcp1; omega)]
  try rw [hmod64 _ (by clear * - hc107_b htid_range hcp0 hcp1; omega) (by clear * - hc107_b htid_range hcp0 hcp1; omega)]
  try (clear * - hc107_b htid_range hcp0 hcp1; omega)

theorem milestone_kl_eq_rawS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (if (((((((((((((((((((Int.tdiv ((toSigned .w64 (((((((((iter_1 * (32 : ℤ)) + (((iter_0) % (2 : ℤ)) * (256 : ℤ))) + (16 : ℤ))) % (65536 : ℤ)) * (16 : ℤ)) - (((iter_0) % (2 : ℤ)) * (4096 : ℤ))) % (4294967296 : ℤ))))) ((128 : ℤ))) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) + (((tid) % (4 : ℤ)) * (288 : ℤ))) + (((j_0) % (8 : ℤ)) * (2 : ℤ))) + ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (32768 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) + (((((((j_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + copy_700000_0)) % (2 : ℤ)) * (16 : ℤ))) + (if ((((((j_0) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (((((tid) % (2 : ℤ)) * (288 : ℤ)) + ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (448 : ℤ))) + (64 : ℤ)) else (0 : ℤ))) + (if ((((((j_0) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (((((tid) % (2 : ℤ)) * (224 : ℤ)) + ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) + (32 : ℤ)) else (0 : ℤ))) + (8192 : ℤ)) - (if ((((((j_0) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (((tid) % (4 : ℤ)) * (288 : ℤ)) else (0 : ℤ))) - (if ((((((j_0) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (((tid) % (4 : ℤ)) * (288 : ℤ)) else (0 : ℤ))) % (4294967296 : ℤ)) + (24576 : ℤ)) / (32768 : ℤ)) - (1 : ℤ)) = (((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ))) ∧ ((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((iter_1) % (8 : ℤ)) * (32 : ℤ))) + (16 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M)) then ((e_input_problem_b [(max ((0 : ℤ)) ((e_input_problem_grouped_layout [((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)))]))), ((((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((((((iter_1 * (32 : ℤ)) + ((((copy_700000_0) / (4 : ℤ)) % (18446744073709551616 : ℤ)) * (1048576 : ℤ))) + (((iter_0) % (2 : ℤ)) * (256 : ℤ))) + (16 : ℤ)) % (4294967296 : ℤ))) / (65536 : ℤ))) % (32 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) - (32 : ℤ)) % (18446744073709551616 : ℤ))), j_0]) * (e_input_problem_a [(((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((iter_1) % (8 : ℤ)) * (32 : ℤ))) + (16 : ℤ)) % (18446744073709551616 : ℤ))), j_0])) else (((0 : ℤ)) : ℝ))) =
    ((((1 : ℤ)) : ℝ) * (if (((0 : ℤ) ≤ (if ((if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment) < e_sz_M) then (e_input_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment)]) else (-1 : ℤ)) < (0 : ℤ)) then (0 : ℤ) else (if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment) < e_sz_M) then (e_input_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment)]) else (-1 : ℤ)))) ∧ ((max ((if ((if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment) < e_sz_M) then (e_input_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment)]) else (-1 : ℤ)) < (0 : ℤ)) then (0 : ℤ) else (if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment) < e_sz_M) then (e_input_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment)]) else (-1 : ℤ)))) ((0 : ℤ))) < e_sz_G)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_K), ((e_input_problem_a [((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_problem_b [(max ((if ((if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment) < e_sz_M) then (e_input_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment)]) else (-1 : ℤ)) < (0 : ℤ)) then (0 : ℤ) else (if (((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment) < e_sz_M) then (e_input_problem_grouped_layout [((((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (iter_1 * (2 : ℤ))) + (1 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) / e_input_problem_mk_alignment) * e_input_problem_mk_alignment)]) else (-1 : ℤ)))) ((0 : ℤ))), ((toSigned .w32 ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (8 : ℤ))) + ((cut_107 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) else (((0 : ℤ)) : ℝ))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 0)
  let n2 : SymTerm := SymTerm.const (148)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n1 n2
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n0 n3
  let n5 : SymTerm := SymTerm.const (256)
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n4 n5
  let n7 : SymTerm := SymTerm.const (2048)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n6 n7
  let n9 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 1)
  let n10 : SymTerm := SymTerm.const (32)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n9 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n8 n11
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n4 n5
  let n14 : SymTerm := SymTerm.const (8)
  let n15 : SymTerm := SymTerm.const (0)
  let n16 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.M" (PtxSem.Symbolic.SpecElemTy.nat)) n15
  let n17 : SymTerm := SymTerm.const (255)
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n16 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n18 n5
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n6 n14
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n19 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.min) (PtxSem.Symbolic.ZTy.int)) n14 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n13 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n23 n5
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n12 n24
  let n26 : SymTerm := SymTerm.const (16)
  let n27 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n28 : SymTerm := SymTerm.const (3)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n27 n28
  let n30 : SymTerm := SymTerm.const (2)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n29 n30
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n26 n31
  let n33 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.copyIndex 700000 0)
  let n34 : SymTerm := SymTerm.const (1)
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n33 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n32 n35
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n25 n36
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n37 n16
  let n39 : SymTerm := SymTerm.const (4096)
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n36 n8
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n40 n11
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n41 n24
  let n43 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n43 n15
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n42 n44
  let n46 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.problem.a" (PtxSem.Symbolic.SpecElemTy.real)) n45
  let n47 : SymTerm := SymTerm.const (0)
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n8 n24
  let n49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n48 n15
  let n50 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.problem.grouped_layout" (PtxSem.Symbolic.SpecElemTy.int)) n49
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.max) (PtxSem.Symbolic.ZTy.int)) n47 n50
  let n52 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n13 n22
  let n53 : SymTerm := SymTerm.const (128)
  let n54 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n52 n53
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n27 n30
  let n56 : SymTerm := SymTerm.const (7)
  let n57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n55 n56
  let n58 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n33 n34
  let n59 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n58 n28
  let n60 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n59 n14
  let n61 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n57 n60
  let n62 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n54 n61
  let n63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n62 n44
  let n64 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n51 n63
  let n65 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.problem.b" (PtxSem.Symbolic.SpecElemTy.real)) n64
  let n66 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n46 n65
  let n67 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n15 n39 n66
  let n68 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n15
  let n69 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n38 n67 n68
  n69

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
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 112 (PtxSem.Semantics.Width.w32)) n8 n11
  let n13 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt
  true
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) n12
  let n14 : SymTerm := SymTerm.const (256)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n13 n14
  let n16 : SymTerm := SymTerm.const (0)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n15 n16
  let n18 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.problem.grouped_layout" (PtxSem.Symbolic.SpecElemTy.int)) n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n18 n16
  let n20 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n19 n16 n18
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.max) (PtxSem.Symbolic.ZTy.int)) n20 n16
  let n22 : SymTerm := SymTerm.const (4)
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n21 n22
  let n24 : SymTerm := SymTerm.const (4096)
  let n25 : SymTerm := SymTerm.const (8)
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n12 n25
  let n27 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 1)
  let n28 : SymTerm := SymTerm.const (5)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n27 n28
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n26 n29
  let n31 : SymTerm := SymTerm.const (16)
  let n32 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n33 : SymTerm := SymTerm.const (3)
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n32 n33
  let n35 : SymTerm := SymTerm.const (2)
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n34 n35
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n31 n36
  let n38 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.copyIndex 700000 0)
  let n39 : SymTerm := SymTerm.const (1)
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n38 n39
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n37 n40
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n30 n41
  let n43 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt
  true
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) n42
  let n44 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n44 n16
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n43 n45
  let n47 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.problem.a" (PtxSem.Symbolic.SpecElemTy.real)) n46
  let n48 : SymTerm := SymTerm.const (148)
  let n49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n9 n48
  let n50 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n3 n49
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n50 n14
  let n52 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.M" (PtxSem.Symbolic.SpecElemTy.nat)) n16
  let n53 : SymTerm := SymTerm.const (255)
  let n54 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n52 n53
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n54 n14
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n50 n14
  let n57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n56 n25
  let n58 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n55 n57
  let n59 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.min) (PtxSem.Symbolic.ZTy.int)) n25 n58
  let n60 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n51 n59
  let n61 : SymTerm := SymTerm.const (128)
  let n62 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n60 n61
  let n63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n32 n35
  let n64 : SymTerm := SymTerm.const (7)
  let n65 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n63 n64
  let n66 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n38 n39
  let n67 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n66 n33
  let n68 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n67 n25
  let n69 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n65 n68
  let n70 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n62 n69
  let n71 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n70 n45
  let n72 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n21 n71
  let n73 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.problem.b" (PtxSem.Symbolic.SpecElemTy.real)) n72
  let n74 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n47 n73
  let n75 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n16 n24 n74
  let n76 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n16
  let n77 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n23 n75 n76
  n77

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end DeepGEMM.sm100_bf16_gemm_impl.sm100_6ffe46a79e.Functional.Write2_Site667_E0
