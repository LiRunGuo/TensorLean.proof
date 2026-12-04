import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 0 staging 4 writes of site 675 group 1 (site 675): by rewriting, its loops' values closed` (element 0)
- Outcome: `equalBy`, CTA bits: 9, lifted cells: 0
- Kernel steps: 381, Spec steps: 24, Join steps: 6
- Replay plan: 126 obligations, 163 condRules, 11 kernel stages, 8 spec stages -/

namespace DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Functional.Write0_Site675_E0_38d601
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidX iter_0 p_8 copy_700000_0 tid ctaidZ ctaidY nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_sz_M : ℤ)
    (e_input_a : List ℤ → ℝ)
    (e_input_b : List ℤ → ℝ)
    (e_sz_K : ℤ)
    (e_sz_N : ℤ)
    (e_sz_t : ℤ)
    (buf_0_16 : ℤ → ℤ)
    (buf_1_16 : ℤ → ℤ)
    (cut_101 : ℤ → ℤ → ℤ)
    (cut_98 : ℤ → ℤ → ℤ)
    (decodeBits : ℤ → ℝ) : Prop where
  h_e_sz_M_nonneg : (0 : ℤ) ≤ e_sz_M
  h_e_sz_K_nonneg : (0 : ℤ) ≤ e_sz_K
  h_e_sz_N_nonneg : (0 : ℤ) ≤ e_sz_N
  h_e_sz_t_nonneg : (0 : ℤ) ≤ e_sz_t
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (512 : ℤ)
  htid_lt_ntidX : tid < ntidX
  htid_guard : (tid / (128 : ℤ)) % (4 : ℤ) = (0 : ℤ)
  h_copy_700000_0_lo : (0 : ℤ) ≤ copy_700000_0
  h_copy_700000_0_hi : copy_700000_0 < 4
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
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
  h_guard_0 : (¬ (ctaidX ≥ ((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ))))
  h_guard_1 : ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) ≠ (8 : ℤ))
  h_guard_2 : ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) ≠ (9 : ℤ))
  h_guard_3 : (¬ ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) > (7 : ℤ)))
  h_guard_4 : (((Int.tdiv (tid) ((128 : ℤ))) % (4294967296 : ℤ)) = (0 : ℤ))
  h_guard_5 : ((toSigned .w32 (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)))) ≠ (0 : ℤ))
  h_guard_6 : (¬ (ctaidX ≥ ((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ))))
  h_guard_7 : ((toSigned .w64 ((((((132 : ℤ) + ctaidX) % (4294967296 : ℤ)) + ((132 : ℤ) * ((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)) - (((132 : ℤ) + ctaidX) % (4294967296 : ℤ))) + (131 : ℤ)) % (18446744073709551616 : ℤ))))) ((132 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))
  h_guard_8 : ((0 : ℤ) ≤ iter_0)
  h_guard_9 : (iter_0 < ((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)) - (((132 : ℤ) + ctaidX) % (4294967296 : ℤ))) + (131 : ℤ)) % (18446744073709551616 : ℤ))))) ((132 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_M)
  h_inView_2 : ((0 : ℤ) ≤ ((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (7 : ℤ)) * (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (7 : ℤ)) * (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_N)
  h_assert_0 : ((0 : ℤ) ≤ (cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))))
  h_assert_1 : ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) < (4294967296 : ℤ))
  h_assert_2 : ((if ((2147483648 : ℤ) ≤ (cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) - (4294967296 : ℤ)) else (cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) = ((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_assert_3 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((toSigned .w64 ((((((132 : ℤ) + ctaidX) % (4294967296 : ℤ)) + ((132 : ℤ) * ((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)) - (((132 : ℤ) + ctaidX) % (4294967296 : ℤ))) + (131 : ℤ)) % (18446744073709551616 : ℤ))))) ((132 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ)) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)) - (((132 : ℤ) + ctaidX) % (4294967296 : ℤ))) + (131 : ℤ)) % (18446744073709551616 : ℤ))))) ((132 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((0 : ℤ) ≤ (if ((2147483648 : ℤ) ≤ (cut_101 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_101 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_101 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))))
  h_assert_4 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((toSigned .w64 ((((((132 : ℤ) + ctaidX) % (4294967296 : ℤ)) + ((132 : ℤ) * ((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)) - (((132 : ℤ) + ctaidX) % (4294967296 : ℤ))) + (131 : ℤ)) % (18446744073709551616 : ℤ))))) ((132 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ)) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)) - (((132 : ℤ) + ctaidX) % (4294967296 : ℤ))) + (131 : ℤ)) % (18446744073709551616 : ℤ))))) ((132 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((if ((2147483648 : ℤ) ≤ (cut_101 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_101 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_101 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) < ((p_8 + (127 : ℤ)) / (128 : ℤ))))
  h_assert_5 : ((0 : ℤ) ≤ (cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))))
  h_assert_6 : ((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) < (4294967296 : ℤ))
  h_assert_7 : ((if ((2147483648 : ℤ) ≤ (cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then ((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) - (4294967296 : ℤ)) else (cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) = (((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))))
  h_assert_8 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((toSigned .w64 ((((((132 : ℤ) + ctaidX) % (4294967296 : ℤ)) + ((132 : ℤ) * ((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)) - (((132 : ℤ) + ctaidX) % (4294967296 : ℤ))) + (131 : ℤ)) % (18446744073709551616 : ℤ))))) ((132 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ)) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)) - (((132 : ℤ) + ctaidX) % (4294967296 : ℤ))) + (131 : ℤ)) % (18446744073709551616 : ℤ))))) ((132 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((0 : ℤ) ≤ (if ((2147483648 : ℤ) ≤ (cut_98 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_98 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_98 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))))
  h_assert_9 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((toSigned .w64 ((((((132 : ℤ) + ctaidX) % (4294967296 : ℤ)) + ((132 : ℤ) * ((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)) - (((132 : ℤ) + ctaidX) % (4294967296 : ℤ))) + (131 : ℤ)) % (18446744073709551616 : ℤ))))) ((132 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ)) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((max ((0 : ℤ)) ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)) - (((132 : ℤ) + ctaidX) % (4294967296 : ℤ))) + (131 : ℤ)) % (18446744073709551616 : ℤ))))) ((132 : ℤ))) % (18446744073709551616 : ℤ)))))) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((if ((2147483648 : ℤ) ≤ (cut_98 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_98 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_98 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) < (32 : ℤ)))
  h_assert_10 : ((0 : ℤ) ≤ (cut_101 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))
  h_assert_11 : ((cut_101 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) < (4294967296 : ℤ))
  h_assert_12 : ((if ((2147483648 : ℤ) ≤ (cut_101 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_101 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_101 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) = ((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_assert_13 : ((0 : ℤ) ≤ (cut_98 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))
  h_assert_14 : ((cut_98 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) < (4294967296 : ℤ))
  h_assert_15 : ((if ((2147483648 : ℤ) ≤ (cut_98 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_98 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_98 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) = (((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))))
  h_pre_0 : (e_sz_t = (0 : ℤ))
  h_pre_1 : (p_8 = e_sz_M)
  h_pre_2 : ((4096 : ℤ) = e_sz_N)
  h_pre_3 : ((4096 : ℤ) = e_sz_K)
  h_pre_4 : (nctaidX = (132 : ℤ))
  h_pre_5 : (nctaidY = (1 : ℤ))
  h_pre_6 : (nctaidZ = (1 : ℤ))
  h_pre_7 : (ntidX = (384 : ℤ))
  h_pre_8 : (ntidY = (1 : ℤ))
  h_pre_9 : (ntidZ = (1 : ℤ))
  h_pre_10 : ((0 : ℤ) < p_8)
  h_pre_11 : (p_8 < (2147483648 : ℤ))
  h_pre_12 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (132 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (1 : ℤ)))))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (384 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidX iter_0 p_8 copy_700000_0 tid ctaidZ ctaidY nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_sz_M : ℤ}
  {e_input_a : List ℤ → ℝ}
  {e_input_b : List ℤ → ℝ}
  {e_sz_K : ℤ}
  {e_sz_N : ℤ}
  {e_sz_t : ℤ}
  {buf_0_16 : ℤ → ℤ}
  {buf_1_16 : ℤ → ℤ}
  {cut_101 : ℤ → ℤ → ℤ}
  {cut_98 : ℤ → ℤ → ℤ}
  {decodeBits : ℤ → ℝ}
  (H : CertHyps ctaidX iter_0 p_8 copy_700000_0 tid ctaidZ ctaidY nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_sz_M e_input_a e_input_b e_sz_K e_sz_N e_sz_t buf_0_16 buf_1_16 cut_101 cut_98 decodeBits)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_6 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_9 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((j_0 * (2 : ℤ)) % (18446744073709551616 : ℤ)) = (j_0 * (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_10 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((iter_0 * (4 : ℤ)) % (4294967296 : ℤ)) = (iter_0 * (4 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_11 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((Int.tmod ((toSigned .w64 ((iter_0 * (4 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ)) = (Int.tmod ((iter_0 * (4 : ℤ))) ((6 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a truncated quotient of values not negative the Euclidean one" [Int.tdiv_eq_ediv, Int.tmod_eq_emod: 0 ≤ a → 0 ≤ b → a.tdiv b = a / b ∧ a.tmod b = a % b] -/
private lemma obl_rule_12 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((0 : ℤ) ≤ (iter_0 * (4 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_13 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((Int.tmod ((toSigned .w64 ((j_0 * (2 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) = (Int.tmod ((j_0 * (2 : ℤ))) ((3 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a truncated quotient of values not negative the Euclidean one" [Int.tdiv_eq_ediv, Int.tmod_eq_emod: 0 ≤ a → 0 ≤ b → a.tdiv b = a / b ∧ a.tmod b = a % b] -/
private lemma obl_rule_14 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((0 : ℤ) ≤ (j_0 * (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_15 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)) = (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_16 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) % (4294967296 : ℤ)) = (((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_17 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (4294967296 : ℤ)) = ((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_18 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (2 : ℤ)) % (4294967296 : ℤ)) = (((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_19 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (1 : ℤ)) % (4294967296 : ℤ)) = ((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (1 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_20 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((Int.tmod ((toSigned .w64 ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) else (0 : ℤ)))))) ((6 : ℤ))) % (18446744073709551616 : ℤ)) = (Int.tmod ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) else (0 : ℤ)))) ((6 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a truncated quotient of values not negative the Euclidean one" [Int.tdiv_eq_ediv, Int.tmod_eq_emod: 0 ≤ a → 0 ≤ b → a.tdiv b = a / b ∧ a.tmod b = a % b] -/
private lemma obl_rule_21 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((0 : ℤ) ≤ (((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) else (0 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_22 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((j_0 * (4 : ℤ)) % (18446744073709551616 : ℤ)) = (j_0 * (4 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_23 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) = ((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_24 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((Int.tmod ((toSigned .w64 (((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ)))))) ((6 : ℤ))) % (18446744073709551616 : ℤ)) = (Int.tmod (((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) ((6 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a truncated quotient of values not negative the Euclidean one" [Int.tdiv_eq_ediv, Int.tmod_eq_emod: 0 ≤ a → 0 ≤ b → a.tdiv b = a / b ∧ a.tmod b = a % b] -/
private lemma obl_rule_25 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((0 : ℤ) ≤ ((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_26 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) % (4294967296 : ℤ)) = ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_27 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_28 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) % (4294967296 : ℤ)) = (((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_29 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_30 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) % (4294967296 : ℤ)) = ((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_31 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_32 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) % (4294967296 : ℤ)) = (((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_33 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((j_1) % (8 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)) = (((j_1) % (8 : ℤ)) * (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_34 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) % (4294967296 : ℤ)) = ((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_35 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_36 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_37 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = (((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_38 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_39 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_40 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (((((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = ((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (((((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_41 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_42 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_43 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (((((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) % (4294967296 : ℤ)) = (((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (((((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_44 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (((((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) + (32768 : ℤ)) % (4294967296 : ℤ)) = ((((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (((((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) + (32768 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_45 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((iter_0 * (16 : ℤ)) % (18446744073709551616 : ℤ)) = (iter_0 * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_46 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((j_0 + (iter_0 * (16 : ℤ))) % (18446744073709551616 : ℤ)) = (j_0 + (iter_0 * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_47 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((tid) % (4 : ℤ)) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (4 : ℤ)) * (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_48 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (4 : ℤ)) * (2 : ℤ)) + (56 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_49 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((tid) % (4 : ℤ)) * (2 : ℤ)) + (56 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) = (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_50 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((tid) % (4 : ℤ)) * (256 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (4 : ℤ)) * (256 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_51 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) % (4294967296 : ℤ)) = (((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_52 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) % (4294967296 : ℤ)) = ((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_53 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((copy_700000_0) % (2 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) = (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_54 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) % (4294967296 : ℤ)) = (((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_55 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)) = ((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_56 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)) = (((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_57 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) + (((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) + (((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_58 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((tid) % (512 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (((tid) % (512 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_59 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((tid) % (512 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) % (512 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_60 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) + (((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((((((tid) % (512 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) + (((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((((((tid) % (512 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_61 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_62 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_63 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) + (((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((((((tid) % (512 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) % (4294967296 : ℤ)) = ((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) + (((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((((((tid) % (512 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_64 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) + (((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((((((tid) % (512 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) + (138240 : ℤ)) % (4294967296 : ℤ)) = (((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) + (((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((((((tid) % (512 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) + (138240 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_65 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_66 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((0 : ℤ) ≤ (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_67 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_68 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_69 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    (((0 : ℤ) ≤ (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_70 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_71 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_72 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_73 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a choice of integers on a few values, the affine form of its table" [a function on finitely many values equal to an affine form at each: that form (the oracle's equality] -/
private lemma obl_rule_74 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0)) else (0 : ℤ)) = ((2 : ℤ) * (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_75 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) % (18446744073709551616 : ℤ)) = ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (1024 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_76 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_77 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    (((0 : ℤ) ≤ (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_78 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (2048 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (2048 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_79 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    (((0 : ℤ) ≤ (((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ)) < (128 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_80 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    (((0 : ℤ) ≤ (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) < (64 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_81 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_82 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((((tid) % (4 : ℤ)) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (4 : ℤ)) * (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_83 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (4 : ℤ)) * (2 : ℤ)) + (56 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_84 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((((((tid) % (4 : ℤ)) * (2 : ℤ)) + (56 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) = (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a choice of integers on a few values, the affine form of its table" [a function on finitely many values equal to an affine form at each: that form (the oracle's equality] -/
private lemma obl_rule_85 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    ((if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0)) else (0 : ℤ)) = ((2 : ℤ) * (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_86 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((((tid) % (4 : ℤ)) * (256 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (4 : ℤ)) * (256 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_87 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((((copy_700000_0) % (2 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) = (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_88 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (512 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_89 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((0 : ℤ) ≤ (((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ)) < (256 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a choice of integers on a few values, the affine form of its table" [a function on finitely many values equal to an affine form at each: that form (the oracle's equality] -/
private lemma obl_rule_90 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    (((if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0) * (64 : ℤ)) = ((64 : ℤ) * (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a sum of a value's digits of a mixed radix, the value" [Check.chainDigits_value: 0 ≤ v → Σ digits(v) · places = v] -/
private lemma obl_rule_91 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((0 : ℤ) ≤ j_1) := by
  recon_cert_int

/-- Rule (kernel): "a choice of integers on a few values, the affine form of its table" [a function on finitely many values equal to an affine form at each: that form (the oracle's equality] -/
private lemma obl_rule_92 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0) * (64 : ℤ)) = ((64 : ℤ) * (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a sum of a value's digits of a mixed radix, the value" [Check.chainDigits_value: 0 ≤ v → Σ digits(v) · places = v] -/
private lemma obl_rule_93 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    ((0 : ℤ) ≤ j_1) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_94 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_95 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((0 : ℤ) ≤ (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_96 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_97 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_98 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    (((0 : ℤ) ≤ (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_99 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_100 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_101 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_102 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_103 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) % (18446744073709551616 : ℤ)) = ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (1024 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_104 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_105 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    (((0 : ℤ) ≤ (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_106 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (2048 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (2048 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_107 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    (((0 : ℤ) ≤ (((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ)) < (128 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_108 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    (((0 : ℤ) ≤ (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) < (64 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_109 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_110 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((tid) % (4 : ℤ)) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (4 : ℤ)) * (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_111 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (4 : ℤ)) * (2 : ℤ)) + (56 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_112 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((((tid) % (4 : ℤ)) * (2 : ℤ)) + (56 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) = (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_113 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((((tid) % (4 : ℤ)) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (4 : ℤ)) * (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_114 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (4 : ℤ)) * (2 : ℤ)) + (56 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_115 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((((((tid) % (4 : ℤ)) * (2 : ℤ)) + (56 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) = (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_116 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((((tid) % (4 : ℤ)) * (256 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (4 : ℤ)) * (256 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_117 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((((copy_700000_0) % (2 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) = (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_118 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (512 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_119 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((0 : ℤ) ≤ (((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ)) < (256 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_120 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_121 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_122 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_123 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_124 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_125 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_126 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_127 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((tid) % (4 : ℤ)) * (256 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (4 : ℤ)) * (256 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_128 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((copy_700000_0) % (2 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) = (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_158 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((0 : ℤ) ≤ (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) < (4 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_162 :
    (((toSigned .w32 ((((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + (((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = (((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)))) := by
  recon_cert_int

/-- equalBy intEq () -/
private lemma obl_join_163 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ))) < (4096 : ℤ))) (hg_1 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M))) :
    ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))) = ((toSigned .w32 (((((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_6 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_7 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_8 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_3 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((j_0 * (2 : ℤ)) % (18446744073709551616 : ℤ)) = (j_0 * (2 : ℤ))) := by
  recon_rule_step [obl_rule_9 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((iter_0 * (4 : ℤ)) % (4294967296 : ℤ)) = (iter_0 * (4 : ℤ))) := by
  recon_rule_step [obl_rule_10 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((Int.tmod ((toSigned .w64 ((iter_0 * (4 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ)) = (Int.tmod ((iter_0 * (4 : ℤ))) ((6 : ℤ)))) := by
  recon_rule_step [obl_rule_11 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a truncated quotient of values not negative the Euclidean one" [Int.tdiv_eq_ediv, Int.tmod_eq_emod: 0 ≤ a → 0 ≤ b → a.tdiv b = a / b ∧ a.tmod b = a % b] -/
private lemma rule_step_6 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((Int.tmod ((iter_0 * (4 : ℤ))) ((6 : ℤ))) = ((iter_0 * (4 : ℤ)) % (6 : ℤ))) := by
  recon_rule_step [obl_rule_12 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_7 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((Int.tmod ((toSigned .w64 ((j_0 * (2 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) = (Int.tmod ((j_0 * (2 : ℤ))) ((3 : ℤ)))) := by
  recon_rule_step [obl_rule_13 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a truncated quotient of values not negative the Euclidean one" [Int.tdiv_eq_ediv, Int.tmod_eq_emod: 0 ≤ a → 0 ≤ b → a.tdiv b = a / b ∧ a.tmod b = a % b] -/
private lemma rule_step_8 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((Int.tmod ((j_0 * (2 : ℤ))) ((3 : ℤ))) = ((j_0 * (2 : ℤ)) % (3 : ℤ))) := by
  recon_rule_step [obl_rule_14 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_9 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)) = (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) := by
  recon_rule_step [obl_rule_15 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) % (4294967296 : ℤ)) = (((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ)))) := by
  recon_rule_step [obl_rule_16 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_11 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (4294967296 : ℤ)) = ((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)))) := by
  recon_rule_step [obl_rule_17 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_12 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (2 : ℤ)) % (4294967296 : ℤ)) = (((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (2 : ℤ))) := by
  recon_rule_step [obl_rule_18 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_13 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (1 : ℤ)) % (4294967296 : ℤ)) = ((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (1 : ℤ))) := by
  recon_rule_step [obl_rule_19 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a condition of a few bits, its algebraic normal form" [Nat.eq_of_testBit_eq / decide: a boolean function of finitely many bits its truth table's, one ANF o] -/
private lemma rule_step_14 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then ((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (1 : ℤ)) else (((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ)))) = (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then ((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (1 : ℤ)) else (((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))))) := by
  recon_rule_step

/-- CondRule (kernel): "a choice of two integers apart by a constant, a term of the index space, or a stride on a bit: the second plus the choice of the difference, or the bit times it" [apply_ite, add_zero, add_sub_cancel: (c ? a : b) = b + (c ? a - b : 0); c ∈ {0, 1} → (c ? a : b) = b] -/
private lemma rule_step_15 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then ((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (1 : ℤ)) else (((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ)))) = ((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ)))) := by
  recon_rule_step

/-- CondRule (kernel): "a choice of two integers apart by a constant, a term of the index space, or a stride on a bit: the second plus the choice of the difference, or the bit times it" [apply_ite, add_zero, add_sub_cancel: (c ? a : b) = b + (c ? a - b : 0); c ∈ {0, 1} → (c ? a : b) = b] -/
private lemma rule_step_16 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (2 : ℤ)) else ((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ)))) = (((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) else (0 : ℤ)))) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_17 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((Int.tmod ((toSigned .w64 ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) else (0 : ℤ)))))) ((6 : ℤ))) % (18446744073709551616 : ℤ)) = (Int.tmod ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) else (0 : ℤ)))) ((6 : ℤ)))) := by
  recon_rule_step [obl_rule_20 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a truncated quotient of values not negative the Euclidean one" [Int.tdiv_eq_ediv, Int.tmod_eq_emod: 0 ≤ a → 0 ≤ b → a.tdiv b = a / b ∧ a.tmod b = a % b] -/
private lemma rule_step_18 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((Int.tmod ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) else (0 : ℤ)))) ((6 : ℤ))) = ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) else (0 : ℤ))) % (6 : ℤ))) := by
  recon_rule_step [obl_rule_21 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_19 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((j_0 * (4 : ℤ)) % (18446744073709551616 : ℤ)) = (j_0 * (4 : ℤ))) := by
  recon_rule_step [obl_rule_22 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_20 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((e_input_a [((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ)))) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))), ((((((((j_0 * (2 : ℤ)) + (iter_0 * (2 : ℤ))) + ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) else (0 : ℤ))) % (6 : ℤ))) % (6 : ℤ)) + (j_0 * (4 : ℤ))) % (64 : ℤ)) * (64 : ℤ)) + ((j_1) % (64 : ℤ)))]) = (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)))), ((((((((j_1) % (2 : ℤ)) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (((((((j_0 * (2 : ℤ)) + (iter_0 * (2 : ℤ))) + ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) else (0 : ℤ))) % (6 : ℤ))) % (6 : ℤ)) + (j_0 * (4 : ℤ))) % (64 : ℤ)) * (64 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_21 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) = ((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_23 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_22 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((Int.tmod ((toSigned .w64 (((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ)))))) ((6 : ℤ))) % (18446744073709551616 : ℤ)) = (Int.tmod (((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) ((6 : ℤ)))) := by
  recon_rule_step [obl_rule_24 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a truncated quotient of values not negative the Euclidean one" [Int.tdiv_eq_ediv, Int.tmod_eq_emod: 0 ≤ a → 0 ≤ b → a.tdiv b = a / b ∧ a.tmod b = a % b] -/
private lemma rule_step_23 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((Int.tmod (((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) ((6 : ℤ))) = (((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ))) := by
  recon_rule_step [obl_rule_25 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_24 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) % (4294967296 : ℤ)) = ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ))) := by
  recon_rule_step [obl_rule_26 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_25 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) := by
  recon_rule_step [obl_rule_27 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_26 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) % (4294967296 : ℤ)) = (((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ)))) := by
  recon_rule_step [obl_rule_28 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_27 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) := by
  recon_rule_step [obl_rule_29 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_28 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) % (4294967296 : ℤ)) = ((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ)))) := by
  recon_rule_step [obl_rule_30 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_29 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) := by
  recon_rule_step [obl_rule_31 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_30 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) % (4294967296 : ℤ)) = (((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ)))) := by
  recon_rule_step [obl_rule_32 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_31 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((j_1) % (8 : ℤ)) * (2 : ℤ)) % (4294967296 : ℤ)) = (((j_1) % (8 : ℤ)) * (2 : ℤ))) := by
  recon_rule_step [obl_rule_33 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_32 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) % (4294967296 : ℤ)) = ((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ)))) := by
  recon_rule_step [obl_rule_34 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_33 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_35 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_34 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_36 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_35 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = (((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_37 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_36 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_38 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_37 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_39 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_38 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (((((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = ((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (((((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ)))) := by
  recon_rule_step [obl_rule_40 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_39 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_41 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_40 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) := by
  recon_rule_step [obl_rule_42 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_41 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (((((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) % (4294967296 : ℤ)) = (((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (((((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ)))) := by
  recon_rule_step [obl_rule_43 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_42 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (((((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) + (32768 : ℤ)) % (4294967296 : ℤ)) = ((((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + (((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (((((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) + (32768 : ℤ))) := by
  recon_rule_step [obl_rule_44 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_43 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((iter_0 * (16 : ℤ)) % (18446744073709551616 : ℤ)) = (iter_0 * (16 : ℤ))) := by
  recon_rule_step [obl_rule_45 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_44 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((j_0 + (iter_0 * (16 : ℤ))) % (18446744073709551616 : ℤ)) = (j_0 + (iter_0 * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_46 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_45 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((tid) % (4 : ℤ)) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (4 : ℤ)) * (2 : ℤ))) := by
  recon_rule_step [obl_rule_47 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_46 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (4 : ℤ)) * (2 : ℤ)) + (56 : ℤ))) := by
  recon_rule_step [obl_rule_48 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_47 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((tid) % (4 : ℤ)) * (2 : ℤ)) + (56 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) = (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) := by
  recon_rule_step [obl_rule_49 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_48 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((e_input_b [((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), ((((((((j_0 * (2 : ℤ)) + (iter_0 * (2 : ℤ))) + ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) else (0 : ℤ))) % (6 : ℤ))) % (6 : ℤ)) + (j_0 * (4 : ℤ))) % (64 : ℤ)) * (64 : ℤ)) + ((j_1) % (64 : ℤ)))]) = (e_input_b [(((((copy_700000_0) % (2 : ℤ)) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + (56 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), ((((((((j_1) % (2 : ℤ)) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (((((((j_0 * (2 : ℤ)) + (iter_0 * (2 : ℤ))) + ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) + (if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) then (1 : ℤ) else (0 : ℤ))) else (0 : ℤ))) % (6 : ℤ))) % (6 : ℤ)) + (j_0 * (4 : ℤ))) % (64 : ℤ)) * (64 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_49 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((tid) % (4 : ℤ)) * (256 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (4 : ℤ)) * (256 : ℤ))) := by
  recon_rule_step [obl_rule_50 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_50 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) % (4294967296 : ℤ)) = (((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ)))) := by
  recon_rule_step [obl_rule_51 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_51 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) % (4294967296 : ℤ)) = ((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ)))) := by
  recon_rule_step [obl_rule_52 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_52 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((copy_700000_0) % (2 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) = (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) := by
  recon_rule_step [obl_rule_53 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_53 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) % (4294967296 : ℤ)) = (((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ)))) := by
  recon_rule_step [obl_rule_54 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_54 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)) = ((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) := by
  recon_rule_step [obl_rule_55 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_55 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)) = (((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_56 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_56 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) + (((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) + (((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_57 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_57 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((tid) % (512 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (((tid) % (512 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_58 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_58 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((tid) % (512 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) % (512 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_59 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_59 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) + (((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((((((tid) % (512 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) + (((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((((((tid) % (512 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ)))) := by
  recon_rule_step [obl_rule_60 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_60 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_61 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_61 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) := by
  recon_rule_step [obl_rule_62 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_62 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) + (((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((((((tid) % (512 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) % (4294967296 : ℤ)) = ((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) + (((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((((((tid) % (512 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ)))) := by
  recon_rule_step [obl_rule_63 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_63 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    (((((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) + (((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((((((tid) % (512 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) + (138240 : ℤ)) % (4294967296 : ℤ)) = (((((((((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ)) + (((tid) % (4 : ℤ)) * (256 : ℤ))) + (((j_1) % (8 : ℤ)) * (2 : ℤ))) + (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) + (((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + ((copy_700000_0) % (4 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((((((tid) % (512 : ℤ)) + (((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ)) + (((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (64 : ℤ))) + (138240 : ℤ))) := by
  recon_rule_step [obl_rule_64 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_64 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_65 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_65 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_66 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_66 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_67 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_67 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_68 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_68 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_69 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_69 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_70 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_70 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_71 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_71 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_72 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_73 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_72 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_74 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ)))) := by
  recon_rule_step [obl_rule_73 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a choice of integers on a few values, the affine form of its table" [a function on finitely many values equal to an affine form at each: that form (the oracle's equality] -/
private lemma rule_step_75 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0)) else (0 : ℤ)) = ((2 : ℤ) * (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_74 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_76 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    (((((j_0 * (2 : ℤ)) + (iter_0 * (2 : ℤ))) + (((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0)) + ((2 : ℤ) * (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))))) % (6 : ℤ)) = (((((j_0 * (2 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0)) + ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (6 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_77 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((j_0 * (2 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0)) + ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (6 : ℤ)) = (((((if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) + (j_0 * (2 : ℤ))) % (6 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_78 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) + (j_0 * (2 : ℤ))) % (6 : ℤ)) = (((((((j_0 * (2 : ℤ)) % (3 : ℤ)) + (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + j_0) % (3 : ℤ)) * (2 : ℤ)) + (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0))) := by
  recon_rule_step

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_79 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((((((j_0 * (2 : ℤ)) % (3 : ℤ)) + (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + j_0) % (3 : ℤ)) * (2 : ℤ)) + (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0)) + (j_0 * (4 : ℤ))) % (64 : ℤ)) = (((((((((j_0 * (2 : ℤ)) % (3 : ℤ)) + (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + j_0) % (3 : ℤ)) + (j_0 * (2 : ℤ))) % (32 : ℤ)) * (2 : ℤ)) + (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0))) := by
  recon_rule_step

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_80 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((e_input_a [(((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ)))), ((((((((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((j_1) % (2 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((((((j_0 * (2 : ℤ)) % (3 : ℤ)) + (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + j_0) % (3 : ℤ)) + (j_0 * (2 : ℤ))) % (32 : ℤ)) * (2 : ℤ)) + (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0)) * (64 : ℤ)))]) = (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)))), ((((((((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((j_1) % (2 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((((((j_0 * (2 : ℤ)) % (3 : ℤ)) + (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + j_0) % (3 : ℤ)) + (j_0 * (2 : ℤ))) % (32 : ℤ)) * (2 : ℤ)) + (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0)) * (64 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_81 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) = ((((((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ)) + ((iter_0 * (4 : ℤ)) % (6 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_82 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    (((((((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ)) + ((iter_0 * (4 : ℤ)) % (6 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) = ((((((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ)) + (iter_0 * (4 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_83 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_84 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) % (18446744073709551616 : ℤ)) = ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (1024 : ℤ))) := by
  recon_rule_step [obl_rule_75 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_85 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) := by
  recon_rule_step [obl_rule_76 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_86 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_77 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_87 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (2048 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (2048 : ℤ))) := by
  recon_rule_step [obl_rule_78 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_88 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) = (((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_79 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_89 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) = (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_80 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_90 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_81 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_91 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((((tid) % (4 : ℤ)) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (4 : ℤ)) * (2 : ℤ))) := by
  recon_rule_step [obl_rule_82 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_92 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (4 : ℤ)) * (2 : ℤ)) + (56 : ℤ))) := by
  recon_rule_step [obl_rule_83 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_93 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((((((tid) % (4 : ℤ)) * (2 : ℤ)) + (56 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) = (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) := by
  recon_rule_step [obl_rule_84 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a choice of integers on a few values, the affine form of its table" [a function on finitely many values equal to an affine form at each: that form (the oracle's equality] -/
private lemma rule_step_94 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    ((if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0)) else (0 : ℤ)) = ((2 : ℤ) * (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_85 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_95 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((((j_0 * (2 : ℤ)) + (iter_0 * (2 : ℤ))) + (((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0)) + ((2 : ℤ) * (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))))) % (6 : ℤ)) = (((((j_0 * (2 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0)) + ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (6 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_96 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    ((((((j_0 * (2 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0)) + ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (6 : ℤ)) = (((((if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) + (j_0 * (2 : ℤ))) % (6 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_97 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    ((((((if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) + (j_0 * (2 : ℤ))) % (6 : ℤ)) = (((((((j_0 * (2 : ℤ)) % (3 : ℤ)) + (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + j_0) % (3 : ℤ)) * (2 : ℤ)) + (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0))) := by
  recon_rule_step

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_98 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    ((((((((((j_0 * (2 : ℤ)) % (3 : ℤ)) + (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + j_0) % (3 : ℤ)) * (2 : ℤ)) + (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0)) + (j_0 * (4 : ℤ))) % (64 : ℤ)) = (((((((((j_0 * (2 : ℤ)) % (3 : ℤ)) + (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + j_0) % (3 : ℤ)) + (j_0 * (2 : ℤ))) % (32 : ℤ)) * (2 : ℤ)) + (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0))) := by
  recon_rule_step

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_99 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    ((e_input_b [((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), ((((((((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((j_1) % (2 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((((((j_0 * (2 : ℤ)) % (3 : ℤ)) + (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + j_0) % (3 : ℤ)) + (j_0 * (2 : ℤ))) % (32 : ℤ)) * (2 : ℤ)) + (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0)) * (64 : ℤ)))]) = (e_input_b [(((((copy_700000_0) % (2 : ℤ)) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + (56 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), ((((((((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((j_1) % (2 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((((((j_0 * (2 : ℤ)) % (3 : ℤ)) + (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + j_0) % (3 : ℤ)) + (j_0 * (2 : ℤ))) % (32 : ℤ)) * (2 : ℤ)) + (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0)) * (64 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_100 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) = ((((((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ)) + ((iter_0 * (4 : ℤ)) % (6 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_101 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((((((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ)) + ((iter_0 * (4 : ℤ)) % (6 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) = ((((((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ)) + (iter_0 * (4 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_102 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((((tid) % (4 : ℤ)) * (256 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (4 : ℤ)) * (256 : ℤ))) := by
  recon_rule_step [obl_rule_86 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_103 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((((copy_700000_0) % (2 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) = (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) := by
  recon_rule_step [obl_rule_87 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_104 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((copy_700000_0) % (4 : ℤ)) = copy_700000_0) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_105 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((tid) % (512 : ℤ)) = tid) := by
  recon_rule_step [obl_rule_88 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_106 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ¬ ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ)) = (((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_89 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_107 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((j_0 * (2 : ℤ)) % (3 : ℤ)) + (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + j_0) % (3 : ℤ)) = ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) % (3 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_108 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    (((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) % (3 : ℤ)) = (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_109 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) + (j_0 * (2 : ℤ))) % (32 : ℤ)) = ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) + (j_0 * (2 : ℤ)))) := by
  recon_rule_step

/-- CondRule (kernel): "a choice of integers on a few values, the affine form of its table" [a function on finitely many values equal to an affine form at each: that form (the oracle's equality] -/
private lemma rule_step_110 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    (((if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0) * (64 : ℤ)) = ((64 : ℤ) * (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)))) := by
  recon_rule_step [obl_rule_90 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a sum of a value's digits of a mixed radix, the value" [Check.chainDigits_value: 0 ≤ v → Σ digits(v) · places = v] -/
private lemma rule_step_111 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((((((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((j_1) % (2 : ℤ))) + (((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) + (j_0 * (2 : ℤ))) * (128 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((64 : ℤ) * (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)))) = ((j_0 * (256 : ℤ)) + j_1)) := by
  recon_rule_step [obl_rule_91 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_112 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((e_input_a [(((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ)))), ((j_0 * (256 : ℤ)) + j_1)]) = (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)))), (j_1 + (j_0 * (256 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_113 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    ((((((j_0 * (2 : ℤ)) % (3 : ℤ)) + (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + j_0) % (3 : ℤ)) = ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) % (3 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_114 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) % (3 : ℤ)) = (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_115 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    ((((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) + (j_0 * (2 : ℤ))) % (32 : ℤ)) = ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) + (j_0 * (2 : ℤ)))) := by
  recon_rule_step

/-- CondRule (kernel): "a choice of integers on a few values, the affine form of its table" [a function on finitely many values equal to an affine form at each: that form (the oracle's equality] -/
private lemma rule_step_116 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0) * (64 : ℤ)) = ((64 : ℤ) * (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)))) := by
  recon_rule_step [obl_rule_92 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a sum of a value's digits of a mixed radix, the value" [Check.chainDigits_value: 0 ≤ v → Σ digits(v) · places = v] -/
private lemma rule_step_117 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    ((((((((((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((j_1) % (2 : ℤ))) + (((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) + (j_0 * (2 : ℤ))) * (128 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((64 : ℤ) * (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)))) = ((j_0 * (256 : ℤ)) + j_1)) := by
  recon_rule_step [obl_rule_93 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_118 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (256 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    ((e_input_b [((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), ((j_0 * (256 : ℤ)) + j_1)]) = (e_input_b [(((((copy_700000_0) % (2 : ℤ)) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + (56 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), (j_1 + (j_0 * (256 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_119 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_120 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_94 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_121 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_95 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_122 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_96 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_123 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_97 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_124 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_98 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_125 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_99 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_126 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_100 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_127 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_128 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_101 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_129 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ)))) := by
  recon_rule_step [obl_rule_102 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_130 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((e_input_a [(((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ)))), j_0]) = (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)))), j_0])) := by
  recon_rule_step

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_131 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_132 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (1024 : ℤ)) % (18446744073709551616 : ℤ)) = ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (1024 : ℤ))) := by
  recon_rule_step [obl_rule_103 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_133 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) := by
  recon_rule_step [obl_rule_104 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_134 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_105 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_135 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (2048 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (2048 : ℤ))) := by
  recon_rule_step [obl_rule_106 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_136 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) = (((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_107 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_137 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) = (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_108 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_138 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M))) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_109 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_139 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((tid) % (4 : ℤ)) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (4 : ℤ)) * (2 : ℤ))) := by
  recon_rule_step [obl_rule_110 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_140 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (4 : ℤ)) * (2 : ℤ)) + (56 : ℤ))) := by
  recon_rule_step [obl_rule_111 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_141 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((((tid) % (4 : ℤ)) * (2 : ℤ)) + (56 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) = (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) := by
  recon_rule_step [obl_rule_112 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_142 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((((tid) % (4 : ℤ)) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (4 : ℤ)) * (2 : ℤ))) := by
  recon_rule_step [obl_rule_113 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_143 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (4 : ℤ)) * (2 : ℤ)) + (56 : ℤ))) := by
  recon_rule_step [obl_rule_114 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_144 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((((((tid) % (4 : ℤ)) * (2 : ℤ)) + (56 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) = (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) := by
  recon_rule_step [obl_rule_115 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_145 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    ((e_input_b [((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), j_0]) = (e_input_b [(((((copy_700000_0) % (2 : ℤ)) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + (56 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), j_0])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_146 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((((tid) % (4 : ℤ)) * (256 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (4 : ℤ)) * (256 : ℤ))) := by
  recon_rule_step [obl_rule_116 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_147 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((((copy_700000_0) % (2 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) = (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) := by
  recon_rule_step [obl_rule_117 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_148 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((copy_700000_0) % (4 : ℤ)) = copy_700000_0) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_149 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    (((tid) % (512 : ℤ)) = tid) := by
  recon_rule_step [obl_rule_118 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_150 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) (hg_0 : ¬ ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) :
    ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ)) = (((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_119 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_151 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_120 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_152 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_121 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_153 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_122 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_154 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) := by
  recon_rule_step [obl_rule_123 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_155 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((e_input_a [(((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))), j_0]) = (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)))), j_0])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_156 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (1024 : ℤ))) := by
  recon_rule_step [obl_rule_124 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_157 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (128 : ℤ))) := by
  recon_rule_step [obl_rule_125 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_158 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (2048 : ℤ))) := by
  recon_rule_step [obl_rule_126 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_159 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((e_input_b [((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), j_0]) = (e_input_b [(((((copy_700000_0) % (2 : ℤ)) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + (56 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), j_0])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_160 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((tid) % (4 : ℤ)) * (256 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (4 : ℤ)) * (256 : ℤ))) := by
  recon_rule_step [obl_rule_127 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_161 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (((((copy_700000_0) % (2 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) = (((copy_700000_0) % (2 : ℤ)) * (128 : ℤ))) := by
  recon_rule_step [obl_rule_128 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_192 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) = (((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_158 H j_0 h_j_0_lo h_j_0_hi]

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((16 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ));
    let _s2 : ℤ := (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s3 : ℤ := ((((_s0 * (1024 : ℤ)) + ((_s1 % _s2) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)));
    let _s4 : ℤ := ((((Int.tmod ((toSigned .w64 (((iter_0 * (4 : ℤ)) % (4294967296 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ)) + (((Int.tmod ((toSigned .w64 (((j_0 * (2 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (4294967296 : ℤ));
    let _s5 : ℤ := ((((Int.tmod ((toSigned .w64 (((_s4 + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ)) % (4294967296 : ℤ));
    let _s6 : ℤ := (((_s1 / _s2) * (128 : ℤ)) + ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ)) % (18446744073709551616 : ℤ)));
    ((if (((0 : ℤ) ≤ _s3) ∧ (_s3 < e_sz_M)) then (e_input_a [_s3, (((((((((j_0 * (2 : ℤ)) % (18446744073709551616 : ℤ)) + (iter_0 * (2 : ℤ))) + ((Int.tmod ((toSigned .w64 ((if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s4 + (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (2 : ℤ)) % (4294967296 : ℤ)) else (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then ((_s4 + (1 : ℤ)) % (4294967296 : ℤ)) else _s4))))) ((6 : ℤ))) % (18446744073709551616 : ℤ))) % (6 : ℤ)) + ((j_0 * (4 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) * (64 : ℤ)) + ((j_1) % (64 : ℤ)))]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if (_s6 < (4096 : ℤ)) then (e_input_b [_s6, (((((((((j_0 * (2 : ℤ)) % (18446744073709551616 : ℤ)) + (iter_0 * (2 : ℤ))) + ((Int.tmod ((toSigned .w64 ((if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s4 + (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (2 : ℤ)) % (4294967296 : ℤ)) else (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then ((_s4 + (1 : ℤ)) % (4294967296 : ℤ)) else _s4))))) ((6 : ℤ))) % (18446744073709551616 : ℤ))) % (6 : ℤ)) + ((j_0 * (4 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) * (64 : ℤ)) + ((j_1) % (64 : ℤ)))]) else (decodeBits ((buf_1_16 ((0 : ℤ)))))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((16 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := (_s0 * (1024 : ℤ));
    let _s2 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ));
    let _s3 : ℤ := (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s4 : ℤ := ((_s2 % _s3) * (128 : ℤ));
    let _s5 : ℤ := (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ));
    let _s6 : ℤ := (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ));
    let _s7 : ℤ := (((_s1 + _s4) + _s5) + _s6);
    let _s8 : ℤ := ((((Int.tmod ((toSigned .w64 (((iter_0 * (4 : ℤ)) % (4294967296 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ)) + (((Int.tmod ((toSigned .w64 (((j_0 * (2 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (4294967296 : ℤ));
    let _s9 : ℤ := ((((Int.tmod ((toSigned .w64 (((_s8 + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ)) % (4294967296 : ℤ));
    let _s10 : ℤ := ((_s2 / _s3) * (128 : ℤ));
    let _s11 : ℤ := ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ));
    ((if (((0 : ℤ) ≤ _s7) ∧ (_s7 < e_sz_M)) then (e_input_a [(((_s1 + _s6) + _s4) + _s5), (((((((((j_0 * (2 : ℤ)) % (18446744073709551616 : ℤ)) + (iter_0 * (2 : ℤ))) + ((Int.tmod ((toSigned .w64 ((if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s8 + (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (2 : ℤ)) % (4294967296 : ℤ)) else (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then ((_s8 + (1 : ℤ)) % (4294967296 : ℤ)) else _s8))))) ((6 : ℤ))) % (18446744073709551616 : ℤ))) % (6 : ℤ)) + ((j_0 * (4 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) * (64 : ℤ)) + ((j_1) % (64 : ℤ)))]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if ((_s10 + _s11) < (4096 : ℤ)) then (e_input_b [(_s11 + _s10), (((((((((j_0 * (2 : ℤ)) % (18446744073709551616 : ℤ)) + (iter_0 * (2 : ℤ))) + ((Int.tmod ((toSigned .w64 ((if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s8 + (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (2 : ℤ)) % (4294967296 : ℤ)) else (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then ((_s8 + (1 : ℤ)) % (4294967296 : ℤ)) else _s8))))) ((6 : ℤ))) % (18446744073709551616 : ℤ))) % (6 : ℤ)) + ((j_0 * (4 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) * (64 : ℤ)) + ((j_1) % (64 : ℤ)))]) else (decodeBits ((buf_1_16 ((0 : ℤ)))))))))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((16 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := (_s0 * (1024 : ℤ));
    let _s2 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ));
    let _s3 : ℤ := (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s4 : ℤ := ((_s2 % _s3) * (128 : ℤ));
    let _s5 : ℤ := (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ));
    let _s6 : ℤ := (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ));
    let _s7 : ℤ := (((_s1 + _s4) + _s5) + _s6);
    let _s8 : ℤ := ((((Int.tmod ((toSigned .w64 (((iter_0 * (4 : ℤ)) % (4294967296 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ)) + (((Int.tmod ((toSigned .w64 (((j_0 * (2 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (4294967296 : ℤ));
    let _s9 : ℤ := ((((Int.tmod ((toSigned .w64 (((_s8 + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ)) % (4294967296 : ℤ));
    let _s10 : ℤ := ((_s2 / _s3) * (128 : ℤ));
    let _s11 : ℤ := ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ));
    ((if (((0 : ℤ) ≤ _s7) ∧ (_s7 < e_sz_M)) then (e_input_a [(((_s1 + _s6) + _s4) + _s5), (((((((((j_0 * (2 : ℤ)) % (18446744073709551616 : ℤ)) + (iter_0 * (2 : ℤ))) + ((Int.tmod ((toSigned .w64 ((if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s8 + (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (2 : ℤ)) % (4294967296 : ℤ)) else (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then ((_s8 + (1 : ℤ)) % (4294967296 : ℤ)) else _s8))))) ((6 : ℤ))) % (18446744073709551616 : ℤ))) % (6 : ℤ)) + ((j_0 * (4 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) * (64 : ℤ)) + ((j_1) % (64 : ℤ)))]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if ((_s10 + _s11) < (4096 : ℤ)) then (e_input_b [(_s11 + _s10), (((((((((j_0 * (2 : ℤ)) % (18446744073709551616 : ℤ)) + (iter_0 * (2 : ℤ))) + ((Int.tmod ((toSigned .w64 ((if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s8 + (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (2 : ℤ)) % (4294967296 : ℤ)) else (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then ((_s8 + (1 : ℤ)) % (4294967296 : ℤ)) else _s8))))) ((6 : ℤ))) % (18446744073709551616 : ℤ))) % (6 : ℤ)) + ((j_0 * (4 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) * (64 : ℤ)) + ((j_1) % (64 : ℤ)))]) else (decodeBits ((buf_1_16 ((0 : ℤ)))))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((16 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ));
    let _s2 : ℤ := (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s3 : ℤ := ((((_s0 * (1024 : ℤ)) + ((_s1 % _s2) * (128 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))));
    let _p4 : Prop := (¬ ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) → False);
    let _s5 : ℤ := ((((((j_0 * (2 : ℤ)) + (iter_0 * (2 : ℤ))) + ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (@ite _ (((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ))) (Classical.propDecidable _) ((1 : ℤ)) ((0 : ℤ)))) + (@ite _ (((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1)) (Classical.propDecidable _) ((((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (@ite _ (((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ))) (Classical.propDecidable _) ((1 : ℤ)) ((0 : ℤ))))) ((0 : ℤ)))) % (6 : ℤ))) % (6 : ℤ)) + (j_0 * (4 : ℤ))) % (64 : ℤ));
    let _s6 : ℤ := (((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ));
    ((@ite _ ((((0 : ℤ) ≤ _s3) ∧ (_s3 < e_sz_M))) (Classical.propDecidable _) ((e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((_s0 * (1024 : ℤ)) + ((_s1 % _s2) * (128 : ℤ)))), ((((((((j_1) % (2 : ℤ)) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (_s5 * (64 : ℤ)))])) ((decodeBits ((buf_0_16 ((0 : ℤ))))))) * (@ite _ (((((_s1 / _s2) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) (Classical.propDecidable _) ((e_input_b [(((((copy_700000_0) % (2 : ℤ)) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + (56 : ℤ)) + ((_s1 / _s2) * (128 : ℤ))), ((((((((j_1) % (2 : ℤ)) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (_s5 * (64 : ℤ)))])) ((decodeBits ((buf_1_16 ((0 : ℤ))))))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H, rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H, rule_step_8 H, rule_step_9 H, rule_step_10 H, rule_step_11 H, rule_step_12 H, rule_step_13 H, rule_step_14 H, rule_step_15 H, rule_step_16 H, rule_step_17 H, rule_step_18 H, rule_step_19 H, rule_step_20 H, rule_step_21 H, rule_step_22 H, rule_step_23 H, rule_step_24 H, rule_step_25 H, rule_step_26 H, rule_step_27 H, rule_step_28 H, rule_step_29 H, rule_step_30 H, rule_step_31 H, rule_step_32 H, rule_step_33 H, rule_step_34 H, rule_step_35 H, rule_step_36 H, rule_step_37 H, rule_step_38 H, rule_step_39 H, rule_step_40 H, rule_step_41 H, rule_step_42 H, rule_step_43 H, rule_step_44 H, rule_step_45 H, rule_step_46 H, rule_step_47 H, rule_step_48 H, rule_step_49 H, rule_step_50 H, rule_step_51 H, rule_step_52 H, rule_step_53 H, rule_step_54 H, rule_step_55 H, rule_step_56 H, rule_step_57 H, rule_step_58 H, rule_step_59 H, rule_step_60 H, rule_step_61 H, rule_step_62 H, rule_step_63 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((16 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ));
    let _s2 : ℤ := (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s3 : ℤ := ((((_s0 * (1024 : ℤ)) + ((_s1 % _s2) * (128 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))));
    let _p4 : Prop := (¬ ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ)) → False);
    let _s5 : ℤ := ((((((j_0 * (2 : ℤ)) + (iter_0 * (2 : ℤ))) + ((((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (@ite _ (((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ))) (Classical.propDecidable _) ((1 : ℤ)) ((0 : ℤ)))) + (@ite _ (((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1)) (Classical.propDecidable _) ((((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (@ite _ (((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ))) (Classical.propDecidable _) ((1 : ℤ)) ((0 : ℤ))))) ((0 : ℤ)))) % (6 : ℤ))) % (6 : ℤ)) + (j_0 * (4 : ℤ))) % (64 : ℤ));
    let _s6 : ℤ := (((((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ));
    ((@ite _ ((((0 : ℤ) ≤ _s3) ∧ (_s3 < e_sz_M))) (Classical.propDecidable _) ((e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((_s0 * (1024 : ℤ)) + ((_s1 % _s2) * (128 : ℤ)))), ((((((((j_1) % (2 : ℤ)) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (_s5 * (64 : ℤ)))])) ((decodeBits ((buf_0_16 ((0 : ℤ))))))) * (@ite _ (((((_s1 / _s2) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ))) (Classical.propDecidable _) ((e_input_b [(((((copy_700000_0) % (2 : ℤ)) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + (56 : ℤ)) + ((_s1 / _s2) * (128 : ℤ))), ((((((((j_1) % (2 : ℤ)) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (_s5 * (64 : ℤ)))])) ((decodeBits ((buf_1_16 ((0 : ℤ))))))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((16 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ));
    let _s2 : ℤ := (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s3 : ℤ := ((_s0 * (1024 : ℤ)) + ((_s1 % _s2) * (128 : ℤ)));
    let _s4 : ℤ := (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ));
    let _s5 : ℤ := (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ));
    let _s6 : ℤ := ((_s3 + _s4) + _s5);
    let _s7 : ℤ := (((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ)));
    let _p8 : Prop := ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ));
    let _s9 : ℤ := (((_s7 + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ));
    let _s10 : ℤ := ((_s1 / _s2) * (128 : ℤ));
    let _s11 : ℤ := ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ));
    ((@ite _ ((((0 : ℤ) ≤ _s6) ∧ (_s6 < e_sz_M))) (Classical.propDecidable _) ((e_input_a [(_s3 + ((_s5 + _s4) % (18446744073709551616 : ℤ))), ((((((((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((j_1) % (2 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (((((((j_0 * (2 : ℤ)) + (iter_0 * (2 : ℤ))) + ((_s7 + (@ite _ (_p8) (Classical.propDecidable _) ((1 : ℤ)) (0))) + (@ite _ (((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1)) (Classical.propDecidable _) ((((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (@ite _ (_p8) (Classical.propDecidable _) ((1 : ℤ)) (0)))) ((0 : ℤ))))) % (6 : ℤ)) + (j_0 * (4 : ℤ))) % (64 : ℤ)) * (64 : ℤ)))])) ((decodeBits ((buf_0_16 ((0 : ℤ))))))) * (@ite _ (((_s10 + _s11) < (4096 : ℤ))) (Classical.propDecidable _) ((e_input_b [(_s11 + _s10), ((((((((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((j_1) % (2 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (((((((j_0 * (2 : ℤ)) + (iter_0 * (2 : ℤ))) + ((_s7 + (@ite _ (_p8) (Classical.propDecidable _) ((1 : ℤ)) (0))) + (@ite _ (((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1)) (Classical.propDecidable _) ((((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (@ite _ (_p8) (Classical.propDecidable _) ((1 : ℤ)) (0)))) ((0 : ℤ))))) % (6 : ℤ)) + (j_0 * (4 : ℤ))) % (64 : ℤ)) * (64 : ℤ)))])) ((decodeBits ((buf_1_16 ((0 : ℤ))))))))))) := by
  recon_stage_normal

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((16 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ));
    let _s2 : ℤ := (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s3 : ℤ := ((_s0 * (1024 : ℤ)) + ((_s1 % _s2) * (128 : ℤ)));
    let _s4 : ℤ := (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ));
    let _s5 : ℤ := (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ));
    let _s6 : ℤ := ((_s3 + _s4) + _s5);
    let _s7 : ℤ := (((iter_0 * (4 : ℤ)) % (6 : ℤ)) + (((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ)));
    let _p8 : Prop := ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ));
    let _s9 : ℤ := (((_s7 + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ));
    let _s10 : ℤ := ((_s1 / _s2) * (128 : ℤ));
    let _s11 : ℤ := ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ));
    ((@ite _ ((((0 : ℤ) ≤ _s6) ∧ (_s6 < e_sz_M))) (Classical.propDecidable _) ((e_input_a [(_s3 + ((_s5 + _s4) % (18446744073709551616 : ℤ))), ((((((((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((j_1) % (2 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (((((((j_0 * (2 : ℤ)) + (iter_0 * (2 : ℤ))) + ((_s7 + (@ite _ (_p8) (Classical.propDecidable _) ((1 : ℤ)) (0))) + (@ite _ (((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1)) (Classical.propDecidable _) ((((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (@ite _ (_p8) (Classical.propDecidable _) ((1 : ℤ)) (0)))) ((0 : ℤ))))) % (6 : ℤ)) + (j_0 * (4 : ℤ))) % (64 : ℤ)) * (64 : ℤ)))])) ((decodeBits ((buf_0_16 ((0 : ℤ))))))) * (@ite _ (((_s10 + _s11) < (4096 : ℤ))) (Classical.propDecidable _) ((e_input_b [(_s11 + _s10), ((((((((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((j_1) % (2 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (((((((j_0 * (2 : ℤ)) + (iter_0 * (2 : ℤ))) + ((_s7 + (@ite _ (_p8) (Classical.propDecidable _) ((1 : ℤ)) (0))) + (@ite _ (((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1)) (Classical.propDecidable _) ((((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) + (2 : ℤ)) - (@ite _ (_p8) (Classical.propDecidable _) ((1 : ℤ)) (0)))) ((0 : ℤ))))) % (6 : ℤ)) + (j_0 * (4 : ℤ))) % (64 : ℤ)) * (64 : ℤ)))])) ((decodeBits ((buf_1_16 ((0 : ℤ))))))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((16 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), ((if (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M)) then (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)))), ((((((((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((j_1) % (2 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((((((j_0 * (2 : ℤ)) % (3 : ℤ)) + (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + j_0) % (3 : ℤ)) + (j_0 * (2 : ℤ))) % (32 : ℤ)) * (2 : ℤ)) + (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0)) * (64 : ℤ)))]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ)) then (e_input_b [(((((copy_700000_0) % (2 : ℤ)) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + (56 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), ((((((((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((j_1) % (2 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((((((j_0 * (2 : ℤ)) % (3 : ℤ)) + (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + j_0) % (3 : ℤ)) + (j_0 * (2 : ℤ))) % (32 : ℤ)) * (2 : ℤ)) + (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0)) * (64 : ℤ)))]) else (decodeBits ((buf_1_16 ((0 : ℤ))))))))) := by
  recon_apply_rules [rule_step_64 H, rule_step_65 H, rule_step_66 H, rule_step_67 H, rule_step_68 H, rule_step_69 H, rule_step_70 H, rule_step_71 H, rule_step_72 H, rule_step_73 H, rule_step_74 H, rule_step_75 H, rule_step_76 H, rule_step_77 H, rule_step_78 H, rule_step_79 H, rule_step_80 H, rule_step_81 H, rule_step_82 H, rule_step_83 H, rule_step_84 H, rule_step_85 H, rule_step_86 H, rule_step_87 H, rule_step_88 H, rule_step_89 H, rule_step_90 H, rule_step_45 H, rule_step_46 H, rule_step_47 H, rule_step_91 H, rule_step_92 H, rule_step_93 H, rule_step_94 H, rule_step_95 H, rule_step_96 H, rule_step_97 H, rule_step_98 H, rule_step_99 H, rule_step_100 H, rule_step_101 H, rule_step_102 H, rule_step_103 H, rule_step_104 H, rule_step_105 H, rule_step_106 H]

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((16 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), ((if (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M)) then (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)))), ((((((((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((j_1) % (2 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((((((j_0 * (2 : ℤ)) % (3 : ℤ)) + (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + j_0) % (3 : ℤ)) + (j_0 * (2 : ℤ))) % (32 : ℤ)) * (2 : ℤ)) + (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0)) * (64 : ℤ)))]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ)) then (e_input_b [(((((copy_700000_0) % (2 : ℤ)) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + (56 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), ((((((((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((j_1) % (2 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((((((j_0 * (2 : ℤ)) % (3 : ℤ)) + (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + j_0) % (3 : ℤ)) + (j_0 * (2 : ℤ))) % (32 : ℤ)) * (2 : ℤ)) + (if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0)) * (64 : ℤ)))]) else (decodeBits ((buf_1_16 ((0 : ℤ))))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((16 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ));
    let _s2 : ℤ := (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s3 : ℤ := ((_s0 * (1024 : ℤ)) + ((_s1 % _s2) * (128 : ℤ)));
    let _s4 : ℤ := (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ));
    let _s5 : ℤ := (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ));
    let _s6 : ℤ := ((_s3 + _s4) + _s5);
    let _s7 : ℤ := (((((((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ)) + (iter_0 * (4 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ));
    let _s8 : ℤ := ((_s1 / _s2) * (128 : ℤ));
    let _s9 : ℤ := ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ));
    ((if (((0 : ℤ) ≤ _s6) ∧ (_s6 < e_sz_M)) then (e_input_a [(_s3 + ((_s5 + _s4) % (18446744073709551616 : ℤ))), (((((((((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((j_1) % (2 : ℤ))) + ((((((((j_0 * (2 : ℤ)) % (3 : ℤ)) + (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + j_0) % (3 : ℤ)) + (j_0 * (2 : ℤ))) % (32 : ℤ)) * (128 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0) * (64 : ℤ)))]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if ((_s8 + _s9) < (4096 : ℤ)) then (e_input_b [(_s9 + _s8), (((((((((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((j_1) % (2 : ℤ))) + ((((((((j_0 * (2 : ℤ)) % (3 : ℤ)) + (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + j_0) % (3 : ℤ)) + (j_0 * (2 : ℤ))) % (32 : ℤ)) * (128 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0) * (64 : ℤ)))]) else (decodeBits ((buf_1_16 ((0 : ℤ)))))))))) := by
  recon_stage_normal

/-- Kernel stage 5: `norm.r0.a.rules1` -/
private lemma stage_k_5 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((16 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ));
    let _s2 : ℤ := (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s3 : ℤ := ((_s0 * (1024 : ℤ)) + ((_s1 % _s2) * (128 : ℤ)));
    let _s4 : ℤ := (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ));
    let _s5 : ℤ := (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ));
    let _s6 : ℤ := ((_s3 + _s4) + _s5);
    let _s7 : ℤ := (((((((j_0 * (2 : ℤ)) % (3 : ℤ)) * (2 : ℤ)) + (iter_0 * (4 : ℤ))) + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (6 : ℤ)) * (16384 : ℤ));
    let _s8 : ℤ := ((_s1 / _s2) * (128 : ℤ));
    let _s9 : ℤ := ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ));
    ((if (((0 : ℤ) ≤ _s6) ∧ (_s6 < e_sz_M)) then (e_input_a [(_s3 + ((_s5 + _s4) % (18446744073709551616 : ℤ))), (((((((((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((j_1) % (2 : ℤ))) + ((((((((j_0 * (2 : ℤ)) % (3 : ℤ)) + (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + j_0) % (3 : ℤ)) + (j_0 * (2 : ℤ))) % (32 : ℤ)) * (128 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0) * (64 : ℤ)))]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if ((_s8 + _s9) < (4096 : ℤ)) then (e_input_b [(_s9 + _s8), (((((((((((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((((((j_1) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) + ((((((j_1) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((j_1) % (2 : ℤ))) + ((((((((j_0 * (2 : ℤ)) % (3 : ℤ)) + (((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + j_0) % (3 : ℤ)) + (j_0 * (2 : ℤ))) % (32 : ℤ)) * (128 : ℤ))) + ((((((j_1) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((if (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (1 : ℤ) then (1 : ℤ) else 0) * (64 : ℤ)))]) else (decodeBits ((buf_1_16 ((0 : ℤ)))))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((16 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), ((if (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M)) then (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)))), (j_1 + (j_0 * (256 : ℤ)))]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ)) then (e_input_b [(((((copy_700000_0) % (2 : ℤ)) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + (56 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), (j_1 + (j_0 * (256 : ℤ)))]) else (decodeBits ((buf_1_16 ((0 : ℤ))))))))) := by
  recon_apply_rules [rule_step_64 H, rule_step_65 H, rule_step_66 H, rule_step_67 H, rule_step_68 H, rule_step_69 H, rule_step_70 H, rule_step_71 H, rule_step_72 H, rule_step_73 H, rule_step_74 H, rule_step_107 H, rule_step_108 H, rule_step_109 H, rule_step_110 H, rule_step_111 H, rule_step_112 H, rule_step_83 H, rule_step_84 H, rule_step_85 H, rule_step_86 H, rule_step_87 H, rule_step_88 H, rule_step_89 H, rule_step_90 H, rule_step_45 H, rule_step_46 H, rule_step_47 H, rule_step_91 H, rule_step_92 H, rule_step_93 H, rule_step_113 H, rule_step_114 H, rule_step_115 H, rule_step_116 H, rule_step_117 H, rule_step_118 H, rule_step_102 H, rule_step_103 H, rule_step_104 H, rule_step_105 H, rule_step_106 H]

/-- Kernel stage 6: `norm.r0.a.normal1` -/
private lemma stage_k_6 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((16 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), ((if (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M)) then (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)))), (j_1 + (j_0 * (256 : ℤ)))]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ)) then (e_input_b [(((((copy_700000_0) % (2 : ℤ)) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + (56 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), (j_1 + (j_0 * (256 : ℤ)))]) else (decodeBits ((buf_1_16 ((0 : ℤ))))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((if (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M)) then (e_input_a [(((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ))) < (4096 : ℤ)) then (e_input_b [(((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), j_0]) else (decodeBits ((buf_1_16 ((0 : ℤ)))))))) := by
  recon_stage_normal

/-- Kernel stage 7: `norm.r0.a.rules2` -/
private lemma stage_k_7 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((if (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M)) then (e_input_a [(((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ))) < (4096 : ℤ)) then (e_input_b [(((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), j_0]) else (decodeBits ((buf_1_16 ((0 : ℤ)))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((if (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M)) then (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)))), j_0]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ)) then (e_input_b [(((((copy_700000_0) % (2 : ℤ)) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + (56 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), j_0]) else (decodeBits ((buf_1_16 ((0 : ℤ)))))))) := by
  recon_apply_rules [rule_step_119 H, rule_step_120 H, rule_step_121 H, rule_step_122 H, rule_step_123 H, rule_step_124 H, rule_step_125 H, rule_step_126 H, rule_step_127 H, rule_step_128 H, rule_step_129 H, rule_step_130 H, rule_step_131 H, rule_step_132 H, rule_step_133 H, rule_step_134 H, rule_step_135 H, rule_step_136 H, rule_step_137 H, rule_step_138 H, rule_step_139 H, rule_step_140 H, rule_step_141 H, rule_step_142 H, rule_step_143 H, rule_step_144 H, rule_step_145 H, rule_step_146 H, rule_step_147 H, rule_step_148 H, rule_step_149 H, rule_step_150 H]

/-- Kernel stage 8: `norm.r0.a.normal2` -/
private lemma stage_k_8 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((if (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) < e_sz_M)) then (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)))), j_0]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ)) then (e_input_b [(((((copy_700000_0) % (2 : ℤ)) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + (56 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), j_0]) else (decodeBits ((buf_1_16 ((0 : ℤ)))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((if (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M)) then (e_input_a [(((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ))) < (4096 : ℤ)) then (e_input_b [(((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), j_0]) else (decodeBits ((buf_1_16 ((0 : ℤ)))))))) := by
  recon_stage_normal

/-- Kernel stage 9: `norm.r0.a.rules_cf` -/
private lemma stage_k_9 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((if (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M)) then (e_input_a [(((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ))) < (4096 : ℤ)) then (e_input_b [(((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), j_0]) else (decodeBits ((buf_1_16 ((0 : ℤ)))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((if (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ)))) < e_sz_M)) then (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)))), j_0]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ)) then (e_input_b [(((((copy_700000_0) % (2 : ℤ)) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + (56 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), j_0]) else (decodeBits ((buf_1_16 ((0 : ℤ)))))))) := by
  recon_apply_rules [rule_step_151 H, rule_step_152 H, rule_step_153 H, rule_step_154 H, rule_step_155 H, rule_step_156 H, rule_step_157 H, rule_step_158 H, rule_step_139 H, rule_step_140 H, rule_step_141 H, rule_step_159 H, rule_step_160 H, rule_step_161 H]

/-- Kernel stage 10: `norm.r0.a.normal_cf` -/
private lemma stage_k_10 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((if (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ)))) < e_sz_M)) then (e_input_a [((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) + ((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)))), j_0]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ))) < (4096 : ℤ)) then (e_input_b [(((((copy_700000_0) % (2 : ℤ)) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + (56 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), j_0]) else (decodeBits ((buf_1_16 ((0 : ℤ)))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((if (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M)) then (e_input_a [(((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ))) < (4096 : ℤ)) then (e_input_b [(((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), j_0]) else (decodeBits ((buf_1_16 ((0 : ℤ)))))))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((16 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ));
    let _s2 : ℤ := (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s3 : ℤ := ((((_s0 * (1024 : ℤ)) + ((_s1 % _s2) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)));
    let _s4 : ℤ := ((((Int.tmod ((toSigned .w64 (((iter_0 * (4 : ℤ)) % (4294967296 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ)) + (((Int.tmod ((toSigned .w64 (((j_0 * (2 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (4294967296 : ℤ));
    let _s5 : ℤ := ((((Int.tmod ((toSigned .w64 (((_s4 + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ)) % (4294967296 : ℤ));
    let _s6 : ℤ := (((_s1 / _s2) * (128 : ℤ)) + ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ)) % (18446744073709551616 : ℤ)));
    ((if (((0 : ℤ) ≤ _s3) ∧ (_s3 < e_sz_M)) then (e_input_a [_s3, (((((((((j_0 * (2 : ℤ)) % (18446744073709551616 : ℤ)) + (iter_0 * (2 : ℤ))) + ((Int.tmod ((toSigned .w64 ((if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s4 + (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (2 : ℤ)) % (4294967296 : ℤ)) else (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then ((_s4 + (1 : ℤ)) % (4294967296 : ℤ)) else _s4))))) ((6 : ℤ))) % (18446744073709551616 : ℤ))) % (6 : ℤ)) + ((j_0 * (4 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) * (64 : ℤ)) + ((j_1) % (64 : ℤ)))]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if (_s6 < (4096 : ℤ)) then (e_input_b [_s6, (((((((((j_0 * (2 : ℤ)) % (18446744073709551616 : ℤ)) + (iter_0 * (2 : ℤ))) + ((Int.tmod ((toSigned .w64 ((if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s4 + (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (2 : ℤ)) % (4294967296 : ℤ)) else (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then ((_s4 + (1 : ℤ)) % (4294967296 : ℤ)) else _s4))))) ((6 : ℤ))) % (18446744073709551616 : ℤ))) % (6 : ℤ)) + ((j_0 * (4 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) * (64 : ℤ)) + ((j_1) % (64 : ℤ)))]) else (decodeBits ((buf_1_16 ((0 : ℤ)))))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((if (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M)) then (e_input_a [(((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ))) < (4096 : ℤ)) then (e_input_b [(((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), j_0]) else (decodeBits ((buf_1_16 ((0 : ℤ)))))))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans ((stage_k_6 H).trans ((stage_k_7 H).trans ((stage_k_8 H).trans ((stage_k_9 H).trans (stage_k_10 H))))))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((if (((0 : ℤ) ≤ ((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)))) ∧ (((((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) < e_sz_M)) then (e_input_a [(((((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (1024 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))) + ((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))), j_0]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if ((((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + ((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ))) < (4096 : ℤ)) then (e_input_b [(((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), j_0]) else (decodeBits ((buf_1_16 ((0 : ℤ)))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [(((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), j_0]))) := by
  recon_stage_normal

/-- Spec stage 0: `spec.pre` -/
private lemma stage_s_0 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_K), ((e_input_a [((toSigned .w32 (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (7 : ℤ)) * (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_K), ((e_input_a [((toSigned .w32 ((((((((((((BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 4294966911)).toNat : ℤ))) / (4 : ℤ))) % (8 : ℤ)) + (((((((((BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 4294966911)).toNat : ℤ))) / (32 : ℤ))) % (4 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((toSigned .w32 ((((((((((BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 4294966911)).toNat : ℤ))) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (7 : ℤ)) * (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) := by
  recon_stage_normal

/-- Spec stage 1: `specPrep` -/
private lemma stage_s_1 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_K), ((e_input_a [((toSigned .w32 ((((((((((((BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 4294966911)).toNat : ℤ))) / (4 : ℤ))) % (8 : ℤ)) + (((((((((BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 4294966911)).toNat : ℤ))) / (32 : ℤ))) % (4 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((toSigned .w32 ((((((((((BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 4294966911)).toNat : ℤ))) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (7 : ℤ)) * (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 ((((((((((((BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 4294966911)).toNat : ℤ))) / (4 : ℤ))) % (8 : ℤ)) + (((((((((BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 4294966911)).toNat : ℤ))) / (32 : ℤ))) % (4 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((toSigned .w32 ((((((((((BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 4294966911)).toNat : ℤ))) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (7 : ℤ)) * (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) := by
  recon_stage_normal

/-- Spec stage 2: `spec.initNorm` -/
private lemma stage_s_2 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 ((((((((((((BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 4294966911)).toNat : ℤ))) / (4 : ℤ))) % (8 : ℤ)) + (((((((((BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 4294966911)).toNat : ℤ))) / (32 : ℤ))) % (4 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((toSigned .w32 ((((((((((BitVec.ofNat 32 ((tid) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 4294966911)).toNat : ℤ))) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (7 : ℤ)) * (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (7 : ℤ)) * (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) := by
  recon_stage_normal

/-- Spec stage 3: `spec.decide` -/
private lemma stage_s_3 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (7 : ℤ)) * (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ)) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((toSigned .w32 ((((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + (((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) := by
  recon_stage_normal

/-- Spec stage 4: `norm.r0.init` -/
private lemma stage_s_4 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ)) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((toSigned .w32 ((((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + (((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((toSigned .w32 ((((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + (((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) := by
  recon_stage_normal

/-- Spec stage 5: `norm.r0.a.rules0` -/
private lemma stage_s_5 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((toSigned .w32 ((((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + (((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ)) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((toSigned .w32 ((((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + (((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) := by
  recon_apply_rules [rule_step_119 H, rule_step_192 H]

/-- Spec stage 6: `norm.r0.a.normal0` -/
private lemma stage_s_6 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ)) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((toSigned .w32 ((((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + (((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((toSigned .w32 ((((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + (((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) := by
  recon_stage_normal

/-- Spec stage 7: `align` -/
private lemma stage_s_7 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((toSigned .w32 ((((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ)) + (((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [(((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), j_0]))) := by
  recon_apply_align [obl_align_162 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((e_input_a [((toSigned .w32 (((((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ)) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) + ((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (16 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [(((((56 : ℤ) + (((tid) % (4 : ℤ)) * (2 : ℤ))) + ((copy_700000_0) % (2 : ℤ))) % (18446744073709551616 : ℤ)) + ((((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ))), j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_K), ((e_input_a [((toSigned .w32 (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (7 : ℤ)) * (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans ((stage_s_5 H).trans ((stage_s_6 H).trans (stage_s_7 H)))))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((16 : ℤ)), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((256 : ℤ)), (let _s0 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) / (256 : ℤ));
    let _s1 : ℤ := ((ctaidX + (iter_0 * (132 : ℤ))) % (256 : ℤ));
    let _s2 : ℤ := (min ((8 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (_s0 * (8 : ℤ)))));
    let _s3 : ℤ := ((((_s0 * (1024 : ℤ)) + ((_s1 % _s2) * (128 : ℤ))) + ((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)) * (8 : ℤ))) + (((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)));
    let _s4 : ℤ := ((((Int.tmod ((toSigned .w64 (((iter_0 * (4 : ℤ)) % (4294967296 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ)) + (((Int.tmod ((toSigned .w64 (((j_0 * (2 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (4294967296 : ℤ));
    let _s5 : ℤ := ((((Int.tmod ((toSigned .w64 (((_s4 + (((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ)) % (4294967296 : ℤ));
    let _s6 : ℤ := (((_s1 / _s2) * (128 : ℤ)) + ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + (56 : ℤ)) % (18446744073709551616 : ℤ)));
    ((if (((0 : ℤ) ≤ _s3) ∧ (_s3 < e_sz_M)) then (e_input_a [_s3, (((((((((j_0 * (2 : ℤ)) % (18446744073709551616 : ℤ)) + (iter_0 * (2 : ℤ))) + ((Int.tmod ((toSigned .w64 ((if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s4 + (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (2 : ℤ)) % (4294967296 : ℤ)) else (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then ((_s4 + (1 : ℤ)) % (4294967296 : ℤ)) else _s4))))) ((6 : ℤ))) % (18446744073709551616 : ℤ))) % (6 : ℤ)) + ((j_0 * (4 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) * (64 : ℤ)) + ((j_1) % (64 : ℤ)))]) else (decodeBits ((buf_0_16 ((0 : ℤ)))))) * (if (_s6 < (4096 : ℤ)) then (e_input_b [_s6, (((((((((j_0 * (2 : ℤ)) % (18446744073709551616 : ℤ)) + (iter_0 * (2 : ℤ))) + ((Int.tmod ((toSigned .w64 ((if ((((j_1) / (128 : ℤ)) % (18446744073709551616 : ℤ)) = 1) then (((_s4 + (((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (2 : ℤ)) % (4294967296 : ℤ)) else (if ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then ((_s4 + (1 : ℤ)) % (4294967296 : ℤ)) else _s4))))) ((6 : ℤ))) % (18446744073709551616 : ℤ))) % (6 : ℤ)) + ((j_0 * (4 : ℤ)) % (18446744073709551616 : ℤ))) % (64 : ℤ)) * (64 : ℤ)) + ((j_1) % (64 : ℤ)))]) else (decodeBits ((buf_1_16 ((0 : ℤ)))))))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_K), ((e_input_a [((toSigned .w32 (((((((((tid) / (4 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((((tid) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16 : ℤ))) + ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + ((cut_101 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]) * (e_input_b [((toSigned .w32 ((((((tid) % (4 : ℤ)) * (2 : ℤ)) + ((copy_700000_0) % (2 : ℤ))) + ((((cut_98 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (16 : ℤ)) + (7 : ℤ)) * (8 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_0]))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.const (4096)
  let n2 : SymTerm := SymTerm.const (0)
  let n3 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 0)
  let n5 : SymTerm := SymTerm.const (132)
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n4 n5
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n3 n6
  let n8 : SymTerm := SymTerm.const (256)
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n7 n8
  let n10 : SymTerm := SymTerm.const (1024)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n9 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n7 n8
  let n13 : SymTerm := SymTerm.const (8)
  let n14 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 8 (PtxSem.Semantics.Width.w32))
  let n15 : SymTerm := SymTerm.const (127)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n14 n15
  let n17 : SymTerm := SymTerm.const (128)
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n16 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n9 n13
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n18 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.min) (PtxSem.Symbolic.ZTy.int)) n13 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n12 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n22 n17
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n11 n23
  let n25 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.copyIndex 700000 0)
  let n26 : SymTerm := SymTerm.const (1)
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n25 n26
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n27 n26
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n28 n13
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n24 n29
  let n31 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n32 : SymTerm := SymTerm.const (2)
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n31 n32
  let n34 : SymTerm := SymTerm.const (7)
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n33 n34
  let n36 : SymTerm := SymTerm.const (5)
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n31 n36
  let n38 : SymTerm := SymTerm.const (15)
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n37 n38
  let n40 : SymTerm := SymTerm.const (16)
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n39 n40
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n35 n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n30 n42
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n2 n43
  let n45 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.M" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n43 n45
  let n47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n44 n46
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n42 n29
  let n49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n24 n48
  let n50 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n50 n0
  let n52 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n49 n51
  let n53 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.a" (PtxSem.Symbolic.SpecElemTy.real)) n52
  let n54 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n28 n10
  let n55 : SymTerm := SymTerm.const (9)
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n50 n55
  let n57 : SymTerm := SymTerm.const (3)
  let n58 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n56 n57
  let n59 : SymTerm := SymTerm.const (11)
  let n60 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n50 n59
  let n61 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n58 n60
  let n62 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n50 n13
  let n63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n62 n26
  let n64 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n63 n32
  let n65 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n61 n64
  let n66 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n65 n57
  let n67 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n66 n32
  let n68 : SymTerm := SymTerm.const (4)
  let n69 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n4 n68
  let n70 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n67 n69
  let n71 : SymTerm := SymTerm.const (6)
  let n72 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n50 n71
  let n73 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n72 n57
  let n74 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n70 n73
  let n75 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n74 n71
  let n76 : SymTerm := SymTerm.const (16384)
  let n77 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n75 n76
  let n78 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n54 n77
  let n79 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n35 n17
  let n80 : SymTerm := SymTerm.const (2048)
  let n81 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n39 n80
  let n82 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n79 n81
  let n83 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n50 n34
  let n84 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n83 n32
  let n85 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n82 n84
  let n86 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n33 n15
  let n87 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n50 n57
  let n88 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n86 n87
  let n89 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n88 n26
  let n90 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n89 n40
  let n91 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n85 n90
  let n92 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n31 n57
  let n93 : SymTerm := SymTerm.const (63)
  let n94 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n92 n93
  let n95 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n50 n68
  let n96 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n94 n95
  let n97 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n96 n26
  let n98 : SymTerm := SymTerm.const (32)
  let n99 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n97 n98
  let n100 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n91 n99
  let n101 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n31 n68
  let n102 : SymTerm := SymTerm.const (31)
  let n103 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n101 n102
  let n104 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n50 n36
  let n105 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n103 n104
  let n106 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n105 n26
  let n107 : SymTerm := SymTerm.const (64)
  let n108 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n106 n107
  let n109 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n100 n108
  let n110 : SymTerm := SymTerm.const (32768)
  let n111 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n109 n110
  let n112 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n78 n111
  let n113 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n4 n40
  let n114 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n113 n62
  let n115 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pack (PtxSem.Semantics.PackTy.b64)) n112 n114
  let n116 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.bufferCell 0 (PtxSem.Semantics.Width.w16)) n115
  let n117 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.decodeFloat { ebits := 8, mbits := 7, bias := 127, nonFinite := Spec.Numerics.NonFinite.ieee }) n116
  let n118 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n47 n53 n117
  let n119 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n12 n21
  let n120 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n119 n17
  let n121 : SymTerm := SymTerm.const (56)
  let n122 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n31 n57
  let n123 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n122 n32
  let n124 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n121 n123
  let n125 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n25 n26
  let n126 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n124 n125
  let n127 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n120 n126
  let n128 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n127 n1
  let n129 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n126 n120
  let n130 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n129 n51
  let n131 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.b" (PtxSem.Symbolic.SpecElemTy.real)) n130
  let n132 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n122 n8
  let n133 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n132 n84
  let n134 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n125 n17
  let n135 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n133 n134
  let n136 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n25 n57
  let n137 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n87 n136
  let n138 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n137 n26
  let n139 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n138 n40
  let n140 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n135 n139
  let n141 : SymTerm := SymTerm.const (511)
  let n142 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n31 n141
  let n143 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n142 n95
  let n144 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n143 n26
  let n145 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n144 n98
  let n146 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n140 n145
  let n147 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n31 n26
  let n148 : SymTerm := SymTerm.const (255)
  let n149 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n147 n148
  let n150 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n149 n104
  let n151 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n150 n26
  let n152 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n151 n107
  let n153 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n146 n152
  let n154 : SymTerm := SymTerm.const (138240)
  let n155 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n153 n154
  let n156 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n77 n155
  let n157 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pack (PtxSem.Semantics.PackTy.b64)) n156 n114
  let n158 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.bufferCell 1 (PtxSem.Semantics.Width.w16)) n157
  let n159 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.decodeFloat { ebits := 8, mbits := 7, bias := 127, nonFinite := Spec.Numerics.NonFinite.ieee }) n158
  let n160 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n128 n131 n159
  let n161 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n118 n160
  let n162 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n1 n161
  n162

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.const (4096)
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.copyIndex 700000 0)
  let n3 : SymTerm := SymTerm.const (1)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n2 n3
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n4 n3
  let n6 : SymTerm := SymTerm.const (8)
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n6
  let n8 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n9 : SymTerm := SymTerm.const (47)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n10 n11
  let n13 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n14 : SymTerm := SymTerm.const (31)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n14
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n12 n15
  let n17 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 0)
  let n18 : SymTerm := SymTerm.const (18446744073709551616)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n17 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 101 (PtxSem.Semantics.Width.w32)) n16 n19
  let n21 : SymTerm := SymTerm.const (7)
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n20 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n7 n22
  let n24 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n25 : SymTerm := SymTerm.const (2)
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n24 n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n26 n21
  let n28 : SymTerm := SymTerm.const (5)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n24 n28
  let n30 : SymTerm := SymTerm.const (15)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n29 n30
  let n32 : SymTerm := SymTerm.const (16)
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n31 n32
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n27 n33
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n23 n34
  let n36 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt
  true
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) n35
  let n37 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n37 n0
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n36 n38
  let n40 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.a" (PtxSem.Symbolic.SpecElemTy.real)) n39
  let n41 : SymTerm := SymTerm.const (56)
  let n42 : SymTerm := SymTerm.const (3)
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n24 n42
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n43 n25
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n41 n44
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n2 n3
  let n47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n45 n46
  let n48 : SymTerm := SymTerm.const (132)
  let n49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n17 n48
  let n50 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n11 n49
  let n51 : SymTerm := SymTerm.const (256)
  let n52 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n50 n51
  let n53 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 8 (PtxSem.Semantics.Width.w32))
  let n54 : SymTerm := SymTerm.const (127)
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n53 n54
  let n56 : SymTerm := SymTerm.const (128)
  let n57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n55 n56
  let n58 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n50 n51
  let n59 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n58 n6
  let n60 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n57 n59
  let n61 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.min) (PtxSem.Symbolic.ZTy.int)) n6 n60
  let n62 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n52 n61
  let n63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n62 n56
  let n64 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n47 n63
  let n65 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n64 n38
  let n66 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.b" (PtxSem.Symbolic.SpecElemTy.real)) n65
  let n67 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n40 n66
  let n68 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n1 n67
  n68

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Functional.Write0_Site675_E0_38d601
