import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 90 write 5 (site 465): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 4
- Kernel steps: 55, Spec steps: 28, Join steps: 11
- Replay plan: 27 obligations, 41 condRules, 7 kernel stages, 10 spec stages -/

namespace DeepGEMM.sm100_bf16_gemm_impl.sm100_6ffe46a79e.Functional.Buf90_Write5_Site465_E0
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (iter_1 ctaidZ ctaidX ctaidY iter_0 boxElem tmapDim_64_1 tmapDim_64_0 p_8 tid tmapBase_64 tmapStride_64_1 p_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_64_0 var_PtxSem_Symbolic_Var_tmapBox_64_1 var_PtxSem_Symbolic_Var_tmapSwizzle_64 : ℤ)
    (e_input_problem_a : List ℤ → ℝ)
    (e_sz_M : ℤ)
    (e_input_problem_mk_alignment : ℤ)
    (e_input_problem_grouped_layout : List ℤ → ℤ)
    (e_sz_G : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (cut_112 : ℤ → ℤ → ℤ) : Prop where
  h_e_sz_M_nonneg : (0 : ℤ) ≤ e_sz_M
  h_e_input_problem_mk_alignment_nonneg : (0 : ℤ) ≤ e_input_problem_mk_alignment
  h_e_sz_G_nonneg : (0 : ℤ) ≤ e_sz_G
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  htid_guard : tid % (256 : ℤ) = (32 : ℤ)
  h_boxElem_lo : (0 : ℤ) ≤ boxElem
  h_boxElem_hi : boxElem < 4096
  h_iter_1_lo : (0 : ℤ) ≤ iter_1
  h_iter_1_hi : iter_1 < 32
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_tmapDim_64_1_lo : (0 : ℤ) ≤ tmapDim_64_1
  h_tmapDim_64_1_hi : tmapDim_64_1 < (18446744073709551616 : ℤ)
  h_tmapDim_64_0_lo : (0 : ℤ) ≤ tmapDim_64_0
  h_tmapDim_64_0_hi : tmapDim_64_0 < (18446744073709551616 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_tmapBase_64_lo : (0 : ℤ) ≤ tmapBase_64
  h_tmapBase_64_hi : tmapBase_64 < (18446744073709551616 : ℤ)
  h_tmapStride_64_1_lo : (0 : ℤ) ≤ tmapStride_64_1
  h_tmapStride_64_1_hi : tmapStride_64_1 < (18446744073709551616 : ℤ)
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
  h_var_PtxSem_Symbolic_Var_tmapBox_64_0_lo : (0 : ℤ) ≤ var_PtxSem_Symbolic_Var_tmapBox_64_0
  h_var_PtxSem_Symbolic_Var_tmapBox_64_0_hi : var_PtxSem_Symbolic_Var_tmapBox_64_0 < (18446744073709551616 : ℤ)
  h_var_PtxSem_Symbolic_Var_tmapBox_64_1_lo : (0 : ℤ) ≤ var_PtxSem_Symbolic_Var_tmapBox_64_1
  h_var_PtxSem_Symbolic_Var_tmapBox_64_1_hi : var_PtxSem_Symbolic_Var_tmapBox_64_1 < (18446744073709551616 : ℤ)
  h_guard_0 : (¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ))))
  h_guard_1 : (¬ ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) = (2 : ℤ)))
  h_guard_2 : ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) = (1 : ℤ))
  h_guard_3 : (¬ ((toSigned .w32 ((if (((tid) % (32 : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)))) = (0 : ℤ)))
  h_guard_4 : (let _s0 : ℤ := ((((iter_1 * (2 : ℤ)) + (iter_0 * (64 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _s1 : ℤ := (((_s0 / (64 : ℤ)) * (148 : ℤ)) + ctaidX);
    let _s2 : ℤ := (_s1 / (256 : ℤ));
    let _s3 : ℤ := ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ)) + ((((_s1 % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (_s2 * (8 : ℤ)))))) + ((_s2 * (8 : ℤ)) % (18446744073709551616 : ℤ))) * (256 : ℤ)));
    let _p4 : Prop := (_s3 < e_sz_M);
    let _p5 : Prop := ((((1 : ℤ) + (((iter_1) % (2 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ)) = (_s0 % (4 : ℤ)));
    (((((0 : ℤ) ≤ _s3) ∧ _p4) ∧ (_p5 ∧ _p4)) ∨ (_p5 ∧ (e_sz_M ≤ _s3))))
  h_guard_5 : ((0 : ℤ) ≤ iter_1)
  h_guard_6 : (iter_1 < (32 : ℤ))
  h_guard_7 : ((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)))))
  h_guard_8 : ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))
  h_guard_9 : ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))
  h_guard_10 : ((0 : ℤ) ≤ iter_0)
  h_guard_11 : (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))
  h_inView_0 : ((0 : ℤ) ≤ (((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (112 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (288 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (512 : ℤ))) + (((((iter_1) % (2 : ℤ)) * (2048 : ℤ)) + (1025 : ℤ)) * (16 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : ((((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (112 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (288 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (512 : ℤ))) + (((((iter_1) % (2 : ℤ)) * (2048 : ℤ)) + (1025 : ℤ)) * (16 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < (65536 : ℤ))
  h_inView_2 : ((0 : ℤ) ≤ ((((iter_1 * (2 : ℤ)) + (iter_0 * (64 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((iter_1 * (2 : ℤ)) + (iter_0 * (64 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ)) < (85899345920 : ℤ))
  h_assert_0 : ((0 : ℤ) ≤ (cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))))
  h_assert_1 : ((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) < (4294967296 : ℤ))
  h_assert_2 : ((if ((2147483648 : ℤ) ≤ (cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then ((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) - (4294967296 : ℤ)) else (cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_assert_3 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((0 : ℤ) ≤ (if ((2147483648 : ℤ) ≤ (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))))
  h_assert_4 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((if ((2147483648 : ℤ) ≤ (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) < ((p_8 + (255 : ℤ)) / (256 : ℤ))))
  h_assert_5 : ((0 : ℤ) ≤ (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))))
  h_assert_6 : ((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) < (4294967296 : ℤ))
  h_assert_7 : ((if ((2147483648 : ℤ) ≤ (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ))))) then ((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) - (4294967296 : ℤ)) else (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ))))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_assert_8 : ((0 : ℤ) ≤ (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))
  h_assert_9 : ((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) < (4294967296 : ℤ))
  h_assert_10 : ((if ((2147483648 : ℤ) ≤ (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_assert_11 : ((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_assert_12 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))))) ∨ ((0 : ℤ) ≤ (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0)))) then (0 : ℤ) else (4294967296 : ℤ)))))
  h_assert_13 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))))) ∨ ((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0)))) then (0 : ℤ) else (4294967296 : ℤ))) < ((p_8 + (255 : ℤ)) / (256 : ℤ))))
  h_assert_14 : ((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0)))) then (0 : ℤ) else (4294967296 : ℤ))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_pre_0 : ((0 : ℤ) < e_input_problem_mk_alignment)
  h_pre_1 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_M), ((((e_input_problem_grouped_layout [j_0]) = (-1 : ℤ)) ∨ (((0 : ℤ) ≤ (e_input_problem_grouped_layout [j_0])) ∧ ((e_input_problem_grouped_layout [j_0]) < e_sz_G))) ∧ ((¬ ((0 : ℤ) ≤ (e_input_problem_grouped_layout [j_0]))) ∨ ((if (((j_0 / e_input_problem_mk_alignment) * e_input_problem_mk_alignment) < e_sz_M) then (e_input_problem_grouped_layout [((j_0 / e_input_problem_mk_alignment) * e_input_problem_mk_alignment)]) else (-1 : ℤ)) = (e_input_problem_grouped_layout [j_0])))))
  h_pre_2 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_M), ((¬ ((p_0 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_0 + (j_0 * (4 : ℤ)))))) = (e_input_problem_grouped_layout [j_0]))))
  h_pre_3 : ((256 : ℤ) = e_input_problem_mk_alignment)
  h_pre_4 : (p_8 = e_sz_M)
  h_pre_5 : ((4 : ℤ) = e_sz_G)
  h_pre_6 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (148 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (1 : ℤ)))))
  h_pre_7 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_8 : ((0 : ℤ) < p_8)
  h_pre_9 : (p_8 < (2147483648 : ℤ))
  h_pre_10 : (ntidX = (256 : ℤ))
  h_pre_11 : (ntidY = (1 : ℤ))
  h_pre_12 : (ntidZ = (1 : ℤ))
  h_pre_13 : (var_PtxSem_Symbolic_Var_tmapBox_64_0 = (64 : ℤ))
  h_pre_14 : (var_PtxSem_Symbolic_Var_tmapBox_64_1 = (256 : ℤ))
  h_pre_15 : ((if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (0 : ℤ)) then (0 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (1 : ℤ)) then (32 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (2 : ℤ)) then (64 : ℤ) else (128 : ℤ)))) = (128 : ℤ))
  h_pre_16 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_M), (((0 : ℤ) ≤ (p_0 + (j_0 * (4 : ℤ)))) ∧ (((p_0 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_17 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_M), (∀ j_1 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((((64 : ℤ) = var_PtxSem_Symbolic_Var_tmapBox_64_0) ∧ ((256 : ℤ) = var_PtxSem_Symbolic_Var_tmapBox_64_1)) ∧ (((128 : ℤ) = (if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (0 : ℤ)) then (0 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (1 : ℤ)) then (32 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (2 : ℤ)) then (64 : ℤ) else (128 : ℤ))))) ∧ (((4096 : ℤ) = tmapDim_64_0) ∧ (e_sz_M = tmapDim_64_1))))))

private lemma h_6ffe_swiz_0 (m : ℤ) (hm0 : 0 ≤ m) (hm1 : m < 16) :
    let k := (m / 2) % 2 * 8 + (m / 4) * 18 + (m + m / 2) % 2
    k / 8 = m / 2 ∧ 0 ≤ k ∧ k < 64 ∧
    (8 : ℤ) * ((((k % 8 + (k / 8) % 8) % 2) + 2 * (((k % 8 / 2) + ((k / 8) % 8 / 2)) % 2)) +
      4 * (((k % 8 / 4) + ((k / 8) % 8 / 4)) % 2)) = 8 * (m % 2) + 0 := by
  intro k; dsimp only [k]; interval_cases m <;> decide

private lemma h_6ffe_swiz_1 (m : ℤ) (hm0 : 0 ≤ m) (hm1 : m < 16) :
    let k := (m / 2) % 2 * 8 + (m / 4) % 2 * 14 + (m / 8) * 36 + 2 + (m + m / 2) % 2
    k / 8 = m / 2 ∧ 0 ≤ k ∧ k < 64 ∧
    (8 : ℤ) * ((((k % 8 + (k / 8) % 8) % 2) + 2 * (((k % 8 / 2) + ((k / 8) % 8 / 2)) % 2)) +
      4 * (((k % 8 / 4) + ((k / 8) % 8 / 4)) % 2)) = 8 * (m % 2) + 16 := by
  intro k; dsimp only [k]; interval_cases m <;> decide

private lemma h_6ffe_swiz_2 (m : ℤ) (hm0 : 0 ≤ m) (hm1 : m < 16) :
    let k := (m / 2) % 2 * 8 + (m / 4) % 2 * 18 + (m / 8) * 28 + 4 + (m + m / 2) % 2
    k / 8 = m / 2 ∧ 0 ≤ k ∧ k < 64 ∧
    (8 : ℤ) * ((((k % 8 + (k / 8) % 8) % 2) + 2 * (((k % 8 / 2) + ((k / 8) % 8 / 2)) % 2)) +
      4 * (((k % 8 / 4) + ((k / 8) % 8 / 4)) % 2)) = 8 * (m % 2) + 32 := by
  intro k; dsimp only [k]; interval_cases m <;> decide

private lemma h_6ffe_swiz_3 (m : ℤ) (hm0 : 0 ≤ m) (hm1 : m < 16) :
    let k := (m / 2) % 2 * 8 + (m / 4) * 14 + 6 + (m + m / 2) % 2
    k / 8 = m / 2 ∧ 0 ≤ k ∧ k < 64 ∧
    (8 : ℤ) * ((((k % 8 + (k / 8) % 8) % 2) + 2 * (((k % 8 / 2) + ((k / 8) % 8 / 2)) % 2)) +
      4 * (((k % 8 / 4) + ((k / 8) % 8 / 4)) % 2)) = 8 * (m % 2) + 48 := by
  intro k; dsimp only [k]; interval_cases m <;> decide

private lemma h_6ffe_toSigned32_eq (x : ℤ) (hx0 : 0 ≤ x) (hx1 : x < 2147483648) :
    PtxSem.Semantics.toSigned .w32 (x % 4294967296) = x := by
  unfold PtxSem.Semantics.toSigned; simp only [PtxSem.Semantics.Width.bits]; omega

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {iter_1 ctaidZ ctaidX ctaidY iter_0 boxElem tmapDim_64_1 tmapDim_64_0 p_8 tid tmapBase_64 tmapStride_64_1 p_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_64_0 var_PtxSem_Symbolic_Var_tmapBox_64_1 var_PtxSem_Symbolic_Var_tmapSwizzle_64 : ℤ}
  {e_input_problem_a : List ℤ → ℝ}
  {e_sz_M : ℤ}
  {e_input_problem_mk_alignment : ℤ}
  {e_input_problem_grouped_layout : List ℤ → ℤ}
  {e_sz_G : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {cut_112 : ℤ → ℤ → ℤ}
  (H : CertHyps iter_1 ctaidZ ctaidX ctaidY iter_0 boxElem tmapDim_64_1 tmapDim_64_0 p_8 tid tmapBase_64 tmapStride_64_1 p_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_64_0 var_PtxSem_Symbolic_Var_tmapBox_64_1 var_PtxSem_Symbolic_Var_tmapSwizzle_64 e_input_problem_a e_sz_M e_input_problem_mk_alignment e_input_problem_grouped_layout e_sz_G mem_32 memReal_32 cut_112)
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
    (tmapDim_64_0 = 4096) ∧ (tmapDim_64_1 = e_sz_M) ∧ (e_sz_M < 2147483648) ∧
    (0 ≤ iter_0 ∧ iter_0 < 4294967297) := by
  let K : ℤ := ((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))
  let T : ℤ := iter_0 * (18446744073709551616 : ℤ)
  have hK : K % 18446744073709551616 = K := by
    have := H.h_ctaidZ_lo; have := H.h_ctaidZ_hi
    have := H.h_ctaidX_lo; have := H.h_ctaidX_hi
    have := H.h_ctaidY_lo; have := H.h_ctaidY_hi
    dsimp only [K]; omega
  have hKcomm : ((ctaidZ * 140737488355328) + (ctaidY * 2147483648)) + ctaidX = K := by dsimp only [K]; ring
  have hTcomm : (18446744073709551616 : ℤ) * iter_0 = T := by dsimp only [T]; ring
  have hg := And.intro H.h_guard_0 (And.intro H.h_guard_10 H.h_guard_11)
  have h12 := H.h_assert_12.resolve_left (not_not.mpr hg)
  have h13 := H.h_assert_13.resolve_left (not_not.mpr hg)
  have ha0 := H.h_assert_0; have ha1 := H.h_assert_1; have ha11 := H.h_assert_11
  rw [hKcomm, hTcomm, hK] at h12 h13
  rw [show (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % 18446744073709551616 = K from hK] at ha0 ha1 ha11
  have hp8 : p_8 = e_sz_M := H.h_pre_4
  have hM_lo : 0 < e_sz_M := by rw [← hp8]; exact H.h_pre_8
  have hM_hi : e_sz_M < 2147483648 := by rw [← hp8]; exact H.h_pre_9
  have hc112_b : 0 ≤ cut_112 K T ∧ cut_112 K T < (e_sz_M + 255) / 256 := by
    rw [hp8] at h13
    set c : ℤ := cut_112 K T; clear_value c
    split_ifs at h12 h13 <;> clear * - ha0 ha1 h12 h13 hM_lo hM_hi <;> omega
  have hc112_eq : cut_112 K T = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) +
      (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) %
        (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) := by
    rw [hp8] at ha11
    have hlt : ¬ ((2147483648 : ℤ) ≤ cut_112 K T) := by clear * - hc112_b hM_hi; omega
    rw [if_neg hlt] at ha11
    linarith only [ha11]
  have h17 := H.h_pre_17 0 (by rw [Finset.mem_Ico]; omega) 0 (by simp)
  have ht0 : tmapDim_64_0 = 4096 := h17.2.2.1.symm
  have ht1 : tmapDim_64_1 = e_sz_M := h17.2.2.2.symm
  have hi0_hi : iter_0 < 4294967297 := by
    have h7 := H.h_guard_7; have h9 := H.h_guard_9; have h11 := H.h_guard_11
    set U : ℤ := (((((((((p_8 + 255) % 4294967296) / 256) * 32) + ((-ctaidX - 1) % 4294967296)) % 4294967296) / 4 * 464320789) / 4294967296) % 4294967296) / 4
    have hU : 0 ≤ U ∧ U < 1073741824 := by clear * -; omega
    clear_value U
    unfold PtxSem.Semantics.toSigned at h7 h9; simp only [PtxSem.Semantics.Width.bits, one_mul] at h7 h9
    split_ifs at h7 h9 <;> clear * - hU h7 h9 h11 <;> omega
  exact ⟨hK, hc112_b, hc112_eq, ht0, ht1, hM_hi, H.h_guard_10, hi0_hi⟩

private lemma h_kl_eq_normS :
    (if ((((iter_1) % (2 : ℤ)) = (0 : ℤ)) ∧ ((¬ ((0 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_1) / (4 : ℤ))))) ∨ (((0 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_1) / (4 : ℤ)))) ∧ (((-1 : ℤ) + (((2 : ℤ) + iter_1) / (4 : ℤ))) ≤ ((-1 : ℤ) + (iter_1 / (4 : ℤ))))))) then (if (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) < tmapDim_64_1) then (e_input_problem_a [((((toSigned .w32 (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ)) + ((toSigned .w32 (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((80 : ℤ) + ((boxElem) % (16 : ℤ))) + (((toSigned .w32 (((iter_1 / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)))]) else (((0 : ℤ)) : ℝ)) else (if ((((iter_1) % (2 : ℤ)) = (1 : ℤ)) ∧ ((¬ ((0 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_1) / (4 : ℤ))))) ∨ (((0 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_1) / (4 : ℤ)))) ∧ (((-1 : ℤ) + (((1 : ℤ) + iter_1) / (4 : ℤ))) ≤ ((-2 : ℤ) + (((3 : ℤ) + iter_1) / (4 : ℤ))))))) then (if (((((((((((((3 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (304 : ℤ)) % (4294967296 : ℤ))) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ ((((((((3 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (304 : ℤ)) % (4294967296 : ℤ)) < tmapDim_64_0)) ∧ (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) < tmapDim_64_1)) then (e_input_problem_a [((((toSigned .w32 (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ)) + ((toSigned .w32 (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((-304 : ℤ) + (((toSigned .w32 (((((3 : ℤ) + iter_1) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ))) + ((toSigned .w32 ((((boxElem) % (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))]) else (((0 : ℤ)) : ℝ)) else (if ((((iter_1) % (2 : ℤ)) = (0 : ℤ)) ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_1) / (4 : ℤ))))) then (if (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) < tmapDim_64_1) then (e_input_problem_a [((((toSigned .w32 (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ)) + ((toSigned .w32 (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((-176 : ℤ) + ((toSigned .w32 ((((boxElem) % (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) + (((toSigned .w32 (((((2 : ℤ) + iter_1) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)))]) else (((0 : ℤ)) : ℝ)) else (if (((((((((((((1 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (48 : ℤ)) % (4294967296 : ℤ))) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ ((((((((1 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (48 : ℤ)) % (4294967296 : ℤ)) < tmapDim_64_0)) ∧ (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) < tmapDim_64_1)) then (e_input_problem_a [((((toSigned .w32 (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ)) + ((toSigned .w32 (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((-48 : ℤ) + ((toSigned .w32 ((((boxElem) % (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) + (((toSigned .w32 (((((1 : ℤ) + iter_1) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)))]) else (((0 : ℤ)) : ℝ))))) =
    (if (((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (e_input_problem_a [(((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))), ((((boxElem) % (16 : ℤ)) + (iter_1 * (128 : ℤ))) + (80 : ℤ))]) else (((0 : ℤ)) : ℝ)) := by
  obtain ⟨hK, hc112_b, hc112_eq, ht0, ht1, hM_hi, _, _⟩ := h_grouped_facts H
  have hb0 := H.h_boxElem_lo; have hb1 := H.h_boxElem_hi
  have hi0 := H.h_iter_1_lo; have hi1 := H.h_iter_1_hi
  rw [hK, ht0, ht1, ← hc112_eq]
  set c : ℤ := cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ))
  have hc_lt : c < 2147483648 := by clear * - hc112_b hM_hi; omega
  have hbe_d16 : (boxElem / 16) % 18446744073709551616 = boxElem / 16 := by clear * - hb0 hb1; omega
  have hts_c : PtxSem.Semantics.toSigned .w32 (c % 4294967296) = c := h_6ffe_toSigned32_eq c hc112_b.1 hc_lt
  have hts_be : PtxSem.Semantics.toSigned .w32 ((boxElem / 16) % 4294967296) = boxElem / 16 := h_6ffe_toSigned32_eq _ (by clear * - hb0; omega) (by clear * - hb1; omega)
  have hts_bm : PtxSem.Semantics.toSigned .w32 ((boxElem % 16) % 4294967296) = boxElem % 16 := h_6ffe_toSigned32_eq _ (by clear * - hb0; omega) (by clear * - hb1; omega)
  have hts_i0 : PtxSem.Semantics.toSigned .w32 ((iter_1 / 4) % 4294967296) = iter_1 / 4 := h_6ffe_toSigned32_eq _ (by clear * - hi0; omega) (by clear * - hi1; omega)
  have hts_i1 : PtxSem.Semantics.toSigned .w32 (((1 + iter_1) / 4) % 4294967296) = (1 + iter_1) / 4 := h_6ffe_toSigned32_eq _ (by clear * - hi0; omega) (by clear * - hi1; omega)
  have hts_i2 : PtxSem.Semantics.toSigned .w32 (((2 + iter_1) / 4) % 4294967296) = (2 + iter_1) / 4 := h_6ffe_toSigned32_eq _ (by clear * - hi0; omega) (by clear * - hi1; omega)
  have hts_i3 : PtxSem.Semantics.toSigned .w32 (((3 + iter_1) / 4) % 4294967296) = (3 + iter_1) / 4 := h_6ffe_toSigned32_eq _ (by clear * - hi0; omega) (by clear * - hi1; omega)
  have hc_mod64 : c % 18446744073709551616 = c := by clear * - hc112_b hc_lt; omega
  have hbm_m64 : (boxElem % 16) % 18446744073709551616 = boxElem % 16 := by clear * - hb0 hb1; omega
  have hi0_m64 : (iter_1 / 4) % 18446744073709551616 = iter_1 / 4 := by clear * - hi0 hi1; omega
  have hi1_m64 : ((1 + iter_1) / 4) % 18446744073709551616 = (1 + iter_1) / 4 := by clear * - hi0 hi1; omega
  have hi2_m64 : ((2 + iter_1) / 4) % 18446744073709551616 = (2 + iter_1) / 4 := by clear * - hi0 hi1; omega
  have hi3_m64 : ((3 + iter_1) / 4) % 18446744073709551616 = (3 + iter_1) / 4 := by clear * - hi0 hi1; omega
  have hrow_mod : (c * 256 + boxElem / 16) % 4294967296 = c * 256 + boxElem / 16 := by clear * - hc112_b hM_hi hb0 hb1; omega
  simp only [hbe_d16, hts_c, hts_be, hts_bm, hts_i0, hts_i1, hts_i2, hts_i3,
             hc_mod64, hbm_m64, hi0_m64, hi1_m64, hi2_m64, hi3_m64, hrow_mod]
  clear_value c
  have hmod : iter_1 % 4 = 0 ∨ iter_1 % 4 = 1 ∨ iter_1 % 4 = 2 ∨ iter_1 % 4 = 3 := by clear * - hi0; omega
  rcases hmod with hm4 | hm4 | hm4 | hm4
  · rw [if_pos (by clear * - hi0 hi1 hm4; omega)]
    refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    congr 1; simp only [List.cons.injEq, and_true, true_and]
    clear * - hi0 hi1 hm4; omega
  · rw [if_neg (by clear * - hi0 hi1 hm4; omega), if_pos (by clear * - hi0 hi1 hm4; omega)]
    refine ite_congr (propext ⟨fun h => h.2, fun h => ⟨⟨by clear * - hi0 hi1 hb0 hb1 hm4; omega, by clear * - hi0 hi1 hb0 hb1 hm4; omega⟩, h⟩⟩) (fun _ => ?_) (fun _ => rfl)
    congr 1; simp only [List.cons.injEq, and_true, true_and]
    clear * - hi0 hi1 hm4; omega
  · rw [if_neg (by clear * - hi0 hi1 hm4; omega), if_neg (by clear * - hi0 hi1 hm4; omega), if_pos (by clear * - hi0 hi1 hm4; omega)]
    refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    congr 1; simp only [List.cons.injEq, and_true, true_and]
    clear * - hi0 hi1 hm4; omega
  · rw [if_neg (by clear * - hi0 hi1 hm4; omega), if_neg (by clear * - hi0 hi1 hm4; omega), if_neg (by clear * - hi0 hi1 hm4; omega)]
    refine ite_congr (propext ⟨fun h => h.2, fun h => ⟨⟨by clear * - hi0 hi1 hb0 hb1 hm4; omega, by clear * - hi0 hi1 hb0 hb1 hm4; omega⟩, h⟩⟩) (fun _ => ?_) (fun _ => rfl)
    congr 1; simp only [List.cons.injEq, and_true, true_and]
    clear * - hi0 hi1 hm4; omega

theorem milestone_normK_eq_normS :
    (if ((((iter_1) % (2 : ℤ)) = (0 : ℤ)) ∧ ((¬ ((0 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_1) / (4 : ℤ))))) ∨ (((0 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_1) / (4 : ℤ)))) ∧ (((-1 : ℤ) + (((2 : ℤ) + iter_1) / (4 : ℤ))) ≤ ((-1 : ℤ) + (iter_1 / (4 : ℤ))))))) then (if ((((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) < tmapDim_64_1) then (e_input_problem_a [(((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))), ((((boxElem) % (16 : ℤ)) + ((iter_1 / (4 : ℤ)) * (512 : ℤ))) + (80 : ℤ))]) else (((0 : ℤ)) : ℝ)) else (if ((((iter_1) % (2 : ℤ)) = (1 : ℤ)) ∧ ((¬ ((0 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_1) / (4 : ℤ))))) ∨ (((0 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_1) / (4 : ℤ)))) ∧ (((-1 : ℤ) + (((1 : ℤ) + iter_1) / (4 : ℤ))) ≤ ((-2 : ℤ) + (((3 : ℤ) + iter_1) / (4 : ℤ))))))) then (if (((((((((((((3 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (304 : ℤ)) % (4294967296 : ℤ))) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ ((((((((3 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (304 : ℤ)) % (4294967296 : ℤ)) < tmapDim_64_0)) ∧ ((((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) < tmapDim_64_1)) then (e_input_problem_a [(((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))), ((((boxElem) % (16 : ℤ)) + ((((3 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ))) - (304 : ℤ))]) else (((0 : ℤ)) : ℝ)) else (if ((((iter_1) % (2 : ℤ)) = (0 : ℤ)) ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_1) / (4 : ℤ))))) then (if ((((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) < tmapDim_64_1) then (e_input_problem_a [(((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))), ((((boxElem) % (16 : ℤ)) + ((((2 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ))) - (176 : ℤ))]) else (((0 : ℤ)) : ℝ)) else (if (((((((((((((1 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (48 : ℤ)) % (4294967296 : ℤ))) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ ((((((((1 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (48 : ℤ)) % (4294967296 : ℤ)) < tmapDim_64_0)) ∧ ((((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) < tmapDim_64_1)) then (e_input_problem_a [(((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))), ((((boxElem) % (16 : ℤ)) + ((((1 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ))) - (48 : ℤ))]) else (((0 : ℤ)) : ℝ))))) =
    (if (((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (e_input_problem_a [(((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))), ((((boxElem) % (16 : ℤ)) + (iter_1 * (128 : ℤ))) + (80 : ℤ))]) else (((0 : ℤ)) : ℝ)) := by
  obtain ⟨_, hc112_b, hc112_eq, ht0, ht1, hM_hi, _, _⟩ := h_grouped_facts H
  have hb0 := H.h_boxElem_lo; have hb1 := H.h_boxElem_hi
  have hi0 := H.h_iter_1_lo; have hi1 := H.h_iter_1_hi
  rw [ht0, ht1, ← hc112_eq]
  have hmod : iter_1 % 4 = 0 ∨ iter_1 % 4 = 1 ∨ iter_1 % 4 = 2 ∨ iter_1 % 4 = 3 := by clear * - hi0; omega
  rcases hmod with hm4 | hm4 | hm4 | hm4
  · rw [if_pos (by clear * - hi0 hi1 hm4; omega)]
    refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    congr 1; simp only [List.cons.injEq, and_true, true_and]
    clear * - hi0 hi1 hm4; omega
  · rw [if_neg (by clear * - hi0 hi1 hm4; omega), if_pos (by clear * - hi0 hi1 hm4; omega)]
    refine ite_congr (propext ⟨fun h => h.2, fun h => ⟨⟨by clear * - hi0 hi1 hb0 hb1 hm4; omega, by clear * - hi0 hi1 hb0 hb1 hm4; omega⟩, h⟩⟩) (fun _ => ?_) (fun _ => rfl)
    congr 1; simp only [List.cons.injEq, and_true, true_and]
    clear * - hi0 hi1 hm4; omega
  · rw [if_neg (by clear * - hi0 hi1 hm4; omega), if_neg (by clear * - hi0 hi1 hm4; omega), if_pos (by clear * - hi0 hi1 hm4; omega)]
    refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
    congr 1; simp only [List.cons.injEq, and_true, true_and]
    clear * - hi0 hi1 hm4; omega
  · rw [if_neg (by clear * - hi0 hi1 hm4; omega), if_neg (by clear * - hi0 hi1 hm4; omega), if_neg (by clear * - hi0 hi1 hm4; omega)]
    refine ite_congr (propext ⟨fun h => h.2, fun h => ⟨⟨by clear * - hi0 hi1 hb0 hb1 hm4; omega, by clear * - hi0 hi1 hb0 hb1 hm4; omega⟩, h⟩⟩) (fun _ => ?_) (fun _ => rfl)
    congr 1; simp only [List.cons.injEq, and_true, true_and]
    clear * - hi0 hi1 hm4; omega

theorem milestone_kl_eq_normK :
    (if ((((iter_1) % (2 : ℤ)) = (0 : ℤ)) ∧ ((¬ ((0 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_1) / (4 : ℤ))))) ∨ (((0 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_1) / (4 : ℤ)))) ∧ (((-1 : ℤ) + (((2 : ℤ) + iter_1) / (4 : ℤ))) ≤ ((-1 : ℤ) + (iter_1 / (4 : ℤ))))))) then (if (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) < tmapDim_64_1) then (e_input_problem_a [((((toSigned .w32 (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ)) + ((toSigned .w32 (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((80 : ℤ) + ((boxElem) % (16 : ℤ))) + (((toSigned .w32 (((iter_1 / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)))]) else (((0 : ℤ)) : ℝ)) else (if ((((iter_1) % (2 : ℤ)) = (1 : ℤ)) ∧ ((¬ ((0 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_1) / (4 : ℤ))))) ∨ (((0 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_1) / (4 : ℤ)))) ∧ (((-1 : ℤ) + (((1 : ℤ) + iter_1) / (4 : ℤ))) ≤ ((-2 : ℤ) + (((3 : ℤ) + iter_1) / (4 : ℤ))))))) then (if (((((((((((((3 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (304 : ℤ)) % (4294967296 : ℤ))) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ ((((((((3 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (304 : ℤ)) % (4294967296 : ℤ)) < tmapDim_64_0)) ∧ (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) < tmapDim_64_1)) then (e_input_problem_a [((((toSigned .w32 (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ)) + ((toSigned .w32 (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((-304 : ℤ) + (((toSigned .w32 (((((3 : ℤ) + iter_1) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ))) + ((toSigned .w32 ((((boxElem) % (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))]) else (((0 : ℤ)) : ℝ)) else (if ((((iter_1) % (2 : ℤ)) = (0 : ℤ)) ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_1) / (4 : ℤ))))) then (if (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) < tmapDim_64_1) then (e_input_problem_a [((((toSigned .w32 (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ)) + ((toSigned .w32 (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((-176 : ℤ) + ((toSigned .w32 ((((boxElem) % (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) + (((toSigned .w32 (((((2 : ℤ) + iter_1) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)))]) else (((0 : ℤ)) : ℝ)) else (if (((((((((((((1 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (48 : ℤ)) % (4294967296 : ℤ))) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ ((((((((1 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (48 : ℤ)) % (4294967296 : ℤ)) < tmapDim_64_0)) ∧ (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) < tmapDim_64_1)) then (e_input_problem_a [((((toSigned .w32 (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ)) + ((toSigned .w32 (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((-48 : ℤ) + ((toSigned .w32 ((((boxElem) % (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) + (((toSigned .w32 (((((1 : ℤ) + iter_1) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)))]) else (((0 : ℤ)) : ℝ))))) =
    (if ((((iter_1) % (2 : ℤ)) = (0 : ℤ)) ∧ ((¬ ((0 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_1) / (4 : ℤ))))) ∨ (((0 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_1) / (4 : ℤ)))) ∧ (((-1 : ℤ) + (((2 : ℤ) + iter_1) / (4 : ℤ))) ≤ ((-1 : ℤ) + (iter_1 / (4 : ℤ))))))) then (if ((((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) < tmapDim_64_1) then (e_input_problem_a [(((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))), ((((boxElem) % (16 : ℤ)) + ((iter_1 / (4 : ℤ)) * (512 : ℤ))) + (80 : ℤ))]) else (((0 : ℤ)) : ℝ)) else (if ((((iter_1) % (2 : ℤ)) = (1 : ℤ)) ∧ ((¬ ((0 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_1) / (4 : ℤ))))) ∨ (((0 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_1) / (4 : ℤ)))) ∧ (((-1 : ℤ) + (((1 : ℤ) + iter_1) / (4 : ℤ))) ≤ ((-2 : ℤ) + (((3 : ℤ) + iter_1) / (4 : ℤ))))))) then (if (((((((((((((3 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (304 : ℤ)) % (4294967296 : ℤ))) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ ((((((((3 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (304 : ℤ)) % (4294967296 : ℤ)) < tmapDim_64_0)) ∧ ((((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) < tmapDim_64_1)) then (e_input_problem_a [(((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))), ((((boxElem) % (16 : ℤ)) + ((((3 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ))) - (304 : ℤ))]) else (((0 : ℤ)) : ℝ)) else (if ((((iter_1) % (2 : ℤ)) = (0 : ℤ)) ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_1) / (4 : ℤ))))) then (if ((((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) < tmapDim_64_1) then (e_input_problem_a [(((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))), ((((boxElem) % (16 : ℤ)) + ((((2 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ))) - (176 : ℤ))]) else (((0 : ℤ)) : ℝ)) else (if (((((((((((((1 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (48 : ℤ)) % (4294967296 : ℤ))) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ ((((((((1 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (48 : ℤ)) % (4294967296 : ℤ)) < tmapDim_64_0)) ∧ ((((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) < tmapDim_64_1)) then (e_input_problem_a [(((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))), ((((boxElem) % (16 : ℤ)) + ((((1 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ))) - (48 : ℤ))]) else (((0 : ℤ)) : ℝ))))) :=
  (h_kl_eq_normS H).trans (milestone_normK_eq_normS H).symm

theorem milestone_normS_eq_rawS :
    (if (((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (e_input_problem_a [(((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))), ((((boxElem) % (16 : ℤ)) + (iter_1 * (128 : ℤ))) + (80 : ℤ))]) else (((0 : ℤ)) : ℝ)) =
    (let _s0 : ℤ := ((((iter_1 * (2 : ℤ)) + (iter_0 * (64 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _s1 : ℤ := (ctaidX + ((_s0 / (64 : ℤ)) * (148 : ℤ)));
    let _s2 : ℤ := ((_s1 / (256 : ℤ)) * (8 : ℤ));
    let _s3 : ℤ := (((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (112 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (288 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (512 : ℤ))) + (((((iter_1) % (2 : ℤ)) * (2048 : ℤ)) + (1025 : ℤ)) * (16 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ));
    let _s4 : ℤ := (((_s2 + ((_s1 % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - _s2))))) * (256 : ℤ)) + ((_s3 % (16384 : ℤ)) / (64 : ℤ)));
    let _s5 : ℤ := ((_s3 / (8 : ℤ)) % (8 : ℤ));
    let _s6 : ℤ := ((_s3 / (64 : ℤ)) % (8 : ℤ));
    (if ((((0 : ℤ) ≤ _s4) ∧ (_s4 < e_sz_M)) ∧ (((_s3 / (16384 : ℤ)) = (_s0 % (4 : ℤ))) ∧ (_s4 < e_sz_M))) then (e_input_problem_a [_s4, (((_s0 % (64 : ℤ)) * (64 : ℤ)) + (((8 : ℤ) * ((((_s5 + _s6) % (2 : ℤ)) + ((2 : ℤ) * (((_s5 / (2 : ℤ)) + (_s6 / (2 : ℤ))) % (2 : ℤ)))) + ((4 : ℤ) * (((_s5 / (4 : ℤ)) + (_s6 / (4 : ℤ))) % (2 : ℤ))))) + (_s3 % (8 : ℤ))))]) else (((0 : ℤ)) : ℝ))) := by
  obtain ⟨_, hc112_b, hc112_eq, _, _, hM_hi, hi0_lo, hi0_hi⟩ := h_grouped_facts H
  have hb0 := H.h_boxElem_lo; have hb1 := H.h_boxElem_hi
  have hi1_lo := H.h_iter_1_lo; have hi1_hi := H.h_iter_1_hi
  extract_lets s0 s1 s2 s3 s4 s5 s6
  have hs0_val : s0 = iter_1 * 2 + iter_0 * 64 + 1 := by
    dsimp only [s0]; clear * - hi0_lo hi0_hi hi1_lo hi1_hi; omega
  have hs0_d64 : s0 / 64 = iter_0 := by rw [hs0_val]; clear * - hi0_lo hi1_lo hi1_hi; omega
  have hs0_m64 : s0 % 64 = iter_1 * 2 + 1 := by rw [hs0_val]; clear * - hi0_lo hi1_lo hi1_hi; omega
  have hs0_m4 : s0 % 4 = (iter_1 % 2) * 2 + 1 := by rw [hs0_val]; clear * - hi0_lo hi1_lo hi1_hi; omega
  have hs1_val : s1 = ctaidX + iter_0 * 148 := by dsimp only [s1]; rw [hs0_d64]
  have hs2_val : s2 = (ctaidX + iter_0 * 148) / 256 * 8 := by dsimp only [s2]; rw [hs1_val]
  obtain ⟨q, hq_def⟩ : ∃ q : ℤ, q = boxElem / 128 := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m : ℤ, m = (boxElem / 8) % 16 := ⟨_, rfl⟩
  obtain ⟨b0, hb_def⟩ : ∃ b0 : ℤ, b0 = boxElem % 8 := ⟨_, rfl⟩
  have hq : 0 ≤ q ∧ q < 32 := by rw [hq_def]; clear * - hb0 hb1; omega
  have hm : 0 ≤ m ∧ m < 16 := by rw [hm_def]; clear * - hb0 hb1; omega
  have hb : 0 ≤ b0 ∧ b0 < 8 := by rw [hb_def]; clear * - hb0 hb1; omega
  have hbe : boxElem = 128 * q + 8 * m + b0 := by rw [hq_def, hm_def, hb_def]; clear * - hb0 hb1; omega
  set k : ℤ := (m / 2) % 2 * 8 + (m / 4) % 2 * 14 + (m / 8) * 36 + 2 + (m + m / 2) % 2
  have hk_props := h_6ffe_swiz_1 m hm.1 hm.2
  have hk_div : k / 8 = m / 2 := hk_props.1
  have hk_lo : 0 ≤ k := hk_props.2.1
  have hk_hi : k < 64 := hk_props.2.2.1
  have hk_swiz : (8 : ℤ) * ((((k % 8 + (k / 8) % 8) % 2) + 2 * (((k % 8 / 2) + ((k / 8) % 8 / 2)) % 2)) +
      4 * (((k % 8 / 4) + ((k / 8) % 8 / 4)) % 2)) = 8 * (m % 2) + 16 := hk_props.2.2.2
  have hd8 : (boxElem / 8) % 18446744073709551616 = 16 * q + m := by clear * - hbe hq hm hb; omega
  have hd16 : (boxElem / 16) % 18446744073709551616 = 8 * q + m / 2 := by clear * - hbe hq hm hb; omega
  have hd32 : (boxElem / 32) % 18446744073709551616 = 4 * q + m / 4 := by clear * - hbe hq hm hb; omega
  have hd64 : (boxElem / 64) % 18446744073709551616 = 2 * q + m / 8 := by clear * - hbe hq hm hb; omega
  have hd128 : (boxElem / 128) % 18446744073709551616 = q := by clear * - hbe hq hm hb; omega
  have hm8 : boxElem % 8 = b0 := by clear * - hbe hq hm hb; omega
  have hm16 : boxElem % 16 = 8 * (m % 2) + b0 := by clear * - hbe hq hm hb; omega
  have ha1 : (8 * q + m / 2) % 2 = (m / 2) % 2 := by clear * - hq hm; omega
  have ha24 : (4 * q + m / 4) % 4 = m / 4 := by clear * - hq hm; omega
  have ha2 : (4 * q + m / 4) % 2 = (m / 4) % 2 := by clear * - hq hm; omega
  have ha3 : (2 * q + m / 8) % 2 = m / 8 := by clear * - hq hm; omega
  have haq : q % 32 = q := by clear * - hq; omega
  have has4 : ((16 * q + m) + (8 * q + m / 2)) % 2 = (m + m / 2) % 2 := by clear * - hq hm; omega
  have hai0 : (iter_1 % 2) % 562949953421312 = iter_1 % 2 := by clear * - hi1_lo hi1_hi; omega
  have hai1 : ((iter_1 % 2) * 2 + 1) % 1125899906842624 = (iter_1 % 2) * 2 + 1 := by clear * - hi1_lo hi1_hi; omega
  have hs3_val : s3 = 16384 * ((iter_1 % 2) * 2 + 1) + 512 * q + 8 * k + b0 := by
    dsimp only [s3]
    simp only [hd8, hd16, hd32, hd64, hd128, hm8, ha1, ha24, ha2, ha3, haq, has4, hai0, hai1]
    have hring : ∀ x : ℤ, x = 16384 * ((iter_1 % 2) * 2 + 1) + 512 * q + 8 * k + b0 →
        x % 18446744073709551616 = 16384 * ((iter_1 % 2) * 2 + 1) + 512 * q + 8 * k + b0 := by
      intro x hx; rw [hx]; clear_value k; exact Int.emod_eq_of_lt (by clear * - hq hk_lo hb hi1_lo hi1_hi; omega) (by clear * - hq hk_hi hb hi1_lo hi1_hi; omega)
    apply hring; dsimp only [k]; ring
  clear_value k
  have hs3_d16384 : s3 / 16384 = s0 % 4 := by rw [hs3_val, hs0_m4]; clear * - hq hk_lo hk_hi hb hi1_lo hi1_hi; omega
  have hs3_row : (s3 % 16384) / 64 = 8 * q + m / 2 := by rw [hs3_val]; clear * - hq hk_div hk_lo hk_hi hb hi1_lo hi1_hi; omega
  have hs3_m8 : s3 % 8 = b0 := by rw [hs3_val]; clear * - hq hk_lo hk_hi hb hi1_lo hi1_hi; omega
  have hs5_val : s5 = k % 8 := by dsimp only [s5]; rw [hs3_val]; clear * - hq hk_lo hk_hi hb hi1_lo hi1_hi; omega
  have hs6_val : s6 = (k / 8) % 8 := by dsimp only [s6]; rw [hs3_val]; clear * - hq hk_lo hk_hi hb hi1_lo hi1_hi; omega
  have hs4_val : s4 = cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) * 256 + (8 * q + m / 2) := by
    dsimp only [s4]; rw [hs1_val, hs2_val, hs3_row, hc112_eq]
  have hs4_nn : 0 ≤ s4 := by rw [hs4_val]; clear * - hc112_b hq hm; omega
  rw [← hc112_eq, hd16]
  refine ite_congr ?_ (fun _ => ?_) (fun _ => rfl)
  · rw [hs3_d16384, hs4_val]
    have hnn : 0 ≤ cut_112 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256 + (8 * q + m / 2) := by
      rw [← hs4_val]; exact hs4_nn
    simp only [hnn, true_and, and_self]
  · congr 1; simp only [List.cons.injEq, and_true]
    refine ⟨hs4_val.symm, ?_⟩
    rw [hs0_m64, hs5_val, hs6_val, hs3_m8, hk_swiz, hm16]
    ring

theorem milestone_kl_eq_rawS :
    (if ((((iter_1) % (2 : ℤ)) = (0 : ℤ)) ∧ ((¬ ((0 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_1) / (4 : ℤ))))) ∨ (((0 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_1) / (4 : ℤ)))) ∧ (((-1 : ℤ) + (((2 : ℤ) + iter_1) / (4 : ℤ))) ≤ ((-1 : ℤ) + (iter_1 / (4 : ℤ))))))) then (if (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) < tmapDim_64_1) then (e_input_problem_a [((((toSigned .w32 (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ)) + ((toSigned .w32 (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((80 : ℤ) + ((boxElem) % (16 : ℤ))) + (((toSigned .w32 (((iter_1 / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)))]) else (((0 : ℤ)) : ℝ)) else (if ((((iter_1) % (2 : ℤ)) = (1 : ℤ)) ∧ ((¬ ((0 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_1) / (4 : ℤ))))) ∨ (((0 : ℤ) ≤ ((-1 : ℤ) + (((1 : ℤ) + iter_1) / (4 : ℤ)))) ∧ (((-1 : ℤ) + (((1 : ℤ) + iter_1) / (4 : ℤ))) ≤ ((-2 : ℤ) + (((3 : ℤ) + iter_1) / (4 : ℤ))))))) then (if (((((((((((((3 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (304 : ℤ)) % (4294967296 : ℤ))) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ ((((((((3 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (304 : ℤ)) % (4294967296 : ℤ)) < tmapDim_64_0)) ∧ (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) < tmapDim_64_1)) then (e_input_problem_a [((((toSigned .w32 (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ)) + ((toSigned .w32 (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((-304 : ℤ) + (((toSigned .w32 (((((3 : ℤ) + iter_1) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ))) + ((toSigned .w32 ((((boxElem) % (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))]) else (((0 : ℤ)) : ℝ)) else (if ((((iter_1) % (2 : ℤ)) = (0 : ℤ)) ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + (((2 : ℤ) + iter_1) / (4 : ℤ))))) then (if (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) < tmapDim_64_1) then (e_input_problem_a [((((toSigned .w32 (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ)) + ((toSigned .w32 (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((-176 : ℤ) + ((toSigned .w32 ((((boxElem) % (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) + (((toSigned .w32 (((((2 : ℤ) + iter_1) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)))]) else (((0 : ℤ)) : ℝ)) else (if (((((((((((((1 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (48 : ℤ)) % (4294967296 : ℤ))) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ ((((((((1 : ℤ) + iter_1) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (48 : ℤ)) % (4294967296 : ℤ)) < tmapDim_64_0)) ∧ (((((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) < tmapDim_64_1)) then (e_input_problem_a [((((toSigned .w32 (((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ)) + ((toSigned .w32 (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((-48 : ℤ) + ((toSigned .w32 ((((boxElem) % (16 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))) + (((toSigned .w32 (((((1 : ℤ) + iter_1) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)))]) else (((0 : ℤ)) : ℝ))))) =
    (let _s0 : ℤ := ((((iter_1 * (2 : ℤ)) + (iter_0 * (64 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _s1 : ℤ := (ctaidX + ((_s0 / (64 : ℤ)) * (148 : ℤ)));
    let _s2 : ℤ := ((_s1 / (256 : ℤ)) * (8 : ℤ));
    let _s3 : ℤ := (((((((((boxElem) % (8 : ℤ)) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (112 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (288 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (512 : ℤ))) + (((((iter_1) % (2 : ℤ)) * (2048 : ℤ)) + (1025 : ℤ)) * (16 : ℤ))) + (((((((boxElem) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ));
    let _s4 : ℤ := (((_s2 + ((_s1 % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - _s2))))) * (256 : ℤ)) + ((_s3 % (16384 : ℤ)) / (64 : ℤ)));
    let _s5 : ℤ := ((_s3 / (8 : ℤ)) % (8 : ℤ));
    let _s6 : ℤ := ((_s3 / (64 : ℤ)) % (8 : ℤ));
    (if ((((0 : ℤ) ≤ _s4) ∧ (_s4 < e_sz_M)) ∧ (((_s3 / (16384 : ℤ)) = (_s0 % (4 : ℤ))) ∧ (_s4 < e_sz_M))) then (e_input_problem_a [_s4, (((_s0 % (64 : ℤ)) * (64 : ℤ)) + (((8 : ℤ) * ((((_s5 + _s6) % (2 : ℤ)) + ((2 : ℤ) * (((_s5 / (2 : ℤ)) + (_s6 / (2 : ℤ))) % (2 : ℤ)))) + ((4 : ℤ) * (((_s5 / (4 : ℤ)) + (_s6 / (4 : ℤ))) % (2 : ℤ))))) + (_s3 % (8 : ℤ))))]) else (((0 : ℤ)) : ℝ))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 1)
  let n1 : SymTerm := SymTerm.const (1)
  let n2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n0 n1
  let n3 : SymTerm := SymTerm.const (0)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n2 n3
  let n5 : SymTerm := SymTerm.const (0)
  let n6 : SymTerm := SymTerm.const (-1)
  let n7 : SymTerm := SymTerm.const (2)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n7 n0
  let n9 : SymTerm := SymTerm.const (4)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n6 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n5 n11
  let n13 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n12
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n0 n9
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n6 n14
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n11 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n12 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n13 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n4 n18
  let n20 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n21 : SymTerm := SymTerm.const (140737488355328)
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n20 n21
  let n23 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n22 n23
  let n25 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n26 : SymTerm := SymTerm.const (2147483648)
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n25 n26
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n24 n27
  let n29 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 0)
  let n30 : SymTerm := SymTerm.const (18446744073709551616)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n29 n30
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 112 (PtxSem.Semantics.Width.w32)) n28 n31
  let n33 : SymTerm := SymTerm.const (256)
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n32 n33
  let n35 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.boxElem)
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n35 n9
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n34 n36
  let n38 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tmapDim 64 1)
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n37 n38
  let n40 : SymTerm := SymTerm.const (15)
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n35 n40
  let n42 : SymTerm := SymTerm.const (512)
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n14 n42
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n41 n43
  let n45 : SymTerm := SymTerm.const (80)
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n44 n45
  let n47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n46 n3
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n37 n47
  let n49 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.problem.a" (PtxSem.Symbolic.SpecElemTy.real)) n48
  let n50 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n3
  let n51 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n39 n49 n50
  let n52 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n2 n1
  let n53 : SymTerm := SymTerm.const (1)
  let n54 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n53 n0
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n54 n9
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n6 n55
  let n57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n5 n56
  let n58 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n57
  let n59 : SymTerm := SymTerm.const (-2)
  let n60 : SymTerm := SymTerm.const (3)
  let n61 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n60 n0
  let n62 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n61 n9
  let n63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n59 n62
  let n64 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n56 n63
  let n65 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n57 n64
  let n66 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n58 n65
  let n67 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n52 n66
  let n68 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n62 n42
  let n69 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n68 n41
  let n70 : SymTerm := SymTerm.const (304)
  let n71 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n69 n70
  let n72 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n71 n26
  let n73 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n72 n3
  let n74 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tmapDim 64 0)
  let n75 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n71 n74
  let n76 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n73 n75
  let n77 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n76 n39
  let n78 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n41 n68
  let n79 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n78 n70
  let n80 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n79 n3
  let n81 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n37 n80
  let n82 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.problem.a" (PtxSem.Symbolic.SpecElemTy.real)) n81
  let n83 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n77 n82 n50
  let n84 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n4 n12
  let n85 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n10 n42
  let n86 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n41 n85
  let n87 : SymTerm := SymTerm.const (176)
  let n88 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n86 n87
  let n89 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n88 n3
  let n90 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n37 n89
  let n91 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.problem.a" (PtxSem.Symbolic.SpecElemTy.real)) n90
  let n92 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n39 n91 n50
  let n93 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n55 n42
  let n94 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n93 n41
  let n95 : SymTerm := SymTerm.const (48)
  let n96 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n94 n95
  let n97 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n96 n26
  let n98 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n97 n3
  let n99 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n96 n74
  let n100 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n98 n99
  let n101 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n100 n39
  let n102 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n41 n93
  let n103 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n102 n95
  let n104 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n103 n3
  let n105 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n37 n104
  let n106 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.problem.a" (PtxSem.Symbolic.SpecElemTy.real)) n105
  let n107 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n101 n106 n50
  let n108 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n84 n92 n107
  let n109 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n67 n83 n108
  let n110 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n19 n51 n109
  n110

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 0)
  let n2 : SymTerm := SymTerm.const (148)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n1 n2
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n0 n3
  let n5 : SymTerm := SymTerm.const (256)
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n4 n5
  let n7 : SymTerm := SymTerm.const (8)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n6 n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n4 n5
  let n10 : SymTerm := SymTerm.const (0)
  let n11 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.M" (PtxSem.Symbolic.SpecElemTy.nat)) n10
  let n12 : SymTerm := SymTerm.const (255)
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n11 n12
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n13 n5
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n14 n8
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.min) (PtxSem.Symbolic.ZTy.int)) n7 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n9 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n8 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n18 n5
  let n20 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.boxElem)
  let n21 : SymTerm := SymTerm.const (4)
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n20 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n19 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n23 n11
  let n25 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n26 : SymTerm := SymTerm.const (140737488355328)
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n25 n26
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n27 n0
  let n29 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n30 : SymTerm := SymTerm.const (2147483648)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n29 n30
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n28 n31
  let n33 : SymTerm := SymTerm.const (18446744073709551616)
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n1 n33
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 112 (PtxSem.Semantics.Width.w32)) n32 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n35 n5
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n36 n22
  let n38 : SymTerm := SymTerm.const (15)
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n20 n38
  let n40 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 1)
  let n41 : SymTerm := SymTerm.const (128)
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n40 n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n39 n42
  let n44 : SymTerm := SymTerm.const (80)
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n43 n44
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n45 n10
  let n47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n37 n46
  let n48 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.problem.a" (PtxSem.Symbolic.SpecElemTy.real)) n47
  let n49 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n10
  let n50 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n24 n48 n49
  n50

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end DeepGEMM.sm100_bf16_gemm_impl.sm100_6ffe46a79e.Functional.Buf90_Write5_Site465_E0
