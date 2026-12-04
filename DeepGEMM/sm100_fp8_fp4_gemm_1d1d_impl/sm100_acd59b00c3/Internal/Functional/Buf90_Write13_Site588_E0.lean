import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 90 write 13 (site 588): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 1
- Kernel steps: 27, Spec steps: 27, Join steps: 1
- Replay plan: 13 obligations, 25 condRules, 3 kernel stages, 11 spec stages -/

namespace DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_acd59b00c3.Functional.Buf90_Write13_Site588_E0
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidZ ctaidX ctaidY iter_0 boxElem tmapDim_64_1 iter_1 p_8 tid tmapStride_64_1 tmapBase_64 tmapDim_64_0 p_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_64_0 var_PtxSem_Symbolic_Var_tmapBox_64_1 var_PtxSem_Symbolic_Var_tmapSwizzle_64 : ℤ)
    (e_input_codes_problem_a : List ℤ → ℝ)
    (e_sz_M : ℤ)
    (e_input_codes_problem_mk_alignment : ℤ)
    (e_input_codes_problem_grouped_layout : List ℤ → ℤ)
    (e_sz_G : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (cut_136 : ℤ → ℤ → ℤ) : Prop where
  h_e_sz_M_nonneg : (0 : ℤ) ≤ e_sz_M
  h_e_input_codes_problem_mk_alignment_nonneg : (0 : ℤ) ≤ e_input_codes_problem_mk_alignment
  h_e_sz_G_nonneg : (0 : ℤ) ≤ e_sz_G
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  htid_guard : tid % (256 : ℤ) = (32 : ℤ)
  h_boxElem_lo : (0 : ℤ) ≤ boxElem
  h_boxElem_hi : boxElem < 8192
  h_iter_1_lo : (0 : ℤ) ≤ iter_1
  h_iter_1_hi : iter_1 < 8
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
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_tmapStride_64_1_lo : (0 : ℤ) ≤ tmapStride_64_1
  h_tmapStride_64_1_hi : tmapStride_64_1 < (18446744073709551616 : ℤ)
  h_tmapBase_64_lo : (0 : ℤ) ≤ tmapBase_64
  h_tmapBase_64_hi : tmapBase_64 < (18446744073709551616 : ℤ)
  h_tmapDim_64_0_lo : (0 : ℤ) ≤ tmapDim_64_0
  h_tmapDim_64_0_hi : tmapDim_64_0 < (18446744073709551616 : ℤ)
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
  h_guard_4 : (let _s0 : ℤ := ((((iter_1 * (4 : ℤ)) + (iter_0 * (32 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ));
    let _s1 : ℤ := (((_s0 / (32 : ℤ)) * (148 : ℤ)) + ctaidX);
    let _s2 : ℤ := (_s1 / (256 : ℤ));
    let _s3 : ℤ := ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ)) + ((((_s1 % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (_s2 * (8 : ℤ)))))) + ((_s2 * (8 : ℤ)) % (18446744073709551616 : ℤ))) * (256 : ℤ)));
    let _p4 : Prop := (_s3 < e_sz_M);
    let _p5 : Prop := ((3 : ℤ) = (_s0 % (4 : ℤ)));
    (((((0 : ℤ) ≤ _s3) ∧ _p4) ∧ (_p5 ∧ _p4)) ∨ (_p5 ∧ (e_sz_M ≤ _s3))))
  h_guard_5 : ((0 : ℤ) ≤ iter_1)
  h_guard_6 : (iter_1 < (8 : ℤ))
  h_guard_7 : ((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)))))
  h_guard_8 : ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))
  h_guard_9 : ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))
  h_guard_10 : ((0 : ℤ) ≤ iter_0)
  h_guard_11 : (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))
  h_inView_0 : ((0 : ℤ) ≤ ((((((((98336 : ℤ) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (128 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (1024 : ℤ))) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((((((((98336 : ℤ) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (128 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (1024 : ℤ))) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ)) < (131072 : ℤ))
  h_inView_2 : ((0 : ℤ) ≤ ((((iter_1 * (4 : ℤ)) + (iter_0 * (32 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((iter_1 * (4 : ℤ)) + (iter_0 * (32 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ)) < (206158430208 : ℤ))
  h_assert_0 : ((0 : ℤ) ≤ (cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))))
  h_assert_1 : ((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) < (4294967296 : ℤ))
  h_assert_2 : ((if ((2147483648 : ℤ) ≤ (cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then ((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) - (4294967296 : ℤ)) else (cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_assert_3 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((0 : ℤ) ≤ (if ((2147483648 : ℤ) ≤ (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))))
  h_assert_4 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((if ((2147483648 : ℤ) ≤ (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) < ((p_8 + (255 : ℤ)) / (256 : ℤ))))
  h_assert_5 : ((0 : ℤ) ≤ (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))))
  h_assert_6 : ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) < (4294967296 : ℤ))
  h_assert_7 : ((if ((2147483648 : ℤ) ≤ (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ))))) then ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) - (4294967296 : ℤ)) else (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ))))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_assert_8 : ((0 : ℤ) ≤ (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))
  h_assert_9 : ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) < (4294967296 : ℤ))
  h_assert_10 : ((if ((2147483648 : ℤ) ≤ (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_assert_11 : ((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_assert_12 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))))) ∨ ((0 : ℤ) ≤ (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0)))) then (0 : ℤ) else (4294967296 : ℤ)))))
  h_assert_13 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))))) ∨ ((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0)))) then (0 : ℤ) else (4294967296 : ℤ))) < ((p_8 + (255 : ℤ)) / (256 : ℤ))))
  h_assert_14 : ((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0)))) then (0 : ℤ) else (4294967296 : ℤ))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_pre_0 : ((0 : ℤ) < e_input_codes_problem_mk_alignment)
  h_pre_1 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_M), ((((e_input_codes_problem_grouped_layout [j_0]) = (-1 : ℤ)) ∨ (((0 : ℤ) ≤ (e_input_codes_problem_grouped_layout [j_0])) ∧ ((e_input_codes_problem_grouped_layout [j_0]) < e_sz_G))) ∧ ((¬ ((0 : ℤ) ≤ (e_input_codes_problem_grouped_layout [j_0]))) ∨ ((if (((j_0 / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment) < e_sz_M) then (e_input_codes_problem_grouped_layout [((j_0 / e_input_codes_problem_mk_alignment) * e_input_codes_problem_mk_alignment)]) else (-1 : ℤ)) = (e_input_codes_problem_grouped_layout [j_0])))))
  h_pre_2 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_M), ((¬ ((p_0 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_0 + (j_0 * (4 : ℤ)))))) = (e_input_codes_problem_grouped_layout [j_0]))))
  h_pre_3 : ((256 : ℤ) = e_input_codes_problem_mk_alignment)
  h_pre_4 : (p_8 = e_sz_M)
  h_pre_5 : ((4 : ℤ) = e_sz_G)
  h_pre_6 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (148 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (1 : ℤ)))))
  h_pre_7 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_8 : ((0 : ℤ) < p_8)
  h_pre_9 : (p_8 < (2147483648 : ℤ))
  h_pre_10 : (ntidX = (256 : ℤ))
  h_pre_11 : (ntidY = (1 : ℤ))
  h_pre_12 : (ntidZ = (1 : ℤ))
  h_pre_13 : (var_PtxSem_Symbolic_Var_tmapBox_64_0 = (128 : ℤ))
  h_pre_14 : (var_PtxSem_Symbolic_Var_tmapBox_64_1 = (256 : ℤ))
  h_pre_15 : ((if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (0 : ℤ)) then (0 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (1 : ℤ)) then (32 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (2 : ℤ)) then (64 : ℤ) else (128 : ℤ)))) = (128 : ℤ))
  h_pre_16 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_M), (((0 : ℤ) ≤ (p_0 + (j_0 * (4 : ℤ)))) ∧ (((p_0 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_17 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_M), (∀ j_1 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((((128 : ℤ) = var_PtxSem_Symbolic_Var_tmapBox_64_0) ∧ ((256 : ℤ) = var_PtxSem_Symbolic_Var_tmapBox_64_1)) ∧ (((128 : ℤ) = (if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (0 : ℤ)) then (0 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (1 : ℤ)) then (32 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (2 : ℤ)) then (64 : ℤ) else (128 : ℤ))))) ∧ (((4096 : ℤ) = tmapDim_64_0) ∧ (e_sz_M = tmapDim_64_1))))))

private lemma h_b90_r9_1 (m : ℤ) (hm0 : 0 ≤ m) (hm1 : m < 16) :
    (2 + (m / 4) % 2 * 14 + (m / 8) * 36 + (m + m / 2) % 2) / 8 + (m / 2) % 2 = m / 2 := by
  interval_cases m <;> decide

private lemma h_b90_row_1 (m : ℤ) (hm0 : 0 ≤ m) (hm1 : m < 16) :
    (2 + (m / 2) % 2 * 8 + (m / 4) % 2 * 14 + (m / 8) * 36 + (m + m / 2) % 2) / 8 =
    (2 + (m / 4) % 2 * 14 + (m / 8) * 36 + (m + m / 2) % 2) / 8 + (m / 2) % 2 := by
  interval_cases m <;> decide

private lemma h_b90_rs19_1 (m : ℤ) (hm0 : 0 ≤ m) (hm1 : m < 16) :
    let s4 := (m + m / 2) % 2
    let a2 := (m / 4) % 2
    let a3 := m / 8
    ((a3 * 4 + 1) % 2) * 32 +
    ((((2 + s4 + a2 * 6 + 0 + a3 * 4) % 8 + (m / 2) % 8) % 2) * 16) +
    ((((2 + s4 + a2 * 6 + 0) / 4 + a3 + (m / 2) / 4) % 2) * 64) =
    16 * (m % 2) + 32 := by
  intro s4 a2 a3; dsimp only [s4, a2, a3]; interval_cases m <;> decide

private lemma h_b90_swiz_1 (m : ℤ) (hm0 : 0 ≤ m) (hm1 : m < 16) :
    let s4 := (m + m / 2) % 2
    let k := 2 + (m / 2) % 2 * 8 + (m / 4) % 2 * 14 + (m / 8) * 36 + s4
    let r5 := (2 + (m / 4) % 2 * 14 + (m / 8) * 36 + s4) / 8
    let r9 := r5 + (m / 2) % 2
    let r10 := 2 + s4 + (m / 4) % 2 * 6 + 0
    (16 : ℤ) * (((k % 8 + r9) % 2 + 2 * ((k % 8 / 2 + r9 / 2) % 2)) +
      4 * ((k % 8 / 4 + r9 / 4) % 2)) =
    ((((1 + (m / 4) % 2 * 3 + (m / 8) * 2 + (s4 + 0) / 2) % 4 + r9 / 2 % 4) % 2) * 32) +
    ((((r10 + (m / 8) * 4) % 8 + r9 % 8) % 2) * 16) +
    (((r10 / 4 + (m / 8) + r9 / 4) % 2) * 64) := by
  intro s4 k r5 r9 r10; dsimp only [s4, k, r5, r9, r10]; interval_cases m <;> decide

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidZ ctaidX ctaidY iter_0 boxElem tmapDim_64_1 iter_1 p_8 tid tmapStride_64_1 tmapBase_64 tmapDim_64_0 p_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_64_0 var_PtxSem_Symbolic_Var_tmapBox_64_1 var_PtxSem_Symbolic_Var_tmapSwizzle_64 : ℤ}
  {e_input_codes_problem_a : List ℤ → ℝ}
  {e_sz_M : ℤ}
  {e_input_codes_problem_mk_alignment : ℤ}
  {e_input_codes_problem_grouped_layout : List ℤ → ℤ}
  {e_sz_G : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {cut_136 : ℤ → ℤ → ℤ}
  (H : CertHyps ctaidZ ctaidX ctaidY iter_0 boxElem tmapDim_64_1 iter_1 p_8 tid tmapStride_64_1 tmapBase_64 tmapDim_64_0 p_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_64_0 var_PtxSem_Symbolic_Var_tmapBox_64_1 var_PtxSem_Symbolic_Var_tmapSwizzle_64 e_input_codes_problem_a e_sz_M e_input_codes_problem_mk_alignment e_input_codes_problem_grouped_layout e_sz_G mem_32 memReal_32 cut_136)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

private lemma h_cut136_facts :
    ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ) =
      (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ∧
    ((0 : ℤ) ≤ cut_136 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) ∧
      cut_136 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) < (e_sz_M + 255) / 256) ∧
    (cut_136 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) =
      ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) +
        (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) %
          (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))))) := by
  let K : ℤ := ((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))
  let T : ℤ := iter_0 * (18446744073709551616 : ℤ)
  have hK : K % (18446744073709551616 : ℤ) = K := by
    have := H.h_ctaidZ_lo; have := H.h_ctaidZ_hi
    have := H.h_ctaidX_lo; have := H.h_ctaidX_hi
    have := H.h_ctaidY_lo; have := H.h_ctaidY_hi
    dsimp only [K]; omega
  have hK1 : (((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ) = K := by
    rw [show ((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX = K by dsimp only [K]; ring]
    exact hK
  have hT1 : (18446744073709551616 : ℤ) * iter_0 = T := by dsimp only [T]; ring
  have hprem := And.intro H.h_guard_0 (And.intro H.h_guard_10 H.h_guard_11)
  have h12 := H.h_assert_12.resolve_left (not_not.mpr hprem)
  have h13 := H.h_assert_13.resolve_left (not_not.mpr hprem)
  rw [hK1, hT1] at h12 h13
  have ha5 := H.h_assert_5; have ha6 := H.h_assert_6; have ha7 := H.h_assert_7
  have hp4 := H.h_pre_4; have hp8 := H.h_pre_8; have hp9 := H.h_pre_9
  have hc_b : (0 : ℤ) ≤ cut_136 K T ∧ cut_136 K T < (e_sz_M + 255) / 256 := by
    dsimp only [K, T] at *; split_ifs at h12 h13 <;> omega
  have hc_eq : cut_136 K T = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) +
      (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) %
        (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) := by
    rw [hp4] at ha7; dsimp only [K, T] at *; split_ifs at ha7 <;> omega
  exact ⟨hK, hc_b, hc_eq⟩

/-- LiftedCell #0: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_0 (hg_0 : (((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (256 : ℤ))) % (4294967296 : ℤ)) < tmapDim_64_1)) :
    (((((toSigned .w32 (((((boxElem) % (32 : ℤ)) + (iter_1 * (512 : ℤ))) + (416 : ℤ)) % (4294967296 : ℤ))) + ((toSigned .w32 (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ))) % (4294967296 : ℤ))) * ((Int.tdiv (tmapStride_64_1) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) + tmapBase_64)) % (18446744073709551616 : ℤ)) = ((((((((boxElem) % (32 : ℤ)) + ((toSigned .w32 ((iter_1) % (4294967296 : ℤ))) * (512 : ℤ))) + tmapBase_64) + ((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) * ((Int.tdiv (tmapStride_64_1) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) + (416 : ℤ))) % (18446744073709551616 : ℤ)) := by
  obtain ⟨hK, hc136, _⟩ := h_cut136_facts H
  rw [hK]
  have hp4 := H.h_pre_4; have hp9 := H.h_pre_9
  have hb0 := H.h_boxElem_lo; have hb1 := H.h_boxElem_hi
  have hi0 := H.h_iter_1_lo; have hi1 := H.h_iter_1_hi
  have hts : ∀ x : ℤ, 0 ≤ x → x < 2147483648 → toSigned .w32 (x % 4294967296) = x := by
    intro x hx0 hx1; unfold PtxSem.Semantics.toSigned; simp only [PtxSem.Semantics.Width.bits]; omega
  rw [hts _ (by omega) (by omega), hts _ (by omega) (by omega), hts _ (by omega) (by omega), hts _ (by omega) (by omega)]
  apply congrArg (· % _); ring

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_5 :
    (((ctaidZ * (140737488355328 : ℤ)) % (18446744073709551616 : ℤ)) = (ctaidZ * (140737488355328 : ℤ))) := by
  have := H.h_ctaidZ_lo; have := H.h_ctaidZ_hi; omega

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_6 :
    ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) % (18446744073709551616 : ℤ)) = ((ctaidZ * (140737488355328 : ℤ)) + ctaidX)) := by
  have := H.h_ctaidZ_lo; have := H.h_ctaidZ_hi; have := H.h_ctaidX_lo; have := H.h_ctaidX_hi; omega

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 :
    (((ctaidY * (2147483648 : ℤ)) % (18446744073709551616 : ℤ)) = (ctaidY * (2147483648 : ℤ))) := by
  have := H.h_ctaidY_lo; have := H.h_ctaidY_hi; omega

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 :
    (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ)) = (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) := by
  exact (h_cut136_facts H).1

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_9 :
    ((((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) % (4294967296 : ℤ)) = ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ))) := by
  obtain ⟨_, hc136, _⟩ := h_cut136_facts H
  have hp4 := H.h_pre_4; have hp9 := H.h_pre_9
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_10 :
    (((((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) = (((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  obtain ⟨_, hc136, _⟩ := h_cut136_facts H
  have hp4 := H.h_pre_4; have hp9 := H.h_pre_9
  have hb0 := H.h_boxElem_lo; have hb1 := H.h_boxElem_hi
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_11 :
    (((toSigned .w32 (((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ))))) := by
  obtain ⟨_, hc136, _⟩ := h_cut136_facts H
  have hp4 := H.h_pre_4; have hp9 := H.h_pre_9
  unfold PtxSem.Semantics.toSigned; simp only [PtxSem.Semantics.Width.bits]; omega

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_12 :
    (((toSigned .w32 (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) := by
  have hb0 := H.h_boxElem_lo; have hb1 := H.h_boxElem_hi
  unfold PtxSem.Semantics.toSigned; simp only [PtxSem.Semantics.Width.bits]; omega

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_13 :
    (((toSigned .w32 ((iter_1) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = iter_1) := by
  have hi0 := H.h_iter_1_lo; have hi1 := H.h_iter_1_hi
  unfold PtxSem.Semantics.toSigned; simp only [PtxSem.Semantics.Width.bits]; omega

/-- Decision (spec): branch condition is true -/
private lemma obl_decide_14 :
    ((0 : ℤ) ≤ ((((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (8 : ℤ))) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (256 : ℤ)))) := by
  obtain ⟨_, hc136, hc136_eq⟩ := h_cut136_facts H
  have hi0 := H.h_iter_1_lo; have hi1 := H.h_iter_1_hi
  have hdiv : iter_1 / (8 : ℤ) = 0 := by omega
  rw [hdiv, add_zero, ← hc136_eq]
  exact Int.add_nonneg (by omega) (Int.emod_nonneg _ (by decide))

/-- Decision (spec): branch condition is true -/
private lemma obl_decide_15 (hp_0 : (((0 : ℤ) ≤ ((((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (8 : ℤ))) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (256 : ℤ)))) ∧ (((((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (8 : ℤ))) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (256 : ℤ))) < e_sz_M))) :
    (((3 : ℤ) + ((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (1024 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (128 : ℤ))) / (32768 : ℤ))) = (3 : ℤ)) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_16 :
    ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ))) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) = ((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)))) := by
  obtain ⟨_, _, hc136_eq⟩ := h_cut136_facts H
  rw [hc136_eq]; ring

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    (((ctaidZ * (140737488355328 : ℤ)) % (18446744073709551616 : ℤ)) = (ctaidZ * (140737488355328 : ℤ))) := by
  recon_rule_step [obl_rule_5 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) % (18446744073709551616 : ℤ)) = ((ctaidZ * (140737488355328 : ℤ)) + ctaidX)) := by
  recon_rule_step [obl_rule_6 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    (((ctaidY * (2147483648 : ℤ)) % (18446744073709551616 : ℤ)) = (ctaidY * (2147483648 : ℤ))) := by
  recon_rule_step [obl_rule_7 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_3 :
    (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ)) = (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) := by
  recon_rule_step [obl_rule_8 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 :
    ((((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) % (4294967296 : ℤ)) = ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ))) := by
  recon_rule_step [obl_rule_9 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 :
    (((((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) = (((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_10 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_6 :
    (((toSigned .w32 (((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = (cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ))))) := by
  recon_rule_step [obl_rule_11 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_7 :
    (((toSigned .w32 (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_12 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_8 :
    (((toSigned .w32 ((iter_1) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = iter_1) := by
  recon_rule_step [obl_rule_13 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_9 :
    ((e_input_codes_problem_a [(((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))), ((((boxElem) % (32 : ℤ)) + (iter_1 * (512 : ℤ))) + (416 : ℤ))]) = (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ))), ((((boxElem) % (32 : ℤ)) + (416 : ℤ)) + (iter_1 * (512 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_11 :
    ((((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (8 : ℤ))) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (256 : ℤ)) = ((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) % (256 : ℤ))) := by
  have hb0 := H.h_boxElem_lo; have hb1 := H.h_boxElem_hi
  set q : ℤ := boxElem / 256; set m : ℤ := (boxElem / 16) % 16; set b0 : ℤ := boxElem % 16
  have hq : 0 ≤ q ∧ q < 32 := by omega
  have hm : 0 ≤ m ∧ m < 16 := by omega
  have hb : 0 ≤ b0 ∧ b0 < 16 := by omega
  have hbe : boxElem = 256 * q + 16 * m + b0 := by omega
  clear_value q m b0; clear H hb0 hb1
  set a1 : ℤ := (m / 2) % 2; set a2 : ℤ := (m / 4) % 2; set a3 : ℤ := m / 8; set s4 : ℤ := (m + m / 2) % 2
  have ha1_def : a1 = (m / 2) % 2 := rfl; have ha2_def : a2 = (m / 4) % 2 := rfl
  have ha3_def : a3 = m / 8 := rfl; have hs4_def : s4 = (m + m / 2) % 2 := rfl
  have ha1 : 0 ≤ a1 ∧ a1 < 2 := by clear * - hm; omega
  have ha2 : 0 ≤ a2 ∧ a2 < 2 := by clear * - hm; omega
  have ha3 : 0 ≤ a3 ∧ a3 < 2 := by clear * - hm; omega
  have hs4 : 0 ≤ s4 ∧ s4 < 2 := by clear * - hm; omega
  clear_value a1 a2 a3 s4
  have hd16 : boxElem / 16 = 16 * q + m := by clear * - hbe hq hm hb; omega
  have hd32 : boxElem / 32 = 8 * q + m / 2 := by clear * - hbe hq hm hb; omega
  have hd64 : boxElem / 64 = 4 * q + m / 4 := by clear * - hbe hq hm hb; omega
  have hd128 : boxElem / 128 = 2 * q + a3 := by rw [ha3_def]; clear * - hbe hq hm hb; omega
  have hd256 : boxElem / 256 = q := by clear * - hbe hq hm hb; omega
  have hm16 : boxElem % 16 = b0 := by clear * - hbe hq hm hb; omega
  have h16m : (16 * q + m) % 18446744073709551616 = 16 * q + m := by clear * - hq hm; omega
  have h32m : (8 * q + m / 2) % 18446744073709551616 = 8 * q + m / 2 := by clear * - hq hm; omega
  have h64m : (4 * q + m / 4) % 18446744073709551616 = 4 * q + m / 4 := by clear * - hq hm; omega
  have h128m : (2 * q + a3) % 18446744073709551616 = 2 * q + a3 := by clear * - hq ha3; omega
  have h256m : q % 18446744073709551616 = q := by clear * - hq; omega
  have h32m2 : (8 * q + m / 2) % 2 = a1 := by rw [ha1_def]; clear * - hq hm; omega
  have h32m8 : (8 * q + m / 2) % 8 = m / 2 := by clear * - hq hm; omega
  have h64m2 : (4 * q + m / 4) % 2 = a2 := by rw [ha2_def]; clear * - hq hm; omega
  have h128m2 : (2 * q + a3) % 2 = a3 := by clear * - hq ha3; omega
  have h256m32 : q % 32 = q := by clear * - hq; omega
  have h16_32_m2 : ((16 * q + m) + (8 * q + m / 2)) % 2 = s4 := by rw [hs4_def]; clear * - hq hm; omega
  simp only [hd16, hd32, hd64, hd128, hd256, hm16, h16m, h32m, h64m, h128m, h256m, h32m2, h32m8, h64m2, h128m2, h256m32, h16_32_m2]
  set r5 : ℤ := (2 + a2 * 14 + a3 * 36 + s4) / 8
  have hr5_def : r5 = (2 + a2 * 14 + a3 * 36 + s4) / 8 := rfl
  have hR5 : ((((32 + s4 * 16) + b0) + a2 * 224) + a3 * 576) / 128 = r5 := by dsimp only [r5]; clear * - hb ha2 ha3 hs4; omega
  clear_value r5
  rw [hR5]
  have hr9 : r5 + a1 = m / 2 := by
    rw [hr5_def, ha1_def, ha2_def, ha3_def, hs4_def]; exact h_b90_r9_1 m hm.1 hm.2
  try rw [hr9]
  try (clear * - hq hm hr9; omega)

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_12 :
    (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) + (((boxElem) % (16 : ℤ)) / (16 : ℤ))) / (2 : ℤ)) = (((((BitVec.ofNat 64 (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) / (2 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_13 :
    ((((((1 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (3 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + (((((BitVec.ofNat 64 (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) / (2 : ℤ))) % (4 : ℤ)) = (((((((BitVec.ofNat 64 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) % (4 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_14 :
    (((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) / (2 : ℤ)) = ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) / (2 : ℤ))) := by
  have hb0 := H.h_boxElem_lo; have hb1 := H.h_boxElem_hi
  set q : ℤ := boxElem / 256; set m : ℤ := (boxElem / 16) % 16; set b0 : ℤ := boxElem % 16
  have hq : 0 ≤ q ∧ q < 32 := by omega
  have hm : 0 ≤ m ∧ m < 16 := by omega
  have hb : 0 ≤ b0 ∧ b0 < 16 := by omega
  have hbe : boxElem = 256 * q + 16 * m + b0 := by omega
  clear_value q m b0; clear H hb0 hb1
  set a1 : ℤ := (m / 2) % 2; set a2 : ℤ := (m / 4) % 2; set a3 : ℤ := m / 8; set s4 : ℤ := (m + m / 2) % 2
  have ha1_def : a1 = (m / 2) % 2 := rfl; have ha2_def : a2 = (m / 4) % 2 := rfl
  have ha3_def : a3 = m / 8 := rfl; have hs4_def : s4 = (m + m / 2) % 2 := rfl
  have ha1 : 0 ≤ a1 ∧ a1 < 2 := by clear * - hm; omega
  have ha2 : 0 ≤ a2 ∧ a2 < 2 := by clear * - hm; omega
  have ha3 : 0 ≤ a3 ∧ a3 < 2 := by clear * - hm; omega
  have hs4 : 0 ≤ s4 ∧ s4 < 2 := by clear * - hm; omega
  clear_value a1 a2 a3 s4
  have hd16 : boxElem / 16 = 16 * q + m := by clear * - hbe hq hm hb; omega
  have hd32 : boxElem / 32 = 8 * q + m / 2 := by clear * - hbe hq hm hb; omega
  have hd64 : boxElem / 64 = 4 * q + m / 4 := by clear * - hbe hq hm hb; omega
  have hd128 : boxElem / 128 = 2 * q + a3 := by rw [ha3_def]; clear * - hbe hq hm hb; omega
  have hd256 : boxElem / 256 = q := by clear * - hbe hq hm hb; omega
  have hm16 : boxElem % 16 = b0 := by clear * - hbe hq hm hb; omega
  have h16m : (16 * q + m) % 18446744073709551616 = 16 * q + m := by clear * - hq hm; omega
  have h32m : (8 * q + m / 2) % 18446744073709551616 = 8 * q + m / 2 := by clear * - hq hm; omega
  have h64m : (4 * q + m / 4) % 18446744073709551616 = 4 * q + m / 4 := by clear * - hq hm; omega
  have h128m : (2 * q + a3) % 18446744073709551616 = 2 * q + a3 := by clear * - hq ha3; omega
  have h256m : q % 18446744073709551616 = q := by clear * - hq; omega
  have h32m2 : (8 * q + m / 2) % 2 = a1 := by rw [ha1_def]; clear * - hq hm; omega
  have h32m8 : (8 * q + m / 2) % 8 = m / 2 := by clear * - hq hm; omega
  have h64m2 : (4 * q + m / 4) % 2 = a2 := by rw [ha2_def]; clear * - hq hm; omega
  have h128m2 : (2 * q + a3) % 2 = a3 := by clear * - hq ha3; omega
  have h256m32 : q % 32 = q := by clear * - hq; omega
  have h16_32_m2 : ((16 * q + m) + (8 * q + m / 2)) % 2 = s4 := by rw [hs4_def]; clear * - hq hm; omega
  simp only [hd16, hd32, hd64, hd128, hd256, hm16, h16m, h32m, h64m, h128m, h256m, h32m2, h32m8, h64m2, h128m2, h256m32, h16_32_m2]
  set r5 : ℤ := (2 + a2 * 14 + a3 * 36 + s4) / 8
  have hr5_def : r5 = (2 + a2 * 14 + a3 * 36 + s4) / 8 := rfl
  have hR5 : ((((32 + s4 * 16) + b0) + a2 * 224) + a3 * 576) / 128 = r5 := by dsimp only [r5]; clear * - hb ha2 ha3 hs4; omega
  clear_value r5
  rw [hR5]
  have hr9 : r5 + a1 = m / 2 := by
    rw [hr5_def, ha1_def, ha2_def, ha3_def, hs4_def]; exact h_b90_r9_1 m hm.1 hm.2
  try rw [hr9]
  try (clear * - hq hm hr9; omega)

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_15 :
    ((((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) / (2 : ℤ)) % (4 : ℤ)) = ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) % (4 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_16 :
    ((((((((((BitVec.ofNat 64 (((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ^^^ (BitVec.ofNat 64 (((1 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) % (4 : ℤ)) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) % (4 : ℤ))) % (2 : ℤ)) = ((((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (1 : ℤ)) % (2 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_17 :
    (((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (8 : ℤ)) = ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) % (8 : ℤ))) := by
  have hb0 := H.h_boxElem_lo; have hb1 := H.h_boxElem_hi
  set q : ℤ := boxElem / 256; set m : ℤ := (boxElem / 16) % 16; set b0 : ℤ := boxElem % 16
  have hq : 0 ≤ q ∧ q < 32 := by omega
  have hm : 0 ≤ m ∧ m < 16 := by omega
  have hb : 0 ≤ b0 ∧ b0 < 16 := by omega
  have hbe : boxElem = 256 * q + 16 * m + b0 := by omega
  clear_value q m b0; clear H hb0 hb1
  set a1 : ℤ := (m / 2) % 2; set a2 : ℤ := (m / 4) % 2; set a3 : ℤ := m / 8; set s4 : ℤ := (m + m / 2) % 2
  have ha1_def : a1 = (m / 2) % 2 := rfl; have ha2_def : a2 = (m / 4) % 2 := rfl
  have ha3_def : a3 = m / 8 := rfl; have hs4_def : s4 = (m + m / 2) % 2 := rfl
  have ha1 : 0 ≤ a1 ∧ a1 < 2 := by clear * - hm; omega
  have ha2 : 0 ≤ a2 ∧ a2 < 2 := by clear * - hm; omega
  have ha3 : 0 ≤ a3 ∧ a3 < 2 := by clear * - hm; omega
  have hs4 : 0 ≤ s4 ∧ s4 < 2 := by clear * - hm; omega
  clear_value a1 a2 a3 s4
  have hd16 : boxElem / 16 = 16 * q + m := by clear * - hbe hq hm hb; omega
  have hd32 : boxElem / 32 = 8 * q + m / 2 := by clear * - hbe hq hm hb; omega
  have hd64 : boxElem / 64 = 4 * q + m / 4 := by clear * - hbe hq hm hb; omega
  have hd128 : boxElem / 128 = 2 * q + a3 := by rw [ha3_def]; clear * - hbe hq hm hb; omega
  have hd256 : boxElem / 256 = q := by clear * - hbe hq hm hb; omega
  have hm16 : boxElem % 16 = b0 := by clear * - hbe hq hm hb; omega
  have h16m : (16 * q + m) % 18446744073709551616 = 16 * q + m := by clear * - hq hm; omega
  have h32m : (8 * q + m / 2) % 18446744073709551616 = 8 * q + m / 2 := by clear * - hq hm; omega
  have h64m : (4 * q + m / 4) % 18446744073709551616 = 4 * q + m / 4 := by clear * - hq hm; omega
  have h128m : (2 * q + a3) % 18446744073709551616 = 2 * q + a3 := by clear * - hq ha3; omega
  have h256m : q % 18446744073709551616 = q := by clear * - hq; omega
  have h32m2 : (8 * q + m / 2) % 2 = a1 := by rw [ha1_def]; clear * - hq hm; omega
  have h32m8 : (8 * q + m / 2) % 8 = m / 2 := by clear * - hq hm; omega
  have h64m2 : (4 * q + m / 4) % 2 = a2 := by rw [ha2_def]; clear * - hq hm; omega
  have h128m2 : (2 * q + a3) % 2 = a3 := by clear * - hq ha3; omega
  have h256m32 : q % 32 = q := by clear * - hq; omega
  have h16_32_m2 : ((16 * q + m) + (8 * q + m / 2)) % 2 = s4 := by rw [hs4_def]; clear * - hq hm; omega
  simp only [hd16, hd32, hd64, hd128, hd256, hm16, h16m, h32m, h64m, h128m, h256m, h32m2, h32m8, h64m2, h128m2, h256m32, h16_32_m2]
  set r5 : ℤ := (2 + a2 * 14 + a3 * 36 + s4) / 8
  have hr5_def : r5 = (2 + a2 * 14 + a3 * 36 + s4) / 8 := rfl
  have hR5 : ((((32 + s4 * 16) + b0) + a2 * 224) + a3 * 576) / 128 = r5 := by dsimp only [r5]; clear * - hb ha2 ha3 hs4; omega
  clear_value r5
  rw [hR5]
  have hr9 : r5 + a1 = m / 2 := by
    rw [hr5_def, ha1_def, ha2_def, ha3_def, hs4_def]; exact h_b90_r9_1 m hm.1 hm.2
  try rw [hr9]
  try (clear * - hq hm hr9; omega)

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_18 :
    (((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) / (4 : ℤ)) = ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) / (4 : ℤ))) := by
  have hb0 := H.h_boxElem_lo; have hb1 := H.h_boxElem_hi
  set q : ℤ := boxElem / 256; set m : ℤ := (boxElem / 16) % 16; set b0 : ℤ := boxElem % 16
  have hq : 0 ≤ q ∧ q < 32 := by omega
  have hm : 0 ≤ m ∧ m < 16 := by omega
  have hb : 0 ≤ b0 ∧ b0 < 16 := by omega
  have hbe : boxElem = 256 * q + 16 * m + b0 := by omega
  clear_value q m b0; clear H hb0 hb1
  set a1 : ℤ := (m / 2) % 2; set a2 : ℤ := (m / 4) % 2; set a3 : ℤ := m / 8; set s4 : ℤ := (m + m / 2) % 2
  have ha1_def : a1 = (m / 2) % 2 := rfl; have ha2_def : a2 = (m / 4) % 2 := rfl
  have ha3_def : a3 = m / 8 := rfl; have hs4_def : s4 = (m + m / 2) % 2 := rfl
  have ha1 : 0 ≤ a1 ∧ a1 < 2 := by clear * - hm; omega
  have ha2 : 0 ≤ a2 ∧ a2 < 2 := by clear * - hm; omega
  have ha3 : 0 ≤ a3 ∧ a3 < 2 := by clear * - hm; omega
  have hs4 : 0 ≤ s4 ∧ s4 < 2 := by clear * - hm; omega
  clear_value a1 a2 a3 s4
  have hd16 : boxElem / 16 = 16 * q + m := by clear * - hbe hq hm hb; omega
  have hd32 : boxElem / 32 = 8 * q + m / 2 := by clear * - hbe hq hm hb; omega
  have hd64 : boxElem / 64 = 4 * q + m / 4 := by clear * - hbe hq hm hb; omega
  have hd128 : boxElem / 128 = 2 * q + a3 := by rw [ha3_def]; clear * - hbe hq hm hb; omega
  have hd256 : boxElem / 256 = q := by clear * - hbe hq hm hb; omega
  have hm16 : boxElem % 16 = b0 := by clear * - hbe hq hm hb; omega
  have h16m : (16 * q + m) % 18446744073709551616 = 16 * q + m := by clear * - hq hm; omega
  have h32m : (8 * q + m / 2) % 18446744073709551616 = 8 * q + m / 2 := by clear * - hq hm; omega
  have h64m : (4 * q + m / 4) % 18446744073709551616 = 4 * q + m / 4 := by clear * - hq hm; omega
  have h128m : (2 * q + a3) % 18446744073709551616 = 2 * q + a3 := by clear * - hq ha3; omega
  have h256m : q % 18446744073709551616 = q := by clear * - hq; omega
  have h32m2 : (8 * q + m / 2) % 2 = a1 := by rw [ha1_def]; clear * - hq hm; omega
  have h32m8 : (8 * q + m / 2) % 8 = m / 2 := by clear * - hq hm; omega
  have h64m2 : (4 * q + m / 4) % 2 = a2 := by rw [ha2_def]; clear * - hq hm; omega
  have h128m2 : (2 * q + a3) % 2 = a3 := by clear * - hq ha3; omega
  have h256m32 : q % 32 = q := by clear * - hq; omega
  have h16_32_m2 : ((16 * q + m) + (8 * q + m / 2)) % 2 = s4 := by rw [hs4_def]; clear * - hq hm; omega
  simp only [hd16, hd32, hd64, hd128, hd256, hm16, h16m, h32m, h64m, h128m, h256m, h32m2, h32m8, h64m2, h128m2, h256m32, h16_32_m2]
  set r5 : ℤ := (2 + a2 * 14 + a3 * 36 + s4) / 8
  have hr5_def : r5 = (2 + a2 * 14 + a3 * 36 + s4) / 8 := rfl
  have hR5 : ((((32 + s4 * 16) + b0) + a2 * 224) + a3 * 576) / 128 = r5 := by dsimp only [r5]; clear * - hb ha2 ha3 hs4; omega
  clear_value r5
  rw [hR5]
  have hr9 : r5 + a1 = m / 2 := by
    rw [hr5_def, ha1_def, ha2_def, ha3_def, hs4_def]; exact h_b90_r9_1 m hm.1 hm.2
  try rw [hr9]
  try (clear * - hq hm hr9; omega)

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_19 :
    ((e_input_codes_problem_a [((((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ))) + ((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) % (256 : ℤ))), (((((((((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (1 : ℤ)) % (2 : ℤ)) * (32 : ℤ)) + (((((((((2 : ℤ) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (6 : ℤ))) + (((boxElem) % (16 : ℤ)) / (16 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) % (8 : ℤ)) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) % (8 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + (((boxElem) % (16 : ℤ)) % (16 : ℤ))) + ((((3 : ℤ) + (iter_1 * (4 : ℤ))) % (32 : ℤ)) * (128 : ℤ))) + (((((((((2 : ℤ) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (6 : ℤ))) + (((boxElem) % (16 : ℤ)) / (16 : ℤ))) / (4 : ℤ)) + (((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) / (4 : ℤ))) % (2 : ℤ)) * (64 : ℤ)))]) = (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)))), ((((boxElem) % (32 : ℤ)) + ((((3 : ℤ) + (iter_1 * (4 : ℤ))) % (32 : ℤ)) * (128 : ℤ))) + (32 : ℤ))])) := by
  congr 1; simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_⟩
  · have hb0 := H.h_boxElem_lo; have hb1 := H.h_boxElem_hi
    have h1 : ((boxElem / 32) % 18446744073709551616) % 256 = (boxElem / 32) % 18446744073709551616 := by clear * - hb0 hb1; omega
    rw [h1]; ring
  · have hb0 := H.h_boxElem_lo; have hb1 := H.h_boxElem_hi
    set q : ℤ := boxElem / 256; set m : ℤ := (boxElem / 16) % 16; set b0 : ℤ := boxElem % 16
    have hq : 0 ≤ q ∧ q < 32 := by clear * - hb0 hb1; omega
    have hm : 0 ≤ m ∧ m < 16 := by clear * - hb0 hb1; omega
    have hb : 0 ≤ b0 ∧ b0 < 16 := by clear * - hb0 hb1; omega
    have hbe : boxElem = 256 * q + 16 * m + b0 := by clear * - hb0 hb1; omega
    clear_value q m b0; clear H hb0 hb1
    set a2 : ℤ := (m / 4) % 2; set a3 : ℤ := m / 8; set s4 : ℤ := (m + m / 2) % 2
    have ha2_def : a2 = (m / 4) % 2 := rfl; have ha3_def : a3 = m / 8 := rfl; have hs4_def : s4 = (m + m / 2) % 2 := rfl
    have ha2 : 0 ≤ a2 ∧ a2 < 2 := by clear * - hm; omega
    have ha3 : 0 ≤ a3 ∧ a3 < 2 := by clear * - hm; omega
    have hs4 : 0 ≤ s4 ∧ s4 < 2 := by clear * - hm; omega
    clear_value a2 a3 s4
    have hd16 : boxElem / 16 = 16 * q + m := by clear * - hbe hq hm hb; omega
    have hd32 : boxElem / 32 = 8 * q + m / 2 := by clear * - hbe hq hm hb; omega
    have hd64 : boxElem / 64 = 4 * q + m / 4 := by clear * - hbe hq hm hb; omega
    have hd128 : boxElem / 128 = 2 * q + a3 := by rw [ha3_def]; clear * - hbe hq hm hb; omega
    have hm16 : boxElem % 16 = b0 := by clear * - hbe hq hm hb; omega
    have hm32 : boxElem % 32 = 16 * (m % 2) + b0 := by clear * - hbe hq hm hb; omega
    have h16m : (16 * q + m) % 18446744073709551616 = 16 * q + m := by clear * - hq hm; omega
    have h32m : (8 * q + m / 2) % 18446744073709551616 = 8 * q + m / 2 := by clear * - hq hm; omega
    have h64m : (4 * q + m / 4) % 18446744073709551616 = 4 * q + m / 4 := by clear * - hq hm; omega
    have h128m : (2 * q + a3) % 18446744073709551616 = 2 * q + a3 := by clear * - hq ha3; omega
    have h32m8 : (8 * q + m / 2) % 8 = m / 2 := by clear * - hq hm; omega
    have h64m2 : (4 * q + m / 4) % 2 = a2 := by rw [ha2_def]; clear * - hq hm; omega
    have h128m2 : (2 * q + a3) % 2 = a3 := by clear * - hq ha3; omega
    have h16_32_m2 : ((16 * q + m) + (8 * q + m / 2)) % 2 = s4 := by rw [hs4_def]; clear * - hq hm; omega
    have hb0_d16 : b0 / 16 = 0 := by clear * - hb; omega
    have hb0_m16 : b0 % 16 = b0 := by clear * - hb; omega
    simp only [hd16, hd32, hd64, hd128, hm16, hm32, h16m, h32m, h64m, h128m, h32m8, h64m2, h128m2, h16_32_m2, hb0_d16, hb0_m16]
    have h2q : (((((2 + s4) + a2 * 6) + 0) / 4 + (2 * q + a3)) + (m / 2) / 4) % 2 = (((((2 + s4) + a2 * 6) + 0) / 4 + a3) + (m / 2) / 4) % 2 := by clear * - q m a2 a3 s4; omega
    rw [h2q]
    have hrs : ((a3 * 4 + 1) % 2) * 32 +
        ((((2 + s4 + a2 * 6 + 0 + a3 * 4) % 8 + (m / 2) % 8) % 2) * 16) +
        ((((2 + s4 + a2 * 6 + 0) / 4 + a3 + (m / 2) / 4) % 2) * 64) = 16 * (m % 2) + 32 := by
      rw [ha2_def, ha3_def, hs4_def]; exact h_b90_rs19_1 m hm.1 hm.2
    linarith [hrs]

/-- CondRule (spec): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_20 :
    ((iter_1 / (8 : ℤ)) = (0 : ℤ)) := by
  recon_rule_step

/-- CondRule (spec): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_21 :
    (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) % (256 : ℤ)) = (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_22 (hg_0 : (((((((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M)) :
    ((iter_1 / (8 : ℤ)) = (0 : ℤ)) := by
  recon_rule_step

/-- CondRule (spec): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_23 (hg_0 : (((((((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M)) :
    ((((3 : ℤ) + (iter_1 * (4 : ℤ))) % (32 : ℤ)) = ((iter_1 * (4 : ℤ)) + (3 : ℤ))) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_24 (hg_0 : (((((((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M)) :
    ((e_input_codes_problem_a [(((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ))), ((((boxElem) % (32 : ℤ)) + (((iter_1 * (4 : ℤ)) + (3 : ℤ)) * (128 : ℤ))) + (32 : ℤ))]) = (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (((((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)) + (((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)))), ((((boxElem) % (32 : ℤ)) + (416 : ℤ)) + (iter_1 * (512 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_25 (hg_0 : (((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M)) :
    ((e_input_codes_problem_a [(((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ))) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))), (((iter_1 * (512 : ℤ)) + ((boxElem) % (32 : ℤ))) + (416 : ℤ))]) = (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)))), ((((boxElem) % (32 : ℤ)) + (416 : ℤ)) + (iter_1 * (512 : ℤ)))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if (((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) < tmapDim_64_1) then (e_input_codes_problem_a [(((toSigned .w32 (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) + (((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ))), (((416 : ℤ) + ((boxElem) % (32 : ℤ))) + (((toSigned .w32 ((iter_1) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)))]) else (((0 : ℤ)) : ℝ)) =
    (if (((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) < tmapDim_64_1) then (e_input_codes_problem_a [((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ)) + ((toSigned .w32 (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((((boxElem) % (32 : ℤ)) + (((toSigned .w32 ((iter_1) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ))) + (416 : ℤ))]) else (((0 : ℤ)) : ℝ)) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if (((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) < tmapDim_64_1) then (e_input_codes_problem_a [((((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ)) + ((toSigned .w32 (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), ((((boxElem) % (32 : ℤ)) + (((toSigned .w32 ((iter_1) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ))) + (416 : ℤ))]) else (((0 : ℤ)) : ℝ)) =
    (if ((((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < tmapDim_64_1) then (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ))), ((((boxElem) % (32 : ℤ)) + (416 : ℤ)) + (iter_1 * (512 : ℤ)))]) else (((0 : ℤ)) : ℝ)) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H, rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H, rule_step_8 H, rule_step_9 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (if ((((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < tmapDim_64_1) then (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ))), ((((boxElem) % (32 : ℤ)) + (416 : ℤ)) + (iter_1 * (512 : ℤ)))]) else (((0 : ℤ)) : ℝ)) =
    (if ((((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < tmapDim_64_1) then (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ))), (((iter_1 * (512 : ℤ)) + ((boxElem) % (32 : ℤ))) + (416 : ℤ))]) else (((0 : ℤ)) : ℝ)) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if (((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) < tmapDim_64_1) then (e_input_codes_problem_a [(((toSigned .w32 (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) + (((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ))), (((416 : ℤ) + ((boxElem) % (32 : ℤ))) + (((toSigned .w32 ((iter_1) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)))]) else (((0 : ℤ)) : ℝ)) =
    (if ((((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < tmapDim_64_1) then (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ))), (((iter_1 * (512 : ℤ)) + ((boxElem) % (32 : ℤ))) + (416 : ℤ))]) else (((0 : ℤ)) : ℝ)) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans (stage_k_2 H))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if ((((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < tmapDim_64_1) then (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ))), (((iter_1 * (512 : ℤ)) + ((boxElem) % (32 : ℤ))) + (416 : ℤ))]) else (((0 : ℤ)) : ℝ)) =
    (if (((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ))), (((iter_1 * (512 : ℤ)) + ((boxElem) % (32 : ℤ))) + (416 : ℤ))]) else (((0 : ℤ)) : ℝ)) := by
  recon_stage_normal

/-- Spec stage 0: `spec.pre` -/
private lemma stage_s_0 :
    (let _s0 : ℤ := ((((iter_1 * (4 : ℤ)) + (iter_0 * (32 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ));
    let _s1 : ℤ := (ctaidX + ((_s0 / (32 : ℤ)) * (148 : ℤ)));
    let _s2 : ℤ := ((_s1 / (256 : ℤ)) * (8 : ℤ));
    let _s3 : ℤ := ((((((((98336 : ℤ) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (128 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (1024 : ℤ))) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ));
    let _s4 : ℤ := (((_s2 + ((_s1 % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - _s2))))) * (256 : ℤ)) + ((_s3 % (32768 : ℤ)) / (128 : ℤ)));
    let _s5 : ℤ := ((_s3 / (16 : ℤ)) % (8 : ℤ));
    let _s6 : ℤ := ((_s3 / (128 : ℤ)) % (8 : ℤ));
    (if ((((0 : ℤ) ≤ _s4) ∧ (_s4 < e_sz_M)) ∧ (((_s3 / (32768 : ℤ)) = (_s0 % (4 : ℤ))) ∧ (_s4 < e_sz_M))) then (e_input_codes_problem_a [_s4, (((_s0 % (32 : ℤ)) * (128 : ℤ)) + (((16 : ℤ) * ((((_s5 + _s6) % (2 : ℤ)) + ((2 : ℤ) * (((_s5 / (2 : ℤ)) + (_s6 / (2 : ℤ))) % (2 : ℤ)))) + ((4 : ℤ) * (((_s5 / (4 : ℤ)) + (_s6 / (4 : ℤ))) % (2 : ℤ))))) + (_s3 % (16 : ℤ))))]) else (((0 : ℤ)) : ℝ))) =
    (let _s0 : ℤ := ((((iter_1 * (4 : ℤ)) + (iter_0 * (32 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ));
    let _s1 : ℤ := (ctaidX + ((_s0 / (32 : ℤ)) * (148 : ℤ)));
    let _s2 : ℤ := ((_s1 / (256 : ℤ)) * (8 : ℤ));
    let _s3 : ℤ := ((((((((98336 : ℤ) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (128 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (1024 : ℤ))) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ));
    let _s4 : ℤ := (((_s2 + ((_s1 % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - _s2))))) * (256 : ℤ)) + ((_s3 % (32768 : ℤ)) / (128 : ℤ)));
    let _p5 : Prop := (_s4 < e_sz_M);
    let _s6 : ℤ := ((_s3 / (16 : ℤ)) % (8 : ℤ));
    let _s7 : ℤ := ((_s3 / (128 : ℤ)) % (8 : ℤ));
    (if ((((0 : ℤ) ≤ _s4) ∧ _p5) ∧ (((_s3 / (32768 : ℤ)) = (_s0 % (4 : ℤ))) ∧ _p5)) then (e_input_codes_problem_a [_s4, (((_s0 % (32 : ℤ)) * (128 : ℤ)) + (((16 : ℤ) * ((((_s6 + _s7) % (2 : ℤ)) + ((2 : ℤ) * (((_s6 / (2 : ℤ)) + (_s7 / (2 : ℤ))) % (2 : ℤ)))) + ((4 : ℤ) * (((_s6 / (4 : ℤ)) + (_s7 / (4 : ℤ))) % (2 : ℤ))))) + (_s3 % (16 : ℤ))))]) else (((0 : ℤ)) : ℝ))) := by
  recon_stage_normal

/-- Spec stage 1: `spec.initNorm` -/
private lemma stage_s_1 :
    (let _s0 : ℤ := ((((iter_1 * (4 : ℤ)) + (iter_0 * (32 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ));
    let _s1 : ℤ := (ctaidX + ((_s0 / (32 : ℤ)) * (148 : ℤ)));
    let _s2 : ℤ := ((_s1 / (256 : ℤ)) * (8 : ℤ));
    let _s3 : ℤ := ((((((((98336 : ℤ) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (128 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (1024 : ℤ))) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ));
    let _s4 : ℤ := (((_s2 + ((_s1 % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - _s2))))) * (256 : ℤ)) + ((_s3 % (32768 : ℤ)) / (128 : ℤ)));
    let _p5 : Prop := (_s4 < e_sz_M);
    let _s6 : ℤ := ((_s3 / (16 : ℤ)) % (8 : ℤ));
    let _s7 : ℤ := ((_s3 / (128 : ℤ)) % (8 : ℤ));
    (if ((((0 : ℤ) ≤ _s4) ∧ _p5) ∧ (((_s3 / (32768 : ℤ)) = (_s0 % (4 : ℤ))) ∧ _p5)) then (e_input_codes_problem_a [_s4, (((_s0 % (32 : ℤ)) * (128 : ℤ)) + (((16 : ℤ) * ((((_s6 + _s7) % (2 : ℤ)) + ((2 : ℤ) * (((_s6 / (2 : ℤ)) + (_s7 / (2 : ℤ))) % (2 : ℤ)))) + ((4 : ℤ) * (((_s6 / (4 : ℤ)) + (_s7 / (4 : ℤ))) % (2 : ℤ))))) + (_s3 % (16 : ℤ))))]) else (((0 : ℤ)) : ℝ))) =
    (let _s0 : ℤ := (ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ)));
    let _s1 : ℤ := (_s0 / (256 : ℤ));
    let _s2 : ℤ := (_s1 * (8 : ℤ));
    let _s3 : ℤ := ((_s0 % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - _s2))));
    let _s4 : ℤ := ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _s5 : ℤ := ((((32 : ℤ) + (_s4 * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ)));
    let _s6 : ℤ := ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ));
    let _s7 : ℤ := ((_s5 + _s6) / (128 : ℤ));
    let _s8 : ℤ := (((_s7 + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (8 : ℤ))) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (256 : ℤ));
    let _s9 : ℤ := (((_s2 + _s3) * (256 : ℤ)) + _s8);
    let _p10 : Prop := (_s9 < e_sz_M);
    let _s11 : ℤ := (_s7 + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)));
    let _s12 : ℤ := ((((2 : ℤ) + _s4) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (6 : ℤ))) + (((boxElem) % (16 : ℤ)) / (16 : ℤ)));
    (if ((((0 : ℤ) ≤ _s9) ∧ _p10) ∧ ((((3 : ℤ) + ((((_s5 + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (1024 : ℤ))) + _s6) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (128 : ℤ))) / (32768 : ℤ))) = (3 : ℤ)) ∧ _p10)) then (e_input_codes_problem_a [(((_s3 * (256 : ℤ)) + (_s1 * (2048 : ℤ))) + _s8), ((((((((((((1 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (3 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((_s4 + (((boxElem) % (16 : ℤ)) / (16 : ℤ))) / (2 : ℤ))) % (4 : ℤ)) + ((_s11 / (2 : ℤ)) % (4 : ℤ))) % (2 : ℤ)) * (32 : ℤ)) + (((((_s12 + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) % (8 : ℤ)) + (_s11 % (8 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + (((boxElem) % (16 : ℤ)) % (16 : ℤ))) + ((((3 : ℤ) + (iter_1 * (4 : ℤ))) % (32 : ℤ)) * (128 : ℤ))) + (((((_s12 / (4 : ℤ)) + (((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + (_s11 / (4 : ℤ))) % (2 : ℤ)) * (64 : ℤ)))]) else (((0 : ℤ)) : ℝ))) := by
  have hi0_hi : iter_0 < 4294967297 := by
    have h7 := H.h_guard_7; have h9 := H.h_guard_9; have h11 := H.h_guard_11
    set U : ℤ := (((((((((p_8 + 255) % 4294967296) / 256) * 32) + ((-ctaidX - 1) % 4294967296)) % 4294967296) / 4 * 464320789) / 4294967296) % 4294967296) / 4
    have hU : 0 ≤ U ∧ U < 1073741824 := by omega
    clear_value U
    unfold PtxSem.Semantics.toSigned at h7 h9; simp only [PtxSem.Semantics.Width.bits, one_mul] at h7 h9
    split_ifs at h7 h9 <;> omega
  have hb0 := H.h_boxElem_lo; have hb1 := H.h_boxElem_hi
  have hi1_0 := H.h_iter_1_lo; have hi1_1 := H.h_iter_1_hi; have hi0_0 := H.h_guard_10
  set q : ℤ := boxElem / 256
  set m : ℤ := (boxElem / 16) % 16
  set b0 : ℤ := boxElem % 16
  have hq : 0 ≤ q ∧ q < 32 := by omega
  have hm : 0 ≤ m ∧ m < 16 := by omega
  have hb : 0 ≤ b0 ∧ b0 < 16 := by omega
  have hbe : boxElem = 256 * q + 16 * m + b0 := by omega
  clear_value q m b0
  set a1 : ℤ := (m / 2) % 2
  set a2 : ℤ := (m / 4) % 2
  set a3 : ℤ := m / 8
  set a24 : ℤ := m / 4
  set s4 : ℤ := (m + m / 2) % 2
  have ha1_def : a1 = (m / 2) % 2 := rfl
  have ha2_def : a2 = (m / 4) % 2 := rfl
  have ha3_def : a3 = m / 8 := rfl
  have ha24_def : a24 = m / 4 := rfl
  have hs4_def : s4 = (m + m / 2) % 2 := rfl
  have ha1 : 0 ≤ a1 ∧ a1 < 2 := by clear * - hm; omega
  have ha2 : 0 ≤ a2 ∧ a2 < 2 := by clear * - hm; omega
  have ha3 : 0 ≤ a3 ∧ a3 < 2 := by clear * - hm; omega
  have ha24 : 0 ≤ a24 ∧ a24 < 4 := by clear * - hm; omega
  have hs4 : 0 ≤ s4 ∧ s4 < 2 := by clear * - hm; omega
  clear_value a1 a2 a3 a24 s4
  have h_s0 : ((iter_1 * 4 + iter_0 * 32) + 3) % 18446744073709551616 = ((iter_1 * 4 + iter_0 * 32) + 3) := by clear * - hi0_0 hi0_hi hi1_0 hi1_1; omega
  have h_s0_d32 : ((iter_1 * 4 + iter_0 * 32) + 3) / 32 = iter_0 + iter_1 / 8 := by clear * - hi0_0 hi0_hi hi1_0 hi1_1; omega
  have h_s0_m4 : ((iter_1 * 4 + iter_0 * 32) + 3) % 4 = 3 := by clear * - hi0_0 hi0_hi hi1_0 hi1_1; omega
  have h_s0_m32 : ((iter_1 * 4 + iter_0 * 32) + 3) % 32 = (3 + iter_1 * 4) % 32 := by clear * - hi0_0 hi0_hi hi1_0 hi1_1; omega
  have hd16 : boxElem / 16 = 16 * q + m := by clear * - hbe hq hm hb; omega
  have hd32 : boxElem / 32 = 8 * q + m / 2 := by clear * - hbe hq hm hb; omega
  have hd64 : boxElem / 64 = 4 * q + a24 := by rw [ha24_def]; clear * - hbe hq hm hb; omega
  have hd128 : boxElem / 128 = 2 * q + a3 := by rw [ha3_def]; clear * - hbe hq hm hb; omega
  have hd256 : boxElem / 256 = q := by clear * - hbe hq hm hb; omega
  have hm16 : boxElem % 16 = b0 := by clear * - hbe hq hm hb; omega
  have h16m : (16 * q + m) % 18446744073709551616 = 16 * q + m := by clear * - hq hm; omega
  have h32m : (8 * q + m / 2) % 18446744073709551616 = 8 * q + m / 2 := by clear * - hq hm; omega
  have h64m : (4 * q + a24) % 18446744073709551616 = 4 * q + a24 := by clear * - hq ha24; omega
  have h128m : (2 * q + a3) % 18446744073709551616 = 2 * q + a3 := by clear * - hq ha3; omega
  have h256m : q % 18446744073709551616 = q := by clear * - hq; omega
  have h32m2 : (8 * q + m / 2) % 2 = a1 := by rw [ha1_def]; clear * - hq hm; omega
  have h64m4 : (4 * q + a24) % 4 = a24 := by clear * - hq ha24; omega
  have h64m2 : (4 * q + a24) % 2 = a2 := by rw [ha2_def, ha24_def]; clear * - hq hm; omega
  have h128m2 : (2 * q + a3) % 2 = a3 := by clear * - hq ha3; omega
  have h256m32 : q % 32 = q := by clear * - hq; omega
  have h16_32_m2 : ((16 * q + m) + (8 * q + m / 2)) % 2 = s4 := by rw [hs4_def]; clear * - hq hm; omega
  dsimp only
  simp only [h_s0, h_s0_d32, h_s0_m4, h_s0_m32, hd16, hd32, hd64, hd128, hd256, hm16,
             h16m, h32m, h64m, h128m, h256m, h32m2, h64m4, h64m2, h128m2, h256m32, h16_32_m2]
  have hS3m : (((((((98336 + b0) + a1 * 128) + a2 * 224) + a3 * 576) + q * 1024) + s4 * 16)) % 18446744073709551616 = (((((((98336 + b0) + a1 * 128) + a2 * 224) + a3 * 576) + q * 1024) + s4 * 16)) := by clear * - hq hb ha1 ha2 ha3 ha24 hs4; omega
  rw [hS3m]
  clear H hbe hb0 hb1 h_s0 h_s0_d32 h_s0_m4 h_s0_m32 hd16 hd32 hd64 hd128 hd256 hm16 h16m h32m h64m h128m h256m h32m2 h64m4 h64m2 h128m2 h256m32 h16_32_m2 hS3m hi0_hi hi0_0 hi1_0 hi1_1
  have hb0_d16 : b0 / 16 = 0 := by clear * - hb; omega
  have hb0_m16 : b0 % 16 = b0 := by clear * - hb; omega
  set k : ℤ := 2 + a1 * 8 + a2 * 14 + a3 * 36 + s4
  have hk_def : k = 2 + a1 * 8 + a2 * 14 + a3 * 36 + s4 := rfl
  have hk_b : 0 ≤ k ∧ k < 64 := by dsimp only [k]; clear * - ha1 ha2 ha3 ha24 hs4; omega
  set r5 : ℤ := (2 + a2 * 14 + a3 * 36 + s4) / 8
  have hr5_def : r5 = (2 + a2 * 14 + a3 * 36 + s4) / 8 := rfl
  have hr9_eq : r5 + a1 = m / 2 := by
    simp only [hr5_def, ha1_def, ha2_def, ha3_def, ha24_def, hs4_def]; exact h_b90_r9_1 m hm.1 hm.2
  have hS3_eq : (((((((98336 + b0) + a1 * 128) + a2 * 224) + a3 * 576) + q * 1024) + s4 * 16)) = 98304 + 1024 * q + 16 * k + b0 := by
    dsimp only [k]; ring
  have hR5_eq : ((((32 + s4 * 16) + b0) + a2 * 224) + a3 * 576) / 128 = r5 := by
    dsimp only [r5]; clear * - hb ha2 ha3 ha24 hs4; omega
  have hR_top : (((((((32 + s4 * 16) + b0) + a2 * 224) + q * 1024) + a3 * 576) + a1 * 128)) / 32768 = 0 := by clear * - hq hb ha1 ha2 ha3 ha24 hs4; omega
  have hR_top_add : (3 : ℤ) + 0 = 3 := rfl
  clear_value k r5
  rw [hS3_eq, hR5_eq, hb0_d16, hb0_m16, hR_top, hR_top_add]
  have hS3_top : (98304 + 1024 * q + 16 * k + b0) / 32768 = 3 := by clear * - hq hb hk_b; omega
  have hS3_row : ((98304 + 1024 * q + 16 * k + b0) % 32768) / 128 = 8 * q + k / 8 := by clear * - hq hb hk_b; omega
  have hS3_m16 : (98304 + 1024 * q + 16 * k + b0) % 16 = b0 := by clear * - hq hb hk_b; omega
  have hS3_d16 : ((98304 + 1024 * q + 16 * k + b0) / 16) % 8 = k % 8 := by clear * - hq hb hk_b; omega
  have hS3_d128 : ((98304 + 1024 * q + 16 * k + b0) / 128) % 8 = k / 8 := by clear * - hq hb hk_b; omega
  have hR6_eq : ((r5 + q * 8) + a1) % 256 = 8 * q + (r5 + a1) := by clear * - hq hm hr9_eq; omega
  have h2q : (((((2 + s4) + a2 * 6) + 0) / 4 + (2 * q + a3)) + (r5 + a1) / 4) % 2 = (((((2 + s4) + a2 * 6) + 0) / 4 + a3) + (r5 + a1) / 4) % 2 := by clear * - q a1 a2 a3 s4 r5; omega
  rw [hS3_top, hS3_row, hS3_m16, hS3_d16, hS3_d128, hR6_eq, h2q]
  have h_row_eq : k / 8 = r5 + a1 := by
    simp only [hk_def, hr5_def, ha1_def, ha2_def, ha3_def, ha24_def, hs4_def]; exact h_b90_row_1 m hm.1 hm.2
  rw [h_row_eq]
  refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  congr 1; simp only [List.cons.injEq, and_true]
  refine ⟨by ring, ?_⟩
  have h_swiz : (16 : ℤ) * (((k % 8 + (r5 + a1)) % 2 + 2 * ((k % 8 / 2 + (r5 + a1) / 2) % 2)) +
      4 * ((k % 8 / 4 + (r5 + a1) / 4) % 2)) =
      ((((1 + a2 * 3 + a3 * 2 + (s4 + 0) / 2) % 4 + (r5 + a1) / 2 % 4) % 2) * 32) +
      (((((2 + s4 + a2 * 6 + 0) + a3 * 4) % 8 + (r5 + a1) % 8) % 2) * 16) +
      ((((2 + s4 + a2 * 6 + 0) / 4 + a3 + (r5 + a1) / 4) % 2) * 64) := by
    rw [hk_def, hr5_def, ha1_def, ha2_def, ha3_def, hs4_def]; exact h_b90_swiz_1 m hm.1 hm.2
  linarith [h_swiz]

/-- Spec stage 2: `spec.decide` -/
private lemma stage_s_2 :
    (let _s0 : ℤ := (ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ)));
    let _s1 : ℤ := (_s0 / (256 : ℤ));
    let _s2 : ℤ := (_s1 * (8 : ℤ));
    let _s3 : ℤ := ((_s0 % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - _s2))));
    let _s4 : ℤ := ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ));
    let _s5 : ℤ := ((((32 : ℤ) + (_s4 * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ)));
    let _s6 : ℤ := ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ));
    let _s7 : ℤ := ((_s5 + _s6) / (128 : ℤ));
    let _s8 : ℤ := (((_s7 + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (8 : ℤ))) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (256 : ℤ));
    let _s9 : ℤ := (((_s2 + _s3) * (256 : ℤ)) + _s8);
    let _p10 : Prop := (_s9 < e_sz_M);
    let _s11 : ℤ := (_s7 + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)));
    let _s12 : ℤ := ((((2 : ℤ) + _s4) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (6 : ℤ))) + (((boxElem) % (16 : ℤ)) / (16 : ℤ)));
    (if ((((0 : ℤ) ≤ _s9) ∧ _p10) ∧ ((((3 : ℤ) + ((((_s5 + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (1024 : ℤ))) + _s6) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (128 : ℤ))) / (32768 : ℤ))) = (3 : ℤ)) ∧ _p10)) then (e_input_codes_problem_a [(((_s3 * (256 : ℤ)) + (_s1 * (2048 : ℤ))) + _s8), ((((((((((((1 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (3 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((_s4 + (((boxElem) % (16 : ℤ)) / (16 : ℤ))) / (2 : ℤ))) % (4 : ℤ)) + ((_s11 / (2 : ℤ)) % (4 : ℤ))) % (2 : ℤ)) * (32 : ℤ)) + (((((_s12 + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) % (8 : ℤ)) + (_s11 % (8 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + (((boxElem) % (16 : ℤ)) % (16 : ℤ))) + ((((3 : ℤ) + (iter_1 * (4 : ℤ))) % (32 : ℤ)) * (128 : ℤ))) + (((((_s12 / (4 : ℤ)) + (((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + (_s11 / (4 : ℤ))) % (2 : ℤ)) * (64 : ℤ)))]) else (((0 : ℤ)) : ℝ))) =
    (if ((((((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (8 : ℤ))) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (256 : ℤ))) < e_sz_M) ∧ (((((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (8 : ℤ))) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (256 : ℤ))) < e_sz_M)) then (e_input_codes_problem_a [((((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ))) + (((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (8 : ℤ))) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (256 : ℤ))), ((((((((((((1 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (3 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) + (((boxElem) % (16 : ℤ)) / (16 : ℤ))) / (2 : ℤ))) % (4 : ℤ)) + (((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) / (2 : ℤ)) % (4 : ℤ))) % (2 : ℤ)) * (32 : ℤ)) + (((((((((2 : ℤ) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (6 : ℤ))) + (((boxElem) % (16 : ℤ)) / (16 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) % (8 : ℤ)) + ((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (8 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + (((boxElem) % (16 : ℤ)) % (16 : ℤ))) + ((((3 : ℤ) + (iter_1 * (4 : ℤ))) % (32 : ℤ)) * (128 : ℤ))) + (((((((((2 : ℤ) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (6 : ℤ))) + (((boxElem) % (16 : ℤ)) / (16 : ℤ))) / (4 : ℤ)) + (((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) / (4 : ℤ))) % (2 : ℤ)) * (64 : ℤ)))]) else (((0 : ℤ)) : ℝ)) := by
  recon_apply_decides [obl_decide_14 H, obl_decide_15 H]

/-- Spec stage 3: `norm.r0.init` -/
private lemma stage_s_3 :
    (if ((((((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (8 : ℤ))) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (256 : ℤ))) < e_sz_M) ∧ (((((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (8 : ℤ))) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (256 : ℤ))) < e_sz_M)) then (e_input_codes_problem_a [((((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ))) + (((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (8 : ℤ))) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (256 : ℤ))), ((((((((((((1 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (3 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) + (((boxElem) % (16 : ℤ)) / (16 : ℤ))) / (2 : ℤ))) % (4 : ℤ)) + (((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) / (2 : ℤ)) % (4 : ℤ))) % (2 : ℤ)) * (32 : ℤ)) + (((((((((2 : ℤ) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (6 : ℤ))) + (((boxElem) % (16 : ℤ)) / (16 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) % (8 : ℤ)) + ((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (8 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + (((boxElem) % (16 : ℤ)) % (16 : ℤ))) + ((((3 : ℤ) + (iter_1 * (4 : ℤ))) % (32 : ℤ)) * (128 : ℤ))) + (((((((((2 : ℤ) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (6 : ℤ))) + (((boxElem) % (16 : ℤ)) / (16 : ℤ))) / (4 : ℤ)) + (((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) / (4 : ℤ))) % (2 : ℤ)) * (64 : ℤ)))]) else (((0 : ℤ)) : ℝ)) =
    (if (((((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (8 : ℤ))) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (256 : ℤ))) < e_sz_M) then (e_input_codes_problem_a [((((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ))) + (((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (8 : ℤ))) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (256 : ℤ))), ((((((((((((1 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (3 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) + (((boxElem) % (16 : ℤ)) / (16 : ℤ))) / (2 : ℤ))) % (4 : ℤ)) + (((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) / (2 : ℤ)) % (4 : ℤ))) % (2 : ℤ)) * (32 : ℤ)) + (((((((((2 : ℤ) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (6 : ℤ))) + (((boxElem) % (16 : ℤ)) / (16 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) % (8 : ℤ)) + ((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (8 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + (((boxElem) % (16 : ℤ)) % (16 : ℤ))) + ((((3 : ℤ) + (iter_1 * (4 : ℤ))) % (32 : ℤ)) * (128 : ℤ))) + (((((((((2 : ℤ) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (6 : ℤ))) + (((boxElem) % (16 : ℤ)) / (16 : ℤ))) / (4 : ℤ)) + (((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) / (4 : ℤ))) % (2 : ℤ)) * (64 : ℤ)))]) else (((0 : ℤ)) : ℝ)) := by
  exact if_congr ⟨And.left, fun h => ⟨h, h⟩⟩ rfl rfl

/-- Spec stage 4: `norm.r0.a.rules_cf` -/
private lemma stage_s_4 :
    (if (((((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (8 : ℤ))) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (256 : ℤ))) < e_sz_M) then (e_input_codes_problem_a [((((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ))) + (((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (8 : ℤ))) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (256 : ℤ))), ((((((((((((1 : ℤ) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (3 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (2 : ℤ))) + ((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) + (((boxElem) % (16 : ℤ)) / (16 : ℤ))) / (2 : ℤ))) % (4 : ℤ)) + (((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) / (2 : ℤ)) % (4 : ℤ))) % (2 : ℤ)) * (32 : ℤ)) + (((((((((2 : ℤ) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (6 : ℤ))) + (((boxElem) % (16 : ℤ)) / (16 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (4 : ℤ))) % (8 : ℤ)) + ((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (8 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + (((boxElem) % (16 : ℤ)) % (16 : ℤ))) + ((((3 : ℤ) + (iter_1 * (4 : ℤ))) % (32 : ℤ)) * (128 : ℤ))) + (((((((((2 : ℤ) + ((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (6 : ℤ))) + (((boxElem) % (16 : ℤ)) / (16 : ℤ))) / (4 : ℤ)) + (((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) + ((((((((32 : ℤ) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) / (128 : ℤ)) + (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) / (4 : ℤ))) % (2 : ℤ)) * (64 : ℤ)))]) else (((0 : ℤ)) : ℝ)) =
    (if (((((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + ((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) % (256 : ℤ))) < e_sz_M) then (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)))), ((((boxElem) % (32 : ℤ)) + ((((3 : ℤ) + (iter_1 * (4 : ℤ))) % (32 : ℤ)) * (128 : ℤ))) + (32 : ℤ))]) else (((0 : ℤ)) : ℝ)) := by
  recon_apply_rules [rule_step_11 H, rule_step_12 H, rule_step_13 H, rule_step_14 H, rule_step_15 H, rule_step_16 H, rule_step_17 H, rule_step_18 H, rule_step_19 H]

/-- Spec stage 5: `norm.r0.a.normal_cf` -/
private lemma stage_s_5 :
    (if (((((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + ((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) % (256 : ℤ))) < e_sz_M) then (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)))), ((((boxElem) % (32 : ℤ)) + ((((3 : ℤ) + (iter_1 * (4 : ℤ))) % (32 : ℤ)) * (128 : ℤ))) + (32 : ℤ))]) else (((0 : ℤ)) : ℝ)) =
    (if (((((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + ((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) % (256 : ℤ))) < e_sz_M) then (e_input_codes_problem_a [(((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ))), ((((boxElem) % (32 : ℤ)) + ((((3 : ℤ) + (iter_1 * (4 : ℤ))) % (32 : ℤ)) * (128 : ℤ))) + (32 : ℤ))]) else (((0 : ℤ)) : ℝ)) := by
  recon_stage_normal

/-- Spec stage 6: `norm.r0.a.rules0` -/
private lemma stage_s_6 :
    (if (((((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + ((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) % (256 : ℤ))) < e_sz_M) then (e_input_codes_problem_a [(((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) + (((ctaidX + ((iter_0 + (iter_1 / (8 : ℤ))) * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ))), ((((boxElem) % (32 : ℤ)) + ((((3 : ℤ) + (iter_1 * (4 : ℤ))) % (32 : ℤ)) * (128 : ℤ))) + (32 : ℤ))]) else (((0 : ℤ)) : ℝ)) =
    (if (((((((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (((((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)) + (((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)))), ((((boxElem) % (32 : ℤ)) + (416 : ℤ)) + (iter_1 * (512 : ℤ)))]) else (((0 : ℤ)) : ℝ)) := by
  recon_apply_rules [rule_step_20 H, rule_step_21 H, rule_step_22 H, rule_step_23 H, rule_step_24 H]

/-- Spec stage 7: `norm.r0.a.normal0` -/
private lemma stage_s_7 :
    (if (((((((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (((((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)) + (((ctaidX + ((iter_0 + (0 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)))), ((((boxElem) % (32 : ℤ)) + (416 : ℤ)) + (iter_1 * (512 : ℤ)))]) else (((0 : ℤ)) : ℝ)) =
    (if (((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (e_input_codes_problem_a [(((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ))) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))), (((iter_1 * (512 : ℤ)) + ((boxElem) % (32 : ℤ))) + (416 : ℤ))]) else (((0 : ℤ)) : ℝ)) := by
  recon_stage_normal

/-- Spec stage 8: `norm.r0.a.rules1` -/
private lemma stage_s_8 :
    (if (((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (e_input_codes_problem_a [(((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ))) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))), (((iter_1 * (512 : ℤ)) + ((boxElem) % (32 : ℤ))) + (416 : ℤ))]) else (((0 : ℤ)) : ℝ)) =
    (if (((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)))), ((((boxElem) % (32 : ℤ)) + (416 : ℤ)) + (iter_1 * (512 : ℤ)))]) else (((0 : ℤ)) : ℝ)) := by
  recon_apply_rules [rule_step_25 H]

/-- Spec stage 9: `norm.r0.a.normal1` -/
private lemma stage_s_9 :
    (if (((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)))), ((((boxElem) % (32 : ℤ)) + (416 : ℤ)) + (iter_1 * (512 : ℤ)))]) else (((0 : ℤ)) : ℝ)) =
    (if (((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (e_input_codes_problem_a [(((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ))) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))), (((iter_1 * (512 : ℤ)) + ((boxElem) % (32 : ℤ))) + (416 : ℤ))]) else (((0 : ℤ)) : ℝ)) := by
  recon_stage_normal

/-- Spec stage 10: `align` -/
private lemma stage_s_10 :
    (if (((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (e_input_codes_problem_a [(((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ))) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))), (((iter_1 * (512 : ℤ)) + ((boxElem) % (32 : ℤ))) + (416 : ℤ))]) else (((0 : ℤ)) : ℝ)) =
    (if (((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ))), (((iter_1 * (512 : ℤ)) + ((boxElem) % (32 : ℤ))) + (416 : ℤ))]) else (((0 : ℤ)) : ℝ)) := by
  recon_apply_align [obl_align_16 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    (if (((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((cut_136 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ))), (((iter_1 * (512 : ℤ)) + ((boxElem) % (32 : ℤ))) + (416 : ℤ))]) else (((0 : ℤ)) : ℝ)) =
    (let _s0 : ℤ := ((((iter_1 * (4 : ℤ)) + (iter_0 * (32 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ));
    let _s1 : ℤ := (ctaidX + ((_s0 / (32 : ℤ)) * (148 : ℤ)));
    let _s2 : ℤ := ((_s1 / (256 : ℤ)) * (8 : ℤ));
    let _s3 : ℤ := ((((((((98336 : ℤ) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (128 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (1024 : ℤ))) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ));
    let _s4 : ℤ := (((_s2 + ((_s1 % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - _s2))))) * (256 : ℤ)) + ((_s3 % (32768 : ℤ)) / (128 : ℤ)));
    let _s5 : ℤ := ((_s3 / (16 : ℤ)) % (8 : ℤ));
    let _s6 : ℤ := ((_s3 / (128 : ℤ)) % (8 : ℤ));
    (if ((((0 : ℤ) ≤ _s4) ∧ (_s4 < e_sz_M)) ∧ (((_s3 / (32768 : ℤ)) = (_s0 % (4 : ℤ))) ∧ (_s4 < e_sz_M))) then (e_input_codes_problem_a [_s4, (((_s0 % (32 : ℤ)) * (128 : ℤ)) + (((16 : ℤ) * ((((_s5 + _s6) % (2 : ℤ)) + ((2 : ℤ) * (((_s5 / (2 : ℤ)) + (_s6 / (2 : ℤ))) % (2 : ℤ)))) + ((4 : ℤ) * (((_s5 / (4 : ℤ)) + (_s6 / (4 : ℤ))) % (2 : ℤ))))) + (_s3 % (16 : ℤ))))]) else (((0 : ℤ)) : ℝ))) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans ((stage_s_5 H).trans ((stage_s_6 H).trans ((stage_s_7 H).trans ((stage_s_8 H).trans ((stage_s_9 H).trans (stage_s_10 H))))))))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if (((((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) < tmapDim_64_1) then (e_input_codes_problem_a [(((toSigned .w32 (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) + (((toSigned .w32 (((cut_136 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (256 : ℤ))), (((416 : ℤ) + ((boxElem) % (32 : ℤ))) + (((toSigned .w32 ((iter_1) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)))]) else (((0 : ℤ)) : ℝ)) =
    (let _s0 : ℤ := ((((iter_1 * (4 : ℤ)) + (iter_0 * (32 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ));
    let _s1 : ℤ := (ctaidX + ((_s0 / (32 : ℤ)) * (148 : ℤ)));
    let _s2 : ℤ := ((_s1 / (256 : ℤ)) * (8 : ℤ));
    let _s3 : ℤ := ((((((((98336 : ℤ) + ((boxElem) % (16 : ℤ))) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (128 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ)) * (1024 : ℤ))) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ));
    let _s4 : ℤ := (((_s2 + ((_s1 % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - _s2))))) * (256 : ℤ)) + ((_s3 % (32768 : ℤ)) / (128 : ℤ)));
    let _s5 : ℤ := ((_s3 / (16 : ℤ)) % (8 : ℤ));
    let _s6 : ℤ := ((_s3 / (128 : ℤ)) % (8 : ℤ));
    (if ((((0 : ℤ) ≤ _s4) ∧ (_s4 < e_sz_M)) ∧ (((_s3 / (32768 : ℤ)) = (_s0 % (4 : ℤ))) ∧ (_s4 < e_sz_M))) then (e_input_codes_problem_a [_s4, (((_s0 % (32 : ℤ)) * (128 : ℤ)) + (((16 : ℤ) * ((((_s5 + _s6) % (2 : ℤ)) + ((2 : ℤ) * (((_s5 / (2 : ℤ)) + (_s6 / (2 : ℤ))) % (2 : ℤ)))) + ((4 : ℤ) * (((_s5 / (4 : ℤ)) + (_s6 / (4 : ℤ))) % (2 : ℤ))))) + (_s3 % (16 : ℤ))))]) else (((0 : ℤ)) : ℝ))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.const (140737488355328)
  let n2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n0 n1
  let n3 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n6 : SymTerm := SymTerm.const (2147483648)
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n5 n6
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n7
  let n9 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 0)
  let n10 : SymTerm := SymTerm.const (18446744073709551616)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n9 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 136 (PtxSem.Semantics.Width.w32)) n8 n11
  let n13 : SymTerm := SymTerm.const (256)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n12 n13
  let n15 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.boxElem)
  let n16 : SymTerm := SymTerm.const (5)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n15 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n14 n17
  let n19 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tmapDim 64 1)
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n18 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n17 n14
  let n22 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 1)
  let n23 : SymTerm := SymTerm.const (512)
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n22 n23
  let n25 : SymTerm := SymTerm.const (31)
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n15 n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n24 n26
  let n28 : SymTerm := SymTerm.const (416)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n27 n28
  let n30 : SymTerm := SymTerm.const (0)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n29 n30
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n21 n31
  let n33 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.codes.problem.a" (PtxSem.Symbolic.SpecElemTy.real)) n32
  let n34 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n30
  let n35 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n20 n33 n34
  n35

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
  let n21 : SymTerm := SymTerm.const (5)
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
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 136 (PtxSem.Semantics.Width.w32)) n32 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n35 n5
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n22 n36
  let n38 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 1)
  let n39 : SymTerm := SymTerm.const (512)
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n38 n39
  let n41 : SymTerm := SymTerm.const (31)
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n20 n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n40 n42
  let n44 : SymTerm := SymTerm.const (416)
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n43 n44
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n45 n10
  let n47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n37 n46
  let n48 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.codes.problem.a" (PtxSem.Symbolic.SpecElemTy.real)) n47
  let n49 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n10
  let n50 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n24 n48 n49
  n50

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_acd59b00c3.Functional.Buf90_Write13_Site588_E0
