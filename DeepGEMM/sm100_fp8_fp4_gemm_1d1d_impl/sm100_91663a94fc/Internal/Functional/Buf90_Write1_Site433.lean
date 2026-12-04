import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 90 write 1 (site 433): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 3
- Kernel steps: 94, Spec steps: 45, Join steps: 3
- Replay plan: 40 obligations, 68 condRules, 5 kernel stages, 11 spec stages -/

namespace DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_91663a94fc.Functional.Buf90_Write1_Site433
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (iter_0 iter_1 boxElem ctaidZ ctaidX ctaidY tmapDim_64_1 p_8 tid tmapStride_64_1 tmapBase_64 tmapDim_64_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_64_0 var_PtxSem_Symbolic_Var_tmapBox_64_1 var_PtxSem_Symbolic_Var_tmapSwizzle_64 : ℤ)
    (e_input_codes_problem_a : List ℤ → ℝ)
    (e_sz_M : ℤ)
    (cut_129 : ℤ → ℤ → ℤ)
    (decodeBits : ℤ → ℝ) : Prop where
  h_e_sz_M_nonneg : (0 : ℤ) ≤ e_sz_M
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  htid_guard : tid % (256 : ℤ) = (32 : ℤ)
  h_boxElem_lo : (0 : ℤ) ≤ boxElem
  h_boxElem_hi : boxElem < 4096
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
  h_guard_0 : (¬ (ctaidX ≥ ((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))))
  h_guard_1 : (¬ ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) = (2 : ℤ)))
  h_guard_2 : ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) = (1 : ℤ))
  h_guard_3 : (¬ ((toSigned .w32 ((if (((tid) % (32 : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)))) = (0 : ℤ)))
  h_guard_4 : (let _s0 : ℤ := (((iter_1 * (4 : ℤ)) + (iter_0 * (32 : ℤ))) % (18446744073709551616 : ℤ));
    let _s1 : ℤ := (((_s0 / (32 : ℤ)) * (148 : ℤ)) + ctaidX);
    let _s2 : ℤ := (_s1 / (256 : ℤ));
    let _s3 : ℤ := ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) + ((((_s1 % (256 : ℤ)) % (min ((16 : ℤ)) ((((e_sz_M + (127 : ℤ)) / (128 : ℤ)) - (_s2 * (16 : ℤ)))))) + ((_s2 * (16 : ℤ)) % (18446744073709551616 : ℤ))) * (128 : ℤ)));
    let _p4 : Prop := (_s3 < e_sz_M);
    let _p5 : Prop := (((Int.tmod (((((Int.tmod (((iter_0 * (2 : ℤ)) % (4294967296 : ℤ))) ((3 : ℤ))) % (4294967296 : ℤ)) + ((Int.tmod (iter_1) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) ((3 : ℤ))) % (4294967296 : ℤ)) = (_s0 % (3 : ℤ)));
    (((((0 : ℤ) ≤ _s3) ∧ _p4) ∧ (_p5 ∧ _p4)) ∨ (_p5 ∧ (e_sz_M ≤ _s3))))
  h_guard_5 : ((0 : ℤ) ≤ iter_1)
  h_guard_6 : (iter_1 < (8 : ℤ))
  h_guard_7 : ((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)))))
  h_guard_8 : ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))
  h_guard_9 : ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))
  h_guard_10 : ((0 : ℤ) ≤ iter_0)
  h_guard_11 : (iter_0 < ((((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))
  h_inView_0 : ((0 : ℤ) ≤ ((((((((((boxElem) % (16 : ℤ)) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (128 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (1024 : ℤ))) + ((if (((Int.tmod (((((Int.tmod (((iter_0 * (2 : ℤ)) % (4294967296 : ℤ))) ((3 : ℤ))) % (4294967296 : ℤ)) + ((Int.tmod (iter_1) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) ((3 : ℤ))) % (4294967296 : ℤ)) < (3 : ℤ)) then ((((Int.tmod (((((Int.tmod (((iter_0 * (2 : ℤ)) % (4294967296 : ℤ))) ((3 : ℤ))) % (4294967296 : ℤ)) + ((Int.tmod (iter_1) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) ((3 : ℤ))) % (4294967296 : ℤ)) * (16384 : ℤ)) + (32768 : ℤ)) else (0 : ℤ)) + (32 : ℤ))) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) - (32768 : ℤ)))
  h_inView_1 : (((((((((((boxElem) % (16 : ℤ)) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (128 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (1024 : ℤ))) + ((if (((Int.tmod (((((Int.tmod (((iter_0 * (2 : ℤ)) % (4294967296 : ℤ))) ((3 : ℤ))) % (4294967296 : ℤ)) + ((Int.tmod (iter_1) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) ((3 : ℤ))) % (4294967296 : ℤ)) < (3 : ℤ)) then ((((Int.tmod (((((Int.tmod (((iter_0 * (2 : ℤ)) % (4294967296 : ℤ))) ((3 : ℤ))) % (4294967296 : ℤ)) + ((Int.tmod (iter_1) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) ((3 : ℤ))) % (4294967296 : ℤ)) * (16384 : ℤ)) + (32768 : ℤ)) else (0 : ℤ)) + (32 : ℤ))) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) - (32768 : ℤ)) < (49152 : ℤ))
  h_inView_2 : ((0 : ℤ) ≤ (((iter_1 * (4 : ℤ)) + (iter_0 * (32 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_3 : ((((iter_1 * (4 : ℤ)) + (iter_0 * (32 : ℤ))) % (18446744073709551616 : ℤ)) < (206158430208 : ℤ))
  h_assert_0 : ((0 : ℤ) ≤ (cut_129 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))))
  h_assert_1 : ((cut_129 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) < (4294967296 : ℤ))
  h_assert_2 : ((if ((2147483648 : ℤ) ≤ (cut_129 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then ((cut_129 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) - (4294967296 : ℤ)) else (cut_129 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (16 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((16 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (16 : ℤ))))))))
  h_assert_3 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ∧ (((((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((0 : ℤ) ≤ (if ((2147483648 : ℤ) ≤ (cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))))
  h_assert_4 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ∧ (((((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((if ((2147483648 : ℤ) ≤ (cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) < ((p_8 + (127 : ℤ)) / (128 : ℤ))))
  h_assert_5 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ∧ (((((toSigned .w64 (((toSigned .w32 (((-(((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)))) + (1 : ℤ)) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (1 : ℤ)) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 ((((1 : ℤ) - (toSigned .w32 (((-(((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)))) + (1 : ℤ)) % (4294967296 : ℤ)))) % (18446744073709551616 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((toSigned .w32 (((-(((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)))) + (1 : ℤ)) % (4294967296 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) - (toSigned .w32 (((-(((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)))) + (1 : ℤ)) % (4294967296 : ℤ)))))) % (18446744073709551616 : ℤ)))) ≤ (2147483647 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((1 : ℤ) - (toSigned .w32 (((-(((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)))) + (1 : ℤ)) % (4294967296 : ℤ)))) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((0 : ℤ) ≤ (if ((2147483648 : ℤ) ≤ (cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))))
  h_assert_6 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ∧ (((((toSigned .w64 (((toSigned .w32 (((-(((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)))) + (1 : ℤ)) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (1 : ℤ)) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 ((((1 : ℤ) - (toSigned .w32 (((-(((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)))) + (1 : ℤ)) % (4294967296 : ℤ)))) % (18446744073709551616 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((toSigned .w32 (((-(((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)))) + (1 : ℤ)) % (4294967296 : ℤ))) + ((1 : ℤ) * ((1 : ℤ) - (toSigned .w32 (((-(((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)))) + (1 : ℤ)) % (4294967296 : ℤ)))))) % (18446744073709551616 : ℤ)))) ≤ (2147483647 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((1 : ℤ) - (toSigned .w32 (((-(((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)))) + (1 : ℤ)) % (4294967296 : ℤ)))) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((if ((2147483648 : ℤ) ≤ (cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) < ((p_8 + (127 : ℤ)) / (128 : ℤ))))
  h_assert_7 : ((0 : ℤ) ≤ (cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))))
  h_assert_8 : ((cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) < (4294967296 : ℤ))
  h_assert_9 : ((if ((2147483648 : ℤ) ≤ (cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ))))) then ((cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) - (4294967296 : ℤ)) else (cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ))))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (16 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((16 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (16 : ℤ))))))))
  h_assert_10 : ((0 : ℤ) ≤ (cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))
  h_assert_11 : ((cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) < (4294967296 : ℤ))
  h_assert_12 : ((if ((2147483648 : ℤ) ≤ (cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (16 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((16 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (16 : ℤ))))))))
  h_assert_13 : ((((cut_129 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_129 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (16 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((16 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (16 : ℤ))))))))
  h_assert_14 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))))) ∨ ((0 : ℤ) ≤ (((cut_129 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_129 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0)))) then (0 : ℤ) else (4294967296 : ℤ)))))
  h_assert_15 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))))) ∨ ((((cut_129 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_129 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0)))) then (0 : ℤ) else (4294967296 : ℤ))) < ((p_8 + (127 : ℤ)) / (128 : ℤ))))
  h_assert_16 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ∧ (((toSigned .w64 (((toSigned .w32 (((1 : ℤ) - ((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (1 : ℤ)) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < (((2 : ℤ) - (toSigned .w32 (((1 : ℤ) - ((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (4294967296 : ℤ)))) % (18446744073709551616 : ℤ))))))) ∨ ((0 : ℤ) ≤ (((cut_129 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_129 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0)))) then (0 : ℤ) else (4294967296 : ℤ)))))
  h_assert_17 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ)))) ∧ (((toSigned .w64 (((toSigned .w32 (((1 : ℤ) - ((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (1 : ℤ)) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < (((2 : ℤ) - (toSigned .w32 (((1 : ℤ) - ((((((((((((((p_8 + (127 : ℤ)) % (4294967296 : ℤ))) / (128 : ℤ)) * (16 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (4294967296 : ℤ)))) % (18446744073709551616 : ℤ))))))) ∨ ((((cut_129 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_129 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0)))) then (0 : ℤ) else (4294967296 : ℤ))) < ((p_8 + (127 : ℤ)) / (128 : ℤ))))
  h_assert_18 : ((((cut_129 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0))) - (4294967296 : ℤ)) + (if ((2147483648 : ℤ) ≤ (cut_129 (((((ctaidZ * (140737488355328 : ℤ)) + (ctaidY * (2147483648 : ℤ))) + ctaidX) % (18446744073709551616 : ℤ))) (((18446744073709551616 : ℤ) * iter_0)))) then (0 : ℤ) else (4294967296 : ℤ))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (16 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((16 : ℤ)) ((((p_8 + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (16 : ℤ))))))))
  h_pre_0 : (p_8 = e_sz_M)
  h_pre_1 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (148 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (1 : ℤ)))))
  h_pre_2 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_3 : ((0 : ℤ) < p_8)
  h_pre_4 : (p_8 < (2147483648 : ℤ))
  h_pre_5 : (ntidX = (256 : ℤ))
  h_pre_6 : (ntidY = (1 : ℤ))
  h_pre_7 : (ntidZ = (1 : ℤ))
  h_pre_8 : (var_PtxSem_Symbolic_Var_tmapBox_64_0 = (128 : ℤ))
  h_pre_9 : (var_PtxSem_Symbolic_Var_tmapBox_64_1 = (128 : ℤ))
  h_pre_10 : ((if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (0 : ℤ)) then (0 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (1 : ℤ)) then (32 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (2 : ℤ)) then (64 : ℤ) else (128 : ℤ)))) = (128 : ℤ))
  h_pre_11 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_M), (∀ j_1 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((((128 : ℤ) = var_PtxSem_Symbolic_Var_tmapBox_64_0) ∧ ((128 : ℤ) = var_PtxSem_Symbolic_Var_tmapBox_64_1)) ∧ (((128 : ℤ) = (if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (0 : ℤ)) then (0 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (1 : ℤ)) then (32 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_64 = (2 : ℤ)) then (64 : ℤ) else (128 : ℤ))))) ∧ (((4096 : ℤ) = tmapDim_64_0) ∧ (e_sz_M = tmapDim_64_1))))))

private lemma h_fp8b_toSigned32_eq (x : ℤ) (hx0 : 0 ≤ x) (hx1 : x < 2147483648) :
    PtxSem.Semantics.toSigned .w32 (x % 4294967296) = x := by
  unfold PtxSem.Semantics.toSigned; simp only [PtxSem.Semantics.Width.bits]; omega

private lemma h_fp8b_toSigned64_eq (x : ℤ) (hx0 : 0 ≤ x) (hx1 : x < 9223372036854775808) :
    PtxSem.Semantics.toSigned .w64 x = x := by
  unfold PtxSem.Semantics.toSigned; simp only [PtxSem.Semantics.Width.bits]; omega

private lemma h_fp8b_stage_ne (x r1 r2 off S : ℤ)
    (hx : x = r1 * S + off - r2 * S)
    (hr1 : 0 ≤ r1 ∧ r1 < 3) (hr2 : 0 ≤ r2 ∧ r2 < 3) (hne : r1 ≠ r2)
    (hoff : 0 ≤ off ∧ off < S) (hS : 0 < S ∧ 3 * S < 4294967296) :
    ¬ ((x % 4294967296) < S) := by
  subst hx; obtain ⟨h10, h11⟩ := hr1; obtain ⟨h20, h21⟩ := hr2
  interval_cases r1 <;> interval_cases r2 <;> omega

private lemma h_fp8b_iter0_lt {iter_0 x : ℤ}
    (h : iter_0 < ((x % 4294967296) / 4 + 1) % 18446744073709551616) :
    iter_0 < 1073741825 := by omega

private lemma h_fp8b_tmod3_eq (x : ℤ) (hx0 : 0 ≤ x) : Int.tmod x 3 = x % 3 :=
  Int.tmod_eq_emod_of_nonneg hx0

private lemma h_fp8b_tm3_raw (x : ℤ) (h0 : 0 ≤ x) (h1 : x < 4294967296) :
    (Int.tmod (PtxSem.Semantics.toSigned .w64 x) 3) % 18446744073709551616 = x % 3 := by
  rw [h_fp8b_toSigned64_eq _ h0 (by omega), Int.tmod_eq_emod_of_nonneg h0]; omega

private lemma h_fp8b_tm3_u32 (x : ℤ) (h0 : 0 ≤ x) :
    (Int.tmod x 3) % 4294967296 = x % 3 := by
  rw [Int.tmod_eq_emod_of_nonneg h0]; omega

private lemma h_fp8b_stage_sum_eq (x y : ℤ) (hx0 : 0 ≤ x) (hx1 : x < 2147483648) (hy0 : 0 ≤ y) (hy1 : y < 16) :
    (Int.tmod (PtxSem.Semantics.toSigned .w64
      ((((Int.tmod (PtxSem.Semantics.toSigned .w64 ((x * 2) % 4294967296)) 3) % 18446744073709551616) +
        ((Int.tmod (PtxSem.Semantics.toSigned .w64 y) 3) % 18446744073709551616)) % 4294967296)) 3) % 18446744073709551616 =
    (x * 2 + y) % 3 := by
  have h1 : (x * 2) % 4294967296 = x * 2 := by omega
  rw [h1, h_fp8b_tm3_raw (x * 2) (by omega) (by omega), h_fp8b_tm3_raw y hy0 (by omega)]
  have h2 : ((x * 2) % 3 + y % 3) % 4294967296 = (x * 2) % 3 + y % 3 := by omega
  rw [h2, h_fp8b_tm3_raw _ (by omega) (by omega)]; omega

private lemma h_fp8b_stage_sum_add_eq (x y c : ℤ) (hx0 : 0 ≤ x) (hx1 : x < 2147483648) (hy0 : 0 ≤ y) (hy1 : y < 16) (hc0 : 0 ≤ c) (hc1 : c < 8) :
    (Int.tmod (PtxSem.Semantics.toSigned .w64
      (((((Int.tmod (PtxSem.Semantics.toSigned .w64 ((x * 2) % 4294967296)) 3) % 18446744073709551616) +
        ((Int.tmod (PtxSem.Semantics.toSigned .w64 y) 3) % 18446744073709551616)) + c) % 4294967296)) 3) % 18446744073709551616 =
    (x * 2 + y + c) % 3 := by
  have h1 : (x * 2) % 4294967296 = x * 2 := by omega
  rw [h1, h_fp8b_tm3_raw (x * 2) (by omega) (by omega), h_fp8b_tm3_raw y hy0 (by omega)]
  have h2 : ((x * 2) % 3 + y % 3 + c) % 4294967296 = (x * 2) % 3 + y % 3 + c := by omega
  rw [h2, h_fp8b_tm3_raw _ (by omega) (by omega)]; omega

private lemma h_fp8b_stage_sum2_add_eq (x y c : ℤ) (hx0 : 0 ≤ x) (hx1 : x < 2147483648) (hy0 : 0 ≤ y) (hy1 : y < 16) (hc0 : 0 ≤ c) (hc1 : c < 8) :
    (Int.tmod (PtxSem.Semantics.toSigned .w64
      ((((((Int.tmod (PtxSem.Semantics.toSigned .w64 ((x * 2) % 4294967296)) 3) % 18446744073709551616) +
        ((Int.tmod (PtxSem.Semantics.toSigned .w64 y) 3) % 18446744073709551616)) % 4294967296) + c) % 4294967296)) 3) % 18446744073709551616 =
    (x * 2 + y + c) % 3 := by
  have h1 : (x * 2) % 4294967296 = x * 2 := by omega
  rw [h1, h_fp8b_tm3_raw (x * 2) (by omega) (by omega), h_fp8b_tm3_raw y hy0 (by omega)]
  have h2 : ((x * 2) % 3 + y % 3) % 4294967296 = (x * 2) % 3 + y % 3 := by omega
  rw [h2]
  have h3 : ((x * 2) % 3 + y % 3 + c) % 4294967296 = (x * 2) % 3 + y % 3 + c := by omega
  rw [h3, h_fp8b_tm3_raw _ (by omega) (by omega)]; omega

private lemma h_fp8b_stage_tmod_u32_add (x y c : ℤ) (hx0 : 0 ≤ x) (hx1 : x < 2147483648) (hy0 : 0 ≤ y) (_hy1 : y < 16) (hc0 : 0 ≤ c) (hc1 : c < 8) :
    (Int.tmod (PtxSem.Semantics.toSigned .w64
      ((((((Int.tmod (PtxSem.Semantics.toSigned .w64 ((x * 2) % 4294967296)) 3) % 18446744073709551616) +
        ((Int.tmod y 3) % 4294967296)) % 4294967296) + c) % 4294967296)) 3) % 18446744073709551616 =
    (x * 2 + y + c) % 3 := by
  have h1 : (x * 2) % 4294967296 = x * 2 := by omega
  rw [h1, h_fp8b_tm3_raw (x * 2) (by omega) (by omega), h_fp8b_tm3_u32 y hy0]
  have h2 : ((x * 2) % 3 + y % 3) % 4294967296 = (x * 2) % 3 + y % 3 := by omega
  rw [h2]
  have h3 : ((x * 2) % 3 + y % 3 + c) % 4294967296 = (x * 2) % 3 + y % 3 + c := by omega
  rw [h3, h_fp8b_tm3_raw _ (by omega) (by omega)]; omega

private lemma h_fp8b_stage_tmod_u32 (x y : ℤ) (hx0 : 0 ≤ x) (hx1 : x < 2147483648) (hy0 : 0 ≤ y) (_hy1 : y < 16) :
    (Int.tmod (PtxSem.Semantics.toSigned .w64
      ((((Int.tmod (PtxSem.Semantics.toSigned .w64 ((x * 2) % 4294967296)) 3) % 18446744073709551616) +
        ((Int.tmod y 3) % 4294967296)) % 4294967296)) 3) % 18446744073709551616 =
    (x * 2 + y) % 3 := by
  have h1 : (x * 2) % 4294967296 = x * 2 := by omega
  rw [h1, h_fp8b_tm3_raw (x * 2) (by omega) (by omega), h_fp8b_tm3_u32 y hy0]
  have h2 : ((x * 2) % 3 + y % 3) % 4294967296 = (x * 2) % 3 + y % 3 := by omega
  rw [h2, h_fp8b_tm3_raw _ (by omega) (by omega)]; omega

private lemma h_fp8b_stage_nk_add (x y c : ℤ) (_hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (_hy1 : y < 16) (hc0 : 0 ≤ c) (hc1 : c < 8) :
    (Int.tmod (PtxSem.Semantics.toSigned .w64
      ((((((x * 2) % 3) + ((Int.tmod y 3) % 4294967296)) % 4294967296) + c) % 4294967296)) 3) % 18446744073709551616 =
    (x * 2 + y + c) % 3 := by
  rw [h_fp8b_tm3_u32 y hy0]
  have h2 : ((x * 2) % 3 + y % 3) % 4294967296 = (x * 2) % 3 + y % 3 := by omega
  rw [h2]
  have h3 : ((x * 2) % 3 + y % 3 + c) % 4294967296 = (x * 2) % 3 + y % 3 + c := by omega
  rw [h3, h_fp8b_tm3_raw _ (by omega) (by omega)]; omega

private lemma h_fp8b_stage_nk_add_comm (x y c : ℤ) (_hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (_hy1 : y < 16) (hc0 : 0 ≤ c) (hc1 : c < 8) :
    (Int.tmod (PtxSem.Semantics.toSigned .w64
      ((((((Int.tmod y 3) % 4294967296) + ((x * 2) % 3)) % 4294967296) + c) % 4294967296)) 3) % 18446744073709551616 =
    (x * 2 + y + c) % 3 := by
  rw [h_fp8b_tm3_u32 y hy0]
  have h2 : (y % 3 + (x * 2) % 3) % 4294967296 = y % 3 + (x * 2) % 3 := by omega
  rw [h2]
  have h3 : (y % 3 + (x * 2) % 3 + c) % 4294967296 = y % 3 + (x * 2) % 3 + c := by omega
  rw [h3, h_fp8b_tm3_raw _ (by omega) (by omega)]; omega

private lemma h_fp8b_stage_nk (x y : ℤ) (_hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (_hy1 : y < 16) :
    (Int.tmod (PtxSem.Semantics.toSigned .w64
      ((((x * 2) % 3) + ((Int.tmod y 3) % 4294967296)) % 4294967296)) 3) % 18446744073709551616 =
    (x * 2 + y) % 3 := by
  rw [h_fp8b_tm3_u32 y hy0]
  have h2 : ((x * 2) % 3 + y % 3) % 4294967296 = (x * 2) % 3 + y % 3 := by omega
  rw [h2, h_fp8b_tm3_raw _ (by omega) (by omega)]; omega

private lemma h_fp8b_stage_nk_comm (x y : ℤ) (_hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (_hy1 : y < 16) :
    (Int.tmod (PtxSem.Semantics.toSigned .w64
      ((((Int.tmod y 3) % 4294967296) + ((x * 2) % 3)) % 4294967296)) 3) % 18446744073709551616 =
    (x * 2 + y) % 3 := by
  rw [h_fp8b_tm3_u32 y hy0]
  have h2 : (y % 3 + (x * 2) % 3) % 4294967296 = y % 3 + (x * 2) % 3 := by omega
  rw [h2, h_fp8b_tm3_raw _ (by omega) (by omega)]; omega

private lemma h_fp8b_rawS_r (x y : ℤ) (hx0 : 0 ≤ x) (hx1 : x < 2147483648) (hy0 : 0 ≤ y) (_hy1 : y < 16) :
    (Int.tmod ((((Int.tmod ((x * 2) % 4294967296) 3) % 4294967296 + (Int.tmod y 3) % 4294967296) % 4294967296)) 3) % 4294967296 =
    (x * 2 + y) % 3 := by
  have h1 : (x * 2) % 4294967296 = x * 2 := by omega
  rw [h1, h_fp8b_tm3_u32 (x * 2) (by omega), h_fp8b_tm3_u32 y hy0]
  have h2 : ((x * 2) % 3 + y % 3) % 4294967296 = (x * 2) % 3 + y % 3 := by omega
  rw [h2, h_fp8b_tm3_u32 _ (by omega)]; omega

private lemma h_fp8b_cl_taut {P1 H1 P2 H2 P3 H3 : Prop} :
    (¬ ((P1 ∧ H1) ∨ (((H1 ∧ P2) ∧ H2) ∨ ((H1 ∧ P3) ∧ H3)))) ∨
    (((P1 ∧ H1) ∨ (((H1 ∧ P2) ∧ H2) ∧ ¬P1)) ∨ ((((H1 ∧ P3) ∧ H3) ∧ ¬P1) ∧ ¬(P2 ∧ H2))) := by tauto

private lemma h_fp8b_cl_neg_h1 {P1 H1 P2 H2 P3 H3 : Prop} (h : H1 → ¬P1) :
    (¬ ((P1 ∧ H1) ∨ (((H1 ∧ P2) ∧ H2) ∨ ((H1 ∧ P3) ∧ H3)))) ∨
    ((((H1 ∧ P2) ∧ H2) ∧ ¬P1) ∨ ((((H1 ∧ P3) ∧ H3) ∧ ¬P1) ∧ ¬(P2 ∧ H2))) := by tauto

private lemma h_fp8b_cl_neg {P Q R : Prop} (h : ¬P) :
    (¬ (P ∨ (Q ∨ R))) ∨ ((Q ∧ ¬P) ∨ ((R ∧ ¬P) ∧ ¬Q)) := by tauto

private lemma h_fp8b_stage_step1 (r S B : ℤ) (hr0 : 0 ≤ r) (hr1 : r < 3) :
    (if (if PtxSem.Semantics.toSigned .w32 r = 2 then (0 : ℤ) else (r + 1) % 4294967296) < 3 then
      (if PtxSem.Semantics.toSigned .w32 r = 2 then (0 : ℤ) else r * S + S) + B else 0) =
    ((r + 1) % 3) * S + B := by
  interval_cases r <;> (unfold PtxSem.Semantics.toSigned; simp only [PtxSem.Semantics.Width.bits]; norm_num; try ring)

private lemma h_fp8b_stage_step2 (r S B : ℤ) (hr0 : 0 ≤ r) (hr1 : r < 3) :
    let p4 : Prop := PtxSem.Semantics.toSigned .w32 r = 2
    let s5 : ℤ := if p4 then 0 else (r + 1) % 4294967296
    let p6 : Prop := PtxSem.Semantics.toSigned .w32 s5 = 2
    (if (if p6 then (0 : ℤ) else (s5 + 1) % 4294967296) < 3 then
      (if p6 then (0 : ℤ) else (if p4 then (0 : ℤ) else r * S + S) + S) + B else 0) =
    ((r + 2) % 3) * S + B := by
  dsimp only
  interval_cases r <;> (unfold PtxSem.Semantics.toSigned; simp only [PtxSem.Semantics.Width.bits]; norm_num; try ring)

private lemma h_fp8b_stage_step3 (r S B : ℤ) (hr0 : 0 ≤ r) (hr1 : r < 3) :
    let p4 : Prop := PtxSem.Semantics.toSigned .w32 r = 2
    let s5 : ℤ := if p4 then 0 else (r + 1) % 4294967296
    let p6 : Prop := PtxSem.Semantics.toSigned .w32 s5 = 2
    let s7 : ℤ := if p6 then 0 else (s5 + 1) % 4294967296
    let p8 : Prop := PtxSem.Semantics.toSigned .w32 s7 = 2
    (if (if p8 then (0 : ℤ) else (s7 + 1) % 4294967296) < 3 then
      (if p8 then (0 : ℤ) else (if p6 then (0 : ℤ) else (if p4 then (0 : ℤ) else r * S + S) + S) + S) + B else 0) =
    r * S + B := by
  dsimp only
  interval_cases r <;> (unfold PtxSem.Semantics.toSigned; simp only [PtxSem.Semantics.Width.bits]; norm_num; try ring)

private lemma h_fp8b_swiz_k_0 (m : ℤ) (hm0 : 0 ≤ m) (hm1 : m < 16) :
    let k : ℤ := ((m / 2) % 2) * 8 + (m / 4) * 18 + (m + m / 2) % 2
    (0 ≤ k ∧ k < 64) ∧ k / 8 = m / 2 ∧
    (((k % 8 + k / 8) % 2 + 2 * (((k % 8) / 2 + (k / 8) / 2) % 2)) +
      4 * (((k % 8) / 4 + (k / 8) / 4) % 2)) = m % 2 := by
  intro k; dsimp only [k]; interval_cases m <;> decide

private lemma h_fp8b_swiz_k_1 (m : ℤ) (hm0 : 0 ≤ m) (hm1 : m < 16) :
    let k : ℤ := ((m / 2) % 2) * 8 + ((m / 4) % 2) * 14 + (m / 8) * 36 + 2 + (m + m / 2) % 2
    (0 ≤ k ∧ k < 64) ∧ k / 8 = m / 2 ∧
    (((k % 8 + k / 8) % 2 + 2 * (((k % 8) / 2 + (k / 8) / 2) % 2)) +
      4 * (((k % 8) / 4 + (k / 8) / 4) % 2)) = m % 2 + 2 := by
  intro k; dsimp only [k]; interval_cases m <;> decide

private lemma h_fp8b_swiz_k_2 (m : ℤ) (hm0 : 0 ≤ m) (hm1 : m < 16) :
    let k : ℤ := ((m / 2) % 2) * 8 + ((m / 4) % 2) * 18 + (m / 8) * 28 + 4 + (m + m / 2) % 2
    (0 ≤ k ∧ k < 64) ∧ k / 8 = m / 2 ∧
    (((k % 8 + k / 8) % 2 + 2 * (((k % 8) / 2 + (k / 8) / 2) % 2)) +
      4 * (((k % 8) / 4 + (k / 8) / 4) % 2)) = m % 2 + 4 := by
  intro k; dsimp only [k]; interval_cases m <;> decide

private lemma h_fp8b_swiz_k_3 (m : ℤ) (hm0 : 0 ≤ m) (hm1 : m < 16) :
    let k : ℤ := ((m / 2) % 2) * 8 + (m / 4) * 14 + 6 + (m + m / 2) % 2
    (0 ≤ k ∧ k < 64) ∧ k / 8 = m / 2 ∧
    (((k % 8 + k / 8) % 2 + 2 * (((k % 8) / 2 + (k / 8) / 2) % 2)) +
      4 * (((k % 8) / 4 + (k / 8) / 4) % 2)) = m % 2 + 6 := by
  intro k; dsimp only [k]; interval_cases m <;> decide

private lemma h_fp8b_bv64_xor1 (x : ℤ) (h0 : 0 ≤ x) (h1 : x < 2) :
    (((BitVec.ofNat 64 ((x % 18446744073709551616).toNat) ^^^
       BitVec.ofNat 64 (((1 : ℤ) % 18446744073709551616).toNat)).toNat : ℤ)) = 1 - x := by
  interval_cases x <;> decide

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {iter_0 iter_1 boxElem ctaidZ ctaidX ctaidY tmapDim_64_1 p_8 tid tmapStride_64_1 tmapBase_64 tmapDim_64_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_64_0 var_PtxSem_Symbolic_Var_tmapBox_64_1 var_PtxSem_Symbolic_Var_tmapSwizzle_64 : ℤ}
  {e_input_codes_problem_a : List ℤ → ℝ}
  {e_sz_M : ℤ}
  {cut_129 : ℤ → ℤ → ℤ}
  {decodeBits : ℤ → ℝ}
  (H : CertHyps iter_0 iter_1 boxElem ctaidZ ctaidX ctaidY tmapDim_64_1 p_8 tid tmapStride_64_1 tmapBase_64 tmapDim_64_0 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_64_0 var_PtxSem_Symbolic_Var_tmapBox_64_1 var_PtxSem_Symbolic_Var_tmapSwizzle_64 e_input_codes_problem_a e_sz_M cut_129 decodeBits)
include H

private lemma h_cut_facts :
    ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ) =
      (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ∧
    (0 ≤ iter_0 ∧ iter_0 < 1073741825) ∧
    (0 < e_sz_M ∧ e_sz_M < 2147483648) ∧
    (tmapDim_64_1 = e_sz_M) ∧
    (0 ≤ cut_129 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) ∧
      cut_129 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) < (e_sz_M + 127) / 128) ∧
    (cut_129 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) =
      ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (16 : ℤ)) +
        (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) %
          (min ((16 : ℤ)) ((((e_sz_M + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (16 : ℤ)))))))) := by
  let K : ℤ := ((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))
  let T : ℤ := iter_0 * (18446744073709551616 : ℤ)
  have hK : K % 18446744073709551616 = K := by
    have := H.h_ctaidZ_lo; have := H.h_ctaidZ_hi
    have := H.h_ctaidX_lo; have := H.h_ctaidX_hi
    have := H.h_ctaidY_lo; have := H.h_ctaidY_hi
    dsimp only [K]; omega
  have hKcomm : (ctaidZ * 140737488355328) + ((ctaidY * 2147483648) + ctaidX) = K := by dsimp only [K]; ring
  have hTcomm : (0 : ℤ) + (18446744073709551616 : ℤ) * iter_0 = T := by dsimp only [T]; ring
  have hi0_b : 0 ≤ iter_0 ∧ iter_0 < 1073741825 := ⟨H.h_guard_10, h_fp8b_iter0_lt H.h_guard_11⟩
  have hp8 : p_8 = e_sz_M := H.h_pre_0
  have hM_lo : 0 < e_sz_M := by rw [← hp8]; exact H.h_pre_3
  have hM_hi : e_sz_M < 2147483648 := by rw [← hp8]; exact H.h_pre_4
  have htd : tmapDim_64_1 = e_sz_M := by
    have h := H.h_pre_11 0 (by rw [Finset.mem_Ico]; clear * - hM_lo; omega) 0 (by rw [Finset.mem_Ico]; omega)
    exact h.2.2.2.symm
  have hg := And.intro H.h_guard_0 (And.intro (And.intro (And.intro H.h_guard_7 H.h_guard_8) H.h_guard_9) (And.intro H.h_guard_10 H.h_guard_11))
  have h3 := H.h_assert_3.resolve_left (not_not.mpr hg)
  have h4 := H.h_assert_4.resolve_left (not_not.mpr hg)
  have ha0 := H.h_assert_0; have ha1 := H.h_assert_1; have ha2 := H.h_assert_2
  rw [hKcomm, hTcomm, hK] at h3 h4
  rw [show (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % 18446744073709551616 = K from hK] at ha0 ha1 ha2
  have hc_b : 0 ≤ cut_129 K T ∧ cut_129 K T < (e_sz_M + 127) / 128 := by
    rw [hp8] at h4
    set c : ℤ := cut_129 K T; clear_value c
    split_ifs at h3 h4 <;> clear * - ha0 ha1 h3 h4 hM_lo hM_hi <;> omega
  have hc_eq : cut_129 K T = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (16 : ℤ)) +
      (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) %
        (min ((16 : ℤ)) ((((e_sz_M + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (16 : ℤ))))))) := by
    rw [hp8] at ha2
    have hTdef : iter_0 * (18446744073709551616 : ℤ) = T := rfl
    rw [hTdef] at ha2
    rw [if_neg (by clear * - hc_b hM_hi; omega)] at ha2
    exact ha2
  exact ⟨hK, hi0_b, ⟨hM_lo, hM_hi⟩, htd, hc_b, hc_eq⟩


theorem milestone_kl_eq_normK :
    (let _s0 : ℤ := ((((Int.tmod ((toSigned .w64 (((((Int.tmod ((toSigned .w64 (((iter_0 * (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + ((Int.tmod ((toSigned .w64 (iter_1))) ((3 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ)) % (4294967296 : ℤ));
    let _s1 : ℤ := ((((_s0 + ((boxElem) % (32 : ℤ))) + ((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (32 : ℤ)) % (4294967296 : ℤ));
    let _s2 : ℤ := ((((Int.tmod ((toSigned .w64 (((iter_0 * (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + ((Int.tmod (((-1 : ℤ) + iter_1)) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ));
    let _p3 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (((_s2 + (1 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p4 : Prop := (_p3 ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)));
    let _s5 : ℤ := ((((Int.tmod ((toSigned .w64 (((iter_0 * (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + ((Int.tmod (((-2 : ℤ) + iter_1)) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ));
    let _p6 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (((_s5 + (1 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p7 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ _p6) ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)));
    let _s8 : ℤ := ((((Int.tmod ((toSigned .w64 (((iter_0 * (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + ((Int.tmod (((-3 : ℤ) + iter_1)) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ));
    let _p9 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ (((_s1 - (((Int.tmod ((toSigned .w64 (((_s8 + (1 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ))) ∧ ((0 : ℤ) ≤ ((-3 : ℤ) + iter_1)));
    let _p10 : Prop := (¬ _p3);
    let _p11 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (((_s2 + (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p12 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (((_s5 + (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p13 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ _p12) ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)));
    let _p14 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ (((_s1 - (((Int.tmod ((toSigned .w64 (((_s8 + (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ))) ∧ ((0 : ℤ) ≤ ((-3 : ℤ) + iter_1)));
    let _p15 : Prop := (¬ _p11);
    let _p16 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (_s2))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p17 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (((((Int.tmod ((toSigned .w64 (((iter_0 * (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + ((Int.tmod (((-2 : ℤ) + iter_1)) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p18 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ _p17) ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)));
    let _p19 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ (((_s1 - (((Int.tmod ((toSigned .w64 (((((Int.tmod ((toSigned .w64 (((iter_0 * (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + ((Int.tmod (((-3 : ℤ) + iter_1)) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ))) ∧ ((0 : ℤ) ≤ ((-3 : ℤ) + iter_1)));
    let _p20 : Prop := (¬ _p16);
    let _s21 : ℤ := (cut_129 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))));
    (if ((((¬ (_p4 ∨ (_p7 ∨ _p9))) ∨ ((_p4 ∨ (_p7 ∧ _p10)) ∨ ((_p9 ∧ _p10) ∧ (¬ (_p6 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1))))))) ∧ ((¬ ((_p11 ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + iter_1))) ∨ (_p13 ∨ _p14))) ∨ ((_p13 ∧ _p15) ∨ ((_p14 ∧ _p15) ∧ (¬ (_p12 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)))))))) ∧ ((¬ ((_p16 ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + iter_1))) ∨ (_p18 ∨ _p19))) ∨ ((_p18 ∧ _p20) ∨ ((_p19 ∧ _p20) ∧ (¬ (_p17 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)))))))) then (if ((((_s21 * (128 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) < tmapDim_64_1) then (e_input_codes_problem_a [((((toSigned .w32 ((_s21) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + ((toSigned .w32 (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((32 : ℤ) + ((boxElem) % (32 : ℤ))) + (((toSigned .w32 ((iter_1) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)))]) else ((((0 : ℤ)) : ℤ) : ℝ)) else (decodeBits ((0 : ℤ))))) =
    (let _s0 : ℤ := ((((iter_0 * (2 : ℤ)) + iter_1) % (3 : ℤ)) * (16384 : ℤ));
    let _s1 : ℤ := (((_s0 + ((boxElem) % (32 : ℤ))) + ((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (32 : ℤ));
    let _s2 : ℤ := ((((iter_0 * (2 : ℤ)) % (3 : ℤ)) + ((Int.tmod (((-1 : ℤ) + iter_1)) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ));
    let _p3 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (((_s2 + (1 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p4 : Prop := (_p3 ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)));
    let _s5 : ℤ := ((((iter_0 * (2 : ℤ)) % (3 : ℤ)) + ((Int.tmod (((-2 : ℤ) + iter_1)) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ));
    let _p6 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (((_s5 + (1 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p7 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ _p6) ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)));
    let _s8 : ℤ := ((((iter_0 * (2 : ℤ)) % (3 : ℤ)) + ((Int.tmod (((-3 : ℤ) + iter_1)) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ));
    let _p9 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ (((_s1 - (((Int.tmod ((toSigned .w64 (((_s8 + (1 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ))) ∧ ((0 : ℤ) ≤ ((-3 : ℤ) + iter_1)));
    let _p10 : Prop := (¬ _p3);
    let _p11 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (((_s2 + (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p12 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (((_s5 + (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p13 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ _p12) ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)));
    let _p14 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ (((_s1 - (((Int.tmod ((toSigned .w64 (((_s8 + (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ))) ∧ ((0 : ℤ) ≤ ((-3 : ℤ) + iter_1)));
    let _p15 : Prop := (¬ _p11);
    let _p16 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (_s2))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p17 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (((((iter_0 * (2 : ℤ)) % (3 : ℤ)) + ((Int.tmod (((-2 : ℤ) + iter_1)) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p18 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ _p17) ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)));
    let _p19 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ (((_s1 - (((Int.tmod ((toSigned .w64 (((((iter_0 * (2 : ℤ)) % (3 : ℤ)) + ((Int.tmod (((-3 : ℤ) + iter_1)) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ))) ∧ ((0 : ℤ) ≤ ((-3 : ℤ) + iter_1)));
    let _p20 : Prop := (¬ _p16);
    let _s21 : ℤ := ((cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ));
    (if ((((¬ (_p4 ∨ (_p7 ∨ _p9))) ∨ ((_p4 ∨ (_p7 ∧ _p10)) ∨ ((_p9 ∧ _p10) ∧ (¬ (_p6 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1))))))) ∧ ((¬ ((_p11 ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + iter_1))) ∨ (_p13 ∨ _p14))) ∨ ((_p13 ∧ _p15) ∨ ((_p14 ∧ _p15) ∧ (¬ (_p12 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)))))))) ∧ ((¬ ((_p16 ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + iter_1))) ∨ (_p18 ∨ _p19))) ∨ ((_p18 ∧ _p20) ∨ ((_p19 ∧ _p20) ∧ (¬ (_p17 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)))))))) then (if ((_s21 + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < tmapDim_64_1) then (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + _s21), (((iter_1 * (512 : ℤ)) + ((boxElem) % (32 : ℤ))) + (32 : ℤ))]) else ((((0 : ℤ)) : ℤ) : ℝ)) else (decodeBits ((0 : ℤ))))) := by
  obtain ⟨hK, hi0, ⟨hM_lo, hM_hi⟩, htd, hc_b, hc_eq⟩ := h_cut_facts H
  have hi1_0 := H.h_iter_1_lo; have hi1_1 := H.h_iter_1_hi
  have hb0 := H.h_boxElem_lo; have hb1 := H.h_boxElem_hi
  extract_lets k_s0 k_s1 k_s2 k_p3 k_p4 k_s5 k_p6 k_p7 k_s8 k_p9 k_p10 k_p11 k_p12 k_p13 k_p14 k_p15 k_p16 k_p17 k_p18 k_p19 k_p20 k_s21 n_s0 n_s1 n_s2 n_p3 n_p4 n_s5 n_p6 n_p7 n_s8 n_p9 n_p10 n_p11 n_p12 n_p13 n_p14 n_p15 n_p16 n_p17 n_p18 n_p19 n_p20 n_s21
  have h_stage_k : k_s0 = ((iter_0 * 2 + iter_1 + 0) % 3) * 16384 := by
    dsimp only [k_s0]
    try rw [h_fp8b_stage_sum_eq _ _ hi0.1 (by clear * - hi0; omega) hi1_0 (by clear * - hi1_1; omega)]
    try rw [h_fp8b_stage_sum_add_eq _ _ _ hi0.1 (by clear * - hi0; omega) hi1_0 (by clear * - hi1_1; omega) (by omega) (by omega)]
    try rw [h_fp8b_stage_sum2_add_eq _ _ _ hi0.1 (by clear * - hi0; omega) hi1_0 (by clear * - hi1_1; omega) (by omega) (by omega)]
    try rw [Int.emod_eq_of_lt (by clear * - hi0 hi1_0 hi1_1; omega) (by clear * - hi0 hi1_0 hi1_1; omega)]
    try (clear * - hi0 hi1_0 hi1_1; omega)
  have h_addr_k : k_s1 = ((iter_0 * 2 + iter_1 + 0) % 3) * 16384 + ((boxElem / 32) * 128 + boxElem % 32 + 32) := by
    dsimp only [k_s1]; rw [h_stage_k]
    have hbd : (boxElem / 32) % 18446744073709551616 = boxElem / 32 := Int.emod_eq_of_lt (by clear * - hb0; omega) (by clear * - hb1; omega)
    rw [hbd]
    try rw [Int.emod_eq_of_lt (by clear * - hi0 hi1_0 hi1_1 hb0 hb1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1; omega)]
    try (clear * - hi0 hi1_0 hi1_1 hb0 hb1; omega)
  have h_neg1_k : (0 : ℤ) ≤ ((-1 : ℤ) + iter_1) → ¬ k_p11 := by
    intro h_i1ge1
    dsimp only [k_p11, k_s2]; rw [h_addr_k]
    apply h_fp8b_stage_ne _ ((iter_0 * 2 + iter_1 + 0) % 3) ((iter_0 * 2 + iter_1 + 1) % 3) ((boxElem / 32) * 128 + boxElem % 32 + 32) 16384
    · try rw [h_fp8b_stage_sum_eq _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try rw [h_fp8b_stage_sum2_add_eq _ _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_tmod_u32_add _ _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_tmod_u32 _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try rw [h_fp8b_stage_nk_add _ _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_nk_add_comm _ _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_nk _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try rw [h_fp8b_stage_nk_comm _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try (clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)
    · clear * - hi0 hi1_0 hi1_1; omega
    · clear * - hi0 hi1_0 hi1_1; omega
    · clear * - hi0 hi1_0 hi1_1; omega
    · clear * - hb0 hb1; omega
    · omega
  have h_neg2_k : (0 : ℤ) ≤ ((-1 : ℤ) + iter_1) → ¬ k_p16 := by
    intro h_i1ge1
    dsimp only [k_p16, k_s2]; rw [h_addr_k]
    apply h_fp8b_stage_ne _ ((iter_0 * 2 + iter_1 + 0) % 3) ((iter_0 * 2 + iter_1 + 2) % 3) ((boxElem / 32) * 128 + boxElem % 32 + 32) 16384
    · try rw [h_fp8b_stage_sum_eq _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try rw [h_fp8b_stage_sum2_add_eq _ _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_tmod_u32_add _ _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_tmod_u32 _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try rw [h_fp8b_stage_nk_add _ _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_nk_add_comm _ _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_nk _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try rw [h_fp8b_stage_nk_comm _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try (clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)
    · clear * - hi0 hi1_0 hi1_1; omega
    · clear * - hi0 hi1_0 hi1_1; omega
    · clear * - hi0 hi1_0 hi1_1; omega
    · clear * - hb0 hb1; omega
    · omega
  have h_guard_k : ((((¬ (k_p4 ∨ (k_p7 ∨ k_p9))) ∨ ((k_p4 ∨ (k_p7 ∧ k_p10)) ∨ ((k_p9 ∧ k_p10) ∧ (¬ (k_p6 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1))))))) ∧ ((¬ ((k_p11 ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + iter_1))) ∨ (k_p13 ∨ k_p14))) ∨ ((k_p13 ∧ k_p15) ∨ ((k_p14 ∧ k_p15) ∧ (¬ (k_p12 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)))))))) ∧ ((¬ ((k_p16 ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + iter_1))) ∨ (k_p18 ∨ k_p19))) ∨ ((k_p18 ∧ k_p20) ∨ ((k_p19 ∧ k_p20) ∧ (¬ (k_p17 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)))))))) := by
    dsimp only [k_p4, k_p7, k_p9, k_p10, k_p13, k_p14, k_p15, k_p18, k_p19, k_p20]
    exact ⟨⟨h_fp8b_cl_taut, h_fp8b_cl_neg_h1 h_neg1_k⟩, h_fp8b_cl_neg_h1 h_neg2_k⟩
  rw [if_pos h_guard_k]
  have h_stage_n : n_s0 = ((iter_0 * 2 + iter_1 + 0) % 3) * 16384 := by
    dsimp only [n_s0]
    try rw [h_fp8b_stage_sum_eq _ _ hi0.1 (by clear * - hi0; omega) hi1_0 (by clear * - hi1_1; omega)]
    try rw [h_fp8b_stage_sum_add_eq _ _ _ hi0.1 (by clear * - hi0; omega) hi1_0 (by clear * - hi1_1; omega) (by omega) (by omega)]
    try rw [h_fp8b_stage_sum2_add_eq _ _ _ hi0.1 (by clear * - hi0; omega) hi1_0 (by clear * - hi1_1; omega) (by omega) (by omega)]
    try rw [Int.emod_eq_of_lt (by clear * - hi0 hi1_0 hi1_1; omega) (by clear * - hi0 hi1_0 hi1_1; omega)]
    try (clear * - hi0 hi1_0 hi1_1; omega)
  have h_addr_n : n_s1 = ((iter_0 * 2 + iter_1 + 0) % 3) * 16384 + ((boxElem / 32) * 128 + boxElem % 32 + 32) := by
    dsimp only [n_s1]; rw [h_stage_n]
    have hbd : (boxElem / 32) % 18446744073709551616 = boxElem / 32 := Int.emod_eq_of_lt (by clear * - hb0; omega) (by clear * - hb1; omega)
    rw [hbd]
    try rw [Int.emod_eq_of_lt (by clear * - hi0 hi1_0 hi1_1 hb0 hb1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1; omega)]
    try (clear * - hi0 hi1_0 hi1_1 hb0 hb1; omega)
  have h_neg1_n : (0 : ℤ) ≤ ((-1 : ℤ) + iter_1) → ¬ n_p11 := by
    intro h_i1ge1
    dsimp only [n_p11, n_s2]; rw [h_addr_n]
    apply h_fp8b_stage_ne _ ((iter_0 * 2 + iter_1 + 0) % 3) ((iter_0 * 2 + iter_1 + 1) % 3) ((boxElem / 32) * 128 + boxElem % 32 + 32) 16384
    · try rw [h_fp8b_stage_sum_eq _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try rw [h_fp8b_stage_sum2_add_eq _ _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_tmod_u32_add _ _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_tmod_u32 _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try rw [h_fp8b_stage_nk_add _ _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_nk_add_comm _ _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_nk _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try rw [h_fp8b_stage_nk_comm _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try (clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)
    · clear * - hi0 hi1_0 hi1_1; omega
    · clear * - hi0 hi1_0 hi1_1; omega
    · clear * - hi0 hi1_0 hi1_1; omega
    · clear * - hb0 hb1; omega
    · omega
  have h_neg2_n : (0 : ℤ) ≤ ((-1 : ℤ) + iter_1) → ¬ n_p16 := by
    intro h_i1ge1
    dsimp only [n_p16, n_s2]; rw [h_addr_n]
    apply h_fp8b_stage_ne _ ((iter_0 * 2 + iter_1 + 0) % 3) ((iter_0 * 2 + iter_1 + 2) % 3) ((boxElem / 32) * 128 + boxElem % 32 + 32) 16384
    · try rw [h_fp8b_stage_sum_eq _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try rw [h_fp8b_stage_sum2_add_eq _ _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_tmod_u32_add _ _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_tmod_u32 _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try rw [h_fp8b_stage_nk_add _ _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_nk_add_comm _ _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_nk _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try rw [h_fp8b_stage_nk_comm _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try (clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)
    · clear * - hi0 hi1_0 hi1_1; omega
    · clear * - hi0 hi1_0 hi1_1; omega
    · clear * - hi0 hi1_0 hi1_1; omega
    · clear * - hb0 hb1; omega
    · omega
  have h_guard_n : ((((¬ (n_p4 ∨ (n_p7 ∨ n_p9))) ∨ ((n_p4 ∨ (n_p7 ∧ n_p10)) ∨ ((n_p9 ∧ n_p10) ∧ (¬ (n_p6 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1))))))) ∧ ((¬ ((n_p11 ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + iter_1))) ∨ (n_p13 ∨ n_p14))) ∨ ((n_p13 ∧ n_p15) ∨ ((n_p14 ∧ n_p15) ∧ (¬ (n_p12 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)))))))) ∧ ((¬ ((n_p16 ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + iter_1))) ∨ (n_p18 ∨ n_p19))) ∨ ((n_p18 ∧ n_p20) ∨ ((n_p19 ∧ n_p20) ∧ (¬ (n_p17 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)))))))) := by
    dsimp only [n_p4, n_p7, n_p9, n_p10, n_p13, n_p14, n_p15, n_p18, n_p19, n_p20]
    exact ⟨⟨h_fp8b_cl_taut, h_fp8b_cl_neg_h1 h_neg1_n⟩, h_fp8b_cl_neg_h1 h_neg2_n⟩
  rw [if_pos h_guard_n]
  dsimp only [k_s21, n_s21]
  have hbd : (boxElem / 32) % 18446744073709551616 = boxElem / 32 := Int.emod_eq_of_lt (by clear * - hb0; omega) (by clear * - hb1; omega)
  have hts_c : PtxSem.Semantics.toSigned .w32 (cut_129 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) % 4294967296) % 18446744073709551616 = cut_129 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) := by
    rw [h_fp8b_toSigned32_eq _ hc_b.1 (by clear * - hc_b hM_hi; omega)]; clear * - hc_b hM_hi; omega
  have hts_b : PtxSem.Semantics.toSigned .w32 ((boxElem / 32) % 4294967296) % 18446744073709551616 = boxElem / 32 := by
    rw [h_fp8b_toSigned32_eq _ (by clear * - hb0; omega) (by clear * - hb1; omega)]; clear * - hb0 hb1; omega
  have hts_m32 : PtxSem.Semantics.toSigned .w32 ((boxElem % 32) % 4294967296) % 18446744073709551616 = boxElem % 32 := by
    rw [h_fp8b_toSigned32_eq _ (by clear * - hb0; omega) (by clear * - hb1; omega)]; clear * - hb0 hb1; omega
  have hts_i1 : PtxSem.Semantics.toSigned .w32 (iter_1 % 4294967296) % 18446744073709551616 = iter_1 := by
    rw [h_fp8b_toSigned32_eq _ hi1_0 (by clear * - hi1_1; omega)]; clear * - hi1_0 hi1_1; omega
  have hmod_row : (cut_129 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 128 + boxElem / 32) % 4294967296 =
      cut_129 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 128 + boxElem / 32 :=
    Int.emod_eq_of_lt (by clear * - hc_b hb0; omega) (by clear * - hc_b hM_hi hb1; omega)
  simp only [hK, hbd, hts_c, hts_b, hts_m32, hts_i1, hmod_row]
  try (refine ite_congr (propext ⟨fun h => by clear * - h; omega, fun h => by clear * - h; omega⟩) (fun _ => ?_) (fun _ => rfl); congr 1; simp only [List.cons.injEq]; repeat (first | exact True.intro | constructor | rfl | ring | (rw [Int.emod_eq_of_lt (by clear * - hb0; omega) (by clear * - hb1; omega)]; ring)))

theorem milestone_normK_eq_normS :
    (let _s0 : ℤ := ((((iter_0 * (2 : ℤ)) + iter_1) % (3 : ℤ)) * (16384 : ℤ));
    let _s1 : ℤ := (((_s0 + ((boxElem) % (32 : ℤ))) + ((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (32 : ℤ));
    let _s2 : ℤ := ((((iter_0 * (2 : ℤ)) % (3 : ℤ)) + ((Int.tmod (((-1 : ℤ) + iter_1)) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ));
    let _p3 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (((_s2 + (1 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p4 : Prop := (_p3 ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)));
    let _s5 : ℤ := ((((iter_0 * (2 : ℤ)) % (3 : ℤ)) + ((Int.tmod (((-2 : ℤ) + iter_1)) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ));
    let _p6 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (((_s5 + (1 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p7 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ _p6) ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)));
    let _s8 : ℤ := ((((iter_0 * (2 : ℤ)) % (3 : ℤ)) + ((Int.tmod (((-3 : ℤ) + iter_1)) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ));
    let _p9 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ (((_s1 - (((Int.tmod ((toSigned .w64 (((_s8 + (1 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ))) ∧ ((0 : ℤ) ≤ ((-3 : ℤ) + iter_1)));
    let _p10 : Prop := (¬ _p3);
    let _p11 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (((_s2 + (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p12 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (((_s5 + (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p13 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ _p12) ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)));
    let _p14 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ (((_s1 - (((Int.tmod ((toSigned .w64 (((_s8 + (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ))) ∧ ((0 : ℤ) ≤ ((-3 : ℤ) + iter_1)));
    let _p15 : Prop := (¬ _p11);
    let _p16 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (_s2))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p17 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (((((iter_0 * (2 : ℤ)) % (3 : ℤ)) + ((Int.tmod (((-2 : ℤ) + iter_1)) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p18 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ _p17) ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)));
    let _p19 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ (((_s1 - (((Int.tmod ((toSigned .w64 (((((iter_0 * (2 : ℤ)) % (3 : ℤ)) + ((Int.tmod (((-3 : ℤ) + iter_1)) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ))) ∧ ((0 : ℤ) ≤ ((-3 : ℤ) + iter_1)));
    let _p20 : Prop := (¬ _p16);
    let _s21 : ℤ := ((cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ));
    (if ((((¬ (_p4 ∨ (_p7 ∨ _p9))) ∨ ((_p4 ∨ (_p7 ∧ _p10)) ∨ ((_p9 ∧ _p10) ∧ (¬ (_p6 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1))))))) ∧ ((¬ ((_p11 ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + iter_1))) ∨ (_p13 ∨ _p14))) ∨ ((_p13 ∧ _p15) ∨ ((_p14 ∧ _p15) ∧ (¬ (_p12 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)))))))) ∧ ((¬ ((_p16 ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + iter_1))) ∨ (_p18 ∨ _p19))) ∨ ((_p18 ∧ _p20) ∨ ((_p19 ∧ _p20) ∧ (¬ (_p17 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)))))))) then (if ((_s21 + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < tmapDim_64_1) then (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + _s21), (((iter_1 * (512 : ℤ)) + ((boxElem) % (32 : ℤ))) + (32 : ℤ))]) else ((((0 : ℤ)) : ℤ) : ℝ)) else (decodeBits ((0 : ℤ))))) =
    (if (((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (16 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((16 : ℤ)) ((((e_sz_M + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (16 : ℤ))))))) * (128 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))), (((iter_1 * (512 : ℤ)) + ((boxElem) % (32 : ℤ))) + (32 : ℤ))]) else ((((0 : ℤ)) : ℤ) : ℝ)) := by
  obtain ⟨hK, hi0, ⟨hM_lo, hM_hi⟩, htd, hc_b, hc_eq⟩ := h_cut_facts H
  have hi1_0 := H.h_iter_1_lo; have hi1_1 := H.h_iter_1_hi
  have hb0 := H.h_boxElem_lo; have hb1 := H.h_boxElem_hi
  extract_lets n_s0 n_s1 n_s2 n_p3 n_p4 n_s5 n_p6 n_p7 n_s8 n_p9 n_p10 n_p11 n_p12 n_p13 n_p14 n_p15 n_p16 n_p17 n_p18 n_p19 n_p20 n_s21
  have h_stage_n : n_s0 = ((iter_0 * 2 + iter_1 + 0) % 3) * 16384 := by
    dsimp only [n_s0]
    try rw [h_fp8b_stage_sum_eq _ _ hi0.1 (by clear * - hi0; omega) hi1_0 (by clear * - hi1_1; omega)]
    try rw [h_fp8b_stage_sum_add_eq _ _ _ hi0.1 (by clear * - hi0; omega) hi1_0 (by clear * - hi1_1; omega) (by omega) (by omega)]
    try rw [h_fp8b_stage_sum2_add_eq _ _ _ hi0.1 (by clear * - hi0; omega) hi1_0 (by clear * - hi1_1; omega) (by omega) (by omega)]
    try rw [Int.emod_eq_of_lt (by clear * - hi0 hi1_0 hi1_1; omega) (by clear * - hi0 hi1_0 hi1_1; omega)]
    try (clear * - hi0 hi1_0 hi1_1; omega)
  have h_addr_n : n_s1 = ((iter_0 * 2 + iter_1 + 0) % 3) * 16384 + ((boxElem / 32) * 128 + boxElem % 32 + 32) := by
    dsimp only [n_s1]; rw [h_stage_n]
    have hbd : (boxElem / 32) % 18446744073709551616 = boxElem / 32 := Int.emod_eq_of_lt (by clear * - hb0; omega) (by clear * - hb1; omega)
    rw [hbd]
    try rw [Int.emod_eq_of_lt (by clear * - hi0 hi1_0 hi1_1 hb0 hb1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1; omega)]
    try (clear * - hi0 hi1_0 hi1_1 hb0 hb1; omega)
  have h_neg1_n : (0 : ℤ) ≤ ((-1 : ℤ) + iter_1) → ¬ n_p11 := by
    intro h_i1ge1
    dsimp only [n_p11, n_s2]; rw [h_addr_n]
    apply h_fp8b_stage_ne _ ((iter_0 * 2 + iter_1 + 0) % 3) ((iter_0 * 2 + iter_1 + 1) % 3) ((boxElem / 32) * 128 + boxElem % 32 + 32) 16384
    · try rw [h_fp8b_stage_sum_eq _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try rw [h_fp8b_stage_sum2_add_eq _ _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_tmod_u32_add _ _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_tmod_u32 _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try rw [h_fp8b_stage_nk_add _ _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_nk_add_comm _ _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_nk _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try rw [h_fp8b_stage_nk_comm _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try (clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)
    · clear * - hi0 hi1_0 hi1_1; omega
    · clear * - hi0 hi1_0 hi1_1; omega
    · clear * - hi0 hi1_0 hi1_1; omega
    · clear * - hb0 hb1; omega
    · omega
  have h_neg2_n : (0 : ℤ) ≤ ((-1 : ℤ) + iter_1) → ¬ n_p16 := by
    intro h_i1ge1
    dsimp only [n_p16, n_s2]; rw [h_addr_n]
    apply h_fp8b_stage_ne _ ((iter_0 * 2 + iter_1 + 0) % 3) ((iter_0 * 2 + iter_1 + 2) % 3) ((boxElem / 32) * 128 + boxElem % 32 + 32) 16384
    · try rw [h_fp8b_stage_sum_eq _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try rw [h_fp8b_stage_sum2_add_eq _ _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_tmod_u32_add _ _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_tmod_u32 _ _ hi0.1 (by clear * - hi0; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try rw [h_fp8b_stage_nk_add _ _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_nk_add_comm _ _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by omega) (by omega)]
      try rw [h_fp8b_stage_nk _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try rw [h_fp8b_stage_nk_comm _ _ hi0.1 (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega) (by clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)]
      try (clear * - hi0 hi1_0 hi1_1 hb0 hb1 h_i1ge1; omega)
    · clear * - hi0 hi1_0 hi1_1; omega
    · clear * - hi0 hi1_0 hi1_1; omega
    · clear * - hi0 hi1_0 hi1_1; omega
    · clear * - hb0 hb1; omega
    · omega
  have h_guard_n : ((((¬ (n_p4 ∨ (n_p7 ∨ n_p9))) ∨ ((n_p4 ∨ (n_p7 ∧ n_p10)) ∨ ((n_p9 ∧ n_p10) ∧ (¬ (n_p6 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1))))))) ∧ ((¬ ((n_p11 ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + iter_1))) ∨ (n_p13 ∨ n_p14))) ∨ ((n_p13 ∧ n_p15) ∨ ((n_p14 ∧ n_p15) ∧ (¬ (n_p12 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)))))))) ∧ ((¬ ((n_p16 ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + iter_1))) ∨ (n_p18 ∨ n_p19))) ∨ ((n_p18 ∧ n_p20) ∨ ((n_p19 ∧ n_p20) ∧ (¬ (n_p17 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)))))))) := by
    dsimp only [n_p4, n_p7, n_p9, n_p10, n_p13, n_p14, n_p15, n_p18, n_p19, n_p20]
    exact ⟨⟨h_fp8b_cl_taut, h_fp8b_cl_neg_h1 h_neg1_n⟩, h_fp8b_cl_neg_h1 h_neg2_n⟩
  rw [if_pos h_guard_n]
  dsimp only [n_s21]
  have hbd : (boxElem / 32) % 18446744073709551616 = boxElem / 32 := Int.emod_eq_of_lt (by clear * - hb0; omega) (by clear * - hb1; omega)
  simp only [hbd, hc_eq, htd]
  try (refine ite_congr (propext ⟨fun h => by clear * - h; omega, fun h => by clear * - h; omega⟩) (fun _ => ?_) (fun _ => rfl); congr 1; simp only [List.cons.injEq]; repeat (first | exact True.intro | constructor | rfl | ring))

theorem milestone_normS_eq_rawS :
    (if (((((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (16 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((16 : ℤ)) ((((e_sz_M + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (16 : ℤ))))))) * (128 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) < e_sz_M) then (e_input_codes_problem_a [((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + ((cut_129 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) * (128 : ℤ))), (((iter_1 * (512 : ℤ)) + ((boxElem) % (32 : ℤ))) + (32 : ℤ))]) else ((((0 : ℤ)) : ℤ) : ℝ)) =
    (let _s0 : ℤ := (((iter_1 * (4 : ℤ)) + (iter_0 * (32 : ℤ))) % (18446744073709551616 : ℤ));
    let _s1 : ℤ := (ctaidX + ((_s0 / (32 : ℤ)) * (148 : ℤ)));
    let _s2 : ℤ := ((_s1 / (256 : ℤ)) * (16 : ℤ));
    let _s3 : ℤ := ((Int.tmod (((((Int.tmod (((iter_0 * (2 : ℤ)) % (4294967296 : ℤ))) ((3 : ℤ))) % (4294967296 : ℤ)) + ((Int.tmod (iter_1) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) ((3 : ℤ))) % (4294967296 : ℤ));
    let _s4 : ℤ := ((((((((((boxElem) % (16 : ℤ)) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (128 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (1024 : ℤ))) + ((if (_s3 < (3 : ℤ)) then ((_s3 * (16384 : ℤ)) + (32768 : ℤ)) else (0 : ℤ)) + (32 : ℤ))) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) - (32768 : ℤ));
    let _s5 : ℤ := (((_s2 + ((_s1 % (256 : ℤ)) % (min ((16 : ℤ)) ((((e_sz_M + (127 : ℤ)) / (128 : ℤ)) - _s2))))) * (128 : ℤ)) + ((_s4 % (16384 : ℤ)) / (128 : ℤ)));
    let _s6 : ℤ := ((_s4 / (16 : ℤ)) % (8 : ℤ));
    let _s7 : ℤ := ((_s4 / (128 : ℤ)) % (8 : ℤ));
    (if ((((0 : ℤ) ≤ _s5) ∧ (_s5 < e_sz_M)) ∧ (((_s4 / (16384 : ℤ)) = (_s0 % (3 : ℤ))) ∧ (_s5 < e_sz_M))) then (e_input_codes_problem_a [_s5, (((_s0 % (32 : ℤ)) * (128 : ℤ)) + (((16 : ℤ) * ((((_s6 + _s7) % (2 : ℤ)) + ((2 : ℤ) * (((_s6 / (2 : ℤ)) + (_s7 / (2 : ℤ))) % (2 : ℤ)))) + ((4 : ℤ) * (((_s6 / (4 : ℤ)) + (_s7 / (4 : ℤ))) % (2 : ℤ))))) + (_s4 % (16 : ℤ))))]) else ((((0 : ℤ)) : ℤ) : ℝ))) := by
  obtain ⟨hK, hi0, ⟨hM_lo, hM_hi⟩, htd, hc_b, hc_eq⟩ := h_cut_facts H
  have hi1_0 := H.h_iter_1_lo; have hi1_1 := H.h_iter_1_hi
  have hb0 := H.h_boxElem_lo; have hb1 := H.h_boxElem_hi
  extract_lets r_s0 r_s1 r_s2 r_s3 r_s4 r_s5 r_s6 r_s7
  have hr0 : r_s0 = iter_1 * 4 + iter_0 * 32 + 0 := by
    dsimp only [r_s0]; clear * - hi0 hi1_0 hi1_1; omega
  have hr0_div : r_s0 / 32 = iter_0 := by rw [hr0]; clear * - hi0 hi1_0 hi1_1; omega
  have hr0_mod32 : r_s0 % 32 = iter_1 * 4 + 0 := by rw [hr0]; clear * - hi0 hi1_0 hi1_1; omega
  have hr1 : r_s1 = ctaidX + iter_0 * 148 := by dsimp only [r_s1]; rw [hr0_div]
  set r : ℤ := (iter_0 * 2 + iter_1) % 3
  have hr_b : 0 ≤ r ∧ r < 3 := by dsimp only [r]; clear * - hi0 hi1_0 hi1_1; omega
  have hsb : r_s3 = r := by
    dsimp only [r_s3, r]
    exact h_fp8b_rawS_r iter_0 iter_1 hi0.1 (by clear * - hi0; omega) hi1_0 (by clear * - hi1_1; omega)
  have hr0_mod3 : r_s0 % 3 = r := by rw [hr0]; dsimp only [r]; clear * - hi0 hi1_0 hi1_1; omega
  obtain ⟨q, hq_def⟩ : ∃ q : ℤ, q = boxElem / 256 := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m : ℤ, m = (boxElem / 16) % 16 := ⟨_, rfl⟩
  obtain ⟨b0, hb0_def⟩ : ∃ b0 : ℤ, b0 = boxElem % 16 := ⟨_, rfl⟩
  have hq : 0 ≤ q ∧ q < 16 := by rw [hq_def]; clear * - hb0 hb1; omega
  have hm : 0 ≤ m ∧ m < 16 := by rw [hm_def]; clear * - hb0 hb1; omega
  have hb0_b : 0 ≤ b0 ∧ b0 < 16 := by rw [hb0_def]; clear * - hb0 hb1; omega
  have hbe : boxElem = 256 * q + 16 * m + b0 := by rw [hq_def, hm_def, hb0_def]; clear * - hb0 hb1; omega
  obtain ⟨hk_b, hk_div, hk_xor⟩ := h_fp8b_swiz_k_1 m hm.1 hm.2
  try dsimp only at hk_b hk_div hk_xor
  set k : ℤ := ((m / 2) % 2) * 8 + ((m / 4) % 2) * 14 + (m / 8) * 36 + 2 + (m + m / 2) % 2
  have hbuf : r_s4 = r * 16384 + 1024 * q + 16 * k + b0 := by
    dsimp only [r_s4]
    simp only [hsb]
    rw [if_pos (by clear * - hr_b; omega)]
    have hd16 : (boxElem / 16) % 18446744073709551616 = 16 * q + m := by clear * - hbe hq hm hb0_b; omega
    have hd32 : (boxElem / 32) % 18446744073709551616 = 8 * q + m / 2 := by clear * - hbe hq hm hb0_b; omega
    have hd64 : (boxElem / 64) % 18446744073709551616 = 4 * q + m / 4 := by clear * - hbe hq hm hb0_b; omega
    have hd128 : (boxElem / 128) % 18446744073709551616 = 2 * q + m / 8 := by clear * - hbe hq hm hb0_b; omega
    have hd256 : (boxElem / 256) % 18446744073709551616 = q := by clear * - hbe hq hm hb0_b; omega
    have hm16 : boxElem % 16 = b0 := by clear * - hbe hq hm hb0_b; omega
    simp only [hd16, hd32, hd64, hd128, hd256, hm16]
    have hq_m : q % 16 = q := by clear * - hq; omega
    have hm1 : (8 * q + m / 2) % 2 = (m / 2) % 2 := by clear * - hq hm; omega
    have hm2 : (4 * q + m / 4) % 4 = m / 4 := by clear * - hq hm; omega
    have hm3 : (4 * q + m / 4) % 2 = (m / 4) % 2 := by clear * - hq hm; omega
    have hm4 : (2 * q + m / 8) % 2 = m / 8 := by clear * - hq hm; omega
    have hm5 : (16 * q + m + (8 * q + m / 2)) % 2 = (m + m / 2) % 2 := by clear * - hq hm; omega
    simp only [hq_m, hm1, hm2, hm3, hm4, hm5]
    rw [Int.emod_eq_of_lt (by clear * - hr_b hq hm hb0_b; omega) (by clear * - hr_b hq hm hb0_b; omega)]
    dsimp only [k]; clear * - hr_b hq hm hb0_b; omega
  clear_value k r
  have hbuf_divS : r_s4 / 16384 = r := by rw [hbuf]; clear * - hr_b hq hk_b hb0_b; omega
  have hbuf_row : (r_s4 % 16384) / 128 = boxElem / 32 := by
    rw [hbuf]; have : ((r * 16384 + 1024 * q + 16 * k + b0) % 16384) / 128 = 8 * q + k / 8 := by clear * - hr_b hq hk_b hb0_b; omega
    rw [this, hk_div]; clear * - hbe hq hm hb0_b; omega
  have hbuf_m16 : r_s4 % 16 = b0 := by rw [hbuf]; clear * - hr_b hq hk_b hb0_b; omega
  have hs6_eq : r_s6 = k % 8 := by dsimp only [r_s6]; rw [hbuf]; clear * - hr_b hq hk_b hb0_b; omega
  have hs7_eq : r_s7 = k / 8 := by dsimp only [r_s7]; rw [hbuf]; clear * - hr_b hq hk_b hb0_b; omega
  have hcol_eq : (r_s0 % 32) * 128 + (16 * (((r_s6 + r_s7) % 2 + 2 * ((r_s6 / 2 + r_s7 / 2) % 2)) + 4 * ((r_s6 / 4 + r_s7 / 4) % 2)) + r_s4 % 16) =
      iter_1 * 512 + boxElem % 32 + 32 := by
    rw [hr0_mod32, hs6_eq, hs7_eq, hk_xor, hbuf_m16]; clear * - hbe hq hm hb0_b hi1_0 hi1_1; omega
  have hbd : (boxElem / 32) % 18446744073709551616 = boxElem / 32 := Int.emod_eq_of_lt (by clear * - hb0; omega) (by clear * - hb1; omega)
  have hrow_eq : r_s5 = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (16 : ℤ)) +
      (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) %
        (min ((16 : ℤ)) ((((e_sz_M + (127 : ℤ)) / (128 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (16 : ℤ))))))) * 128 + boxElem / 32 := by
    dsimp only [r_s5, r_s2]; rw [hr1, hbuf_row]
  have hrow_nn : 0 ≤ r_s5 := by
    rw [hrow_eq, ← hc_eq]; clear * - hc_b hb0; omega
  simp only [hbd, hbuf_divS, hr0_mod3, hcol_eq, hc_eq]
  refine ite_congr (propext ⟨fun h => ⟨⟨hrow_nn, by rw [hrow_eq]; clear * - h; omega⟩, ⟨trivial, by rw [hrow_eq]; clear * - h; omega⟩⟩, fun h => by have := h.1.2; rw [hrow_eq] at this; clear * - this; omega⟩) (fun _ => ?_) (fun _ => rfl)
  try (congr 1; simp only [List.cons.injEq]; rw [hrow_eq]; repeat (first | exact True.intro | constructor | rfl | ring))

theorem milestone_kl_eq_rawS :
    (let _s0 : ℤ := ((((Int.tmod ((toSigned .w64 (((((Int.tmod ((toSigned .w64 (((iter_0 * (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + ((Int.tmod ((toSigned .w64 (iter_1))) ((3 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ)) % (4294967296 : ℤ));
    let _s1 : ℤ := ((((_s0 + ((boxElem) % (32 : ℤ))) + ((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)) * (128 : ℤ))) + (32 : ℤ)) % (4294967296 : ℤ));
    let _s2 : ℤ := ((((Int.tmod ((toSigned .w64 (((iter_0 * (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + ((Int.tmod (((-1 : ℤ) + iter_1)) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ));
    let _p3 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (((_s2 + (1 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p4 : Prop := (_p3 ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)));
    let _s5 : ℤ := ((((Int.tmod ((toSigned .w64 (((iter_0 * (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + ((Int.tmod (((-2 : ℤ) + iter_1)) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ));
    let _p6 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (((_s5 + (1 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p7 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ _p6) ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)));
    let _s8 : ℤ := ((((Int.tmod ((toSigned .w64 (((iter_0 * (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + ((Int.tmod (((-3 : ℤ) + iter_1)) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ));
    let _p9 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ (((_s1 - (((Int.tmod ((toSigned .w64 (((_s8 + (1 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ))) ∧ ((0 : ℤ) ≤ ((-3 : ℤ) + iter_1)));
    let _p10 : Prop := (¬ _p3);
    let _p11 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (((_s2 + (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p12 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (((_s5 + (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p13 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ _p12) ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)));
    let _p14 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ (((_s1 - (((Int.tmod ((toSigned .w64 (((_s8 + (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ))) ∧ ((0 : ℤ) ≤ ((-3 : ℤ) + iter_1)));
    let _p15 : Prop := (¬ _p11);
    let _p16 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (_s2))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p17 : Prop := (((_s1 - (((Int.tmod ((toSigned .w64 (((((Int.tmod ((toSigned .w64 (((iter_0 * (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + ((Int.tmod (((-2 : ℤ) + iter_1)) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ));
    let _p18 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ _p17) ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)));
    let _p19 : Prop := ((((0 : ℤ) ≤ ((-1 : ℤ) + iter_1)) ∧ (((_s1 - (((Int.tmod ((toSigned .w64 (((((Int.tmod ((toSigned .w64 (((iter_0 * (2 : ℤ)) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + ((Int.tmod (((-3 : ℤ) + iter_1)) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (16384 : ℤ))) % (4294967296 : ℤ)) < (16384 : ℤ))) ∧ ((0 : ℤ) ≤ ((-3 : ℤ) + iter_1)));
    let _p20 : Prop := (¬ _p16);
    let _s21 : ℤ := (cut_129 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))));
    (if ((((¬ (_p4 ∨ (_p7 ∨ _p9))) ∨ ((_p4 ∨ (_p7 ∧ _p10)) ∨ ((_p9 ∧ _p10) ∧ (¬ (_p6 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1))))))) ∧ ((¬ ((_p11 ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + iter_1))) ∨ (_p13 ∨ _p14))) ∨ ((_p13 ∧ _p15) ∨ ((_p14 ∧ _p15) ∧ (¬ (_p12 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)))))))) ∧ ((¬ ((_p16 ∧ ((0 : ℤ) ≤ ((-1 : ℤ) + iter_1))) ∨ (_p18 ∨ _p19))) ∨ ((_p18 ∧ _p20) ∨ ((_p19 ∧ _p20) ∧ (¬ (_p17 ∧ ((0 : ℤ) ≤ ((-2 : ℤ) + iter_1)))))))) then (if ((((_s21 * (128 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)) < tmapDim_64_1) then (e_input_codes_problem_a [((((toSigned .w32 ((_s21) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + ((toSigned .w32 (((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))), (((32 : ℤ) + ((boxElem) % (32 : ℤ))) + (((toSigned .w32 ((iter_1) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)))]) else ((((0 : ℤ)) : ℤ) : ℝ)) else (decodeBits ((0 : ℤ))))) =
    (let _s0 : ℤ := (((iter_1 * (4 : ℤ)) + (iter_0 * (32 : ℤ))) % (18446744073709551616 : ℤ));
    let _s1 : ℤ := (ctaidX + ((_s0 / (32 : ℤ)) * (148 : ℤ)));
    let _s2 : ℤ := ((_s1 / (256 : ℤ)) * (16 : ℤ));
    let _s3 : ℤ := ((Int.tmod (((((Int.tmod (((iter_0 * (2 : ℤ)) % (4294967296 : ℤ))) ((3 : ℤ))) % (4294967296 : ℤ)) + ((Int.tmod (iter_1) ((3 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) ((3 : ℤ))) % (4294967296 : ℤ));
    let _s4 : ℤ := ((((((((((boxElem) % (16 : ℤ)) + ((((((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (128 : ℤ))) + ((((((boxElem) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (224 : ℤ))) + ((((((boxElem) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (576 : ℤ))) + ((((((boxElem) / (256 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (1024 : ℤ))) + ((if (_s3 < (3 : ℤ)) then ((_s3 * (16384 : ℤ)) + (32768 : ℤ)) else (0 : ℤ)) + (32 : ℤ))) + (((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((boxElem) / (32 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) - (32768 : ℤ));
    let _s5 : ℤ := (((_s2 + ((_s1 % (256 : ℤ)) % (min ((16 : ℤ)) ((((e_sz_M + (127 : ℤ)) / (128 : ℤ)) - _s2))))) * (128 : ℤ)) + ((_s4 % (16384 : ℤ)) / (128 : ℤ)));
    let _s6 : ℤ := ((_s4 / (16 : ℤ)) % (8 : ℤ));
    let _s7 : ℤ := ((_s4 / (128 : ℤ)) % (8 : ℤ));
    (if ((((0 : ℤ) ≤ _s5) ∧ (_s5 < e_sz_M)) ∧ (((_s4 / (16384 : ℤ)) = (_s0 % (3 : ℤ))) ∧ (_s5 < e_sz_M))) then (e_input_codes_problem_a [_s5, (((_s0 % (32 : ℤ)) * (128 : ℤ)) + (((16 : ℤ) * ((((_s6 + _s7) % (2 : ℤ)) + ((2 : ℤ) * (((_s6 / (2 : ℤ)) + (_s7 / (2 : ℤ))) % (2 : ℤ)))) + ((4 : ℤ) * (((_s6 / (4 : ℤ)) + (_s7 / (4 : ℤ))) % (2 : ℤ))))) + (_s4 % (16 : ℤ))))]) else ((((0 : ℤ)) : ℤ) : ℝ))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 0)
  let n1 : SymTerm := SymTerm.const (2)
  let n2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n0 n1
  let n3 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 1)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (3)
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n4 n5
  let n7 : SymTerm := SymTerm.const (16384)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n6 n7
  let n9 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.boxElem)
  let n10 : SymTerm := SymTerm.const (31)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n9 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n8 n11
  let n13 : SymTerm := SymTerm.const (5)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n9 n13
  let n15 : SymTerm := SymTerm.const (128)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n12 n16
  let n18 : SymTerm := SymTerm.const (32)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n17 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n2 n5
  let n21 : SymTerm := SymTerm.const (-1)
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n21 n3
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.rem)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n22 n5
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n20 n23
  let n25 : SymTerm := SymTerm.const (1)
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n24 n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.rem)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n26 n5
  let n28 : SymTerm := SymTerm.const (14)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n27 n28
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n19 n29
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n30 n7
  let n32 : SymTerm := SymTerm.const (0)
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n32 n22
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n31 n33
  let n35 : SymTerm := SymTerm.const (-2)
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n35 n3
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.rem)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n36 n5
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n20 n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n38 n25
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.rem)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n39 n5
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n40 n28
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n19 n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n42 n7
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n33 n43
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n32 n36
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n44 n45
  let n47 : SymTerm := SymTerm.const (-3)
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n47 n3
  let n49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.rem)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n48 n5
  let n50 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n20 n49
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n50 n25
  let n52 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.rem)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n51 n5
  let n53 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n52 n28
  let n54 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n19 n53
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n54 n7
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n33 n55
  let n57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n32 n48
  let n58 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n56 n57
  let n59 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n46 n58
  let n60 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n34 n59
  let n61 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n60
  let n62 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n31
  let n63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n46 n62
  let n64 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n34 n63
  let n65 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n58 n62
  let n66 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n43 n45
  let n67 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n66
  let n68 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n65 n67
  let n69 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n64 n68
  let n70 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n61 n69
  let n71 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n24 n1
  let n72 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.rem)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n71 n5
  let n73 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n72 n28
  let n74 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n19 n73
  let n75 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n74 n7
  let n76 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n75 n33
  let n77 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n38 n1
  let n78 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.rem)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n77 n5
  let n79 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n78 n28
  let n80 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n19 n79
  let n81 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n80 n7
  let n82 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n33 n81
  let n83 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n82 n45
  let n84 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n50 n1
  let n85 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.rem)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n84 n5
  let n86 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n85 n28
  let n87 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n19 n86
  let n88 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n87 n7
  let n89 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n33 n88
  let n90 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n89 n57
  let n91 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n83 n90
  let n92 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n76 n91
  let n93 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n92
  let n94 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n75
  let n95 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n83 n94
  let n96 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n90 n94
  let n97 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n81 n45
  let n98 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n97
  let n99 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n96 n98
  let n100 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n95 n99
  let n101 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n93 n100
  let n102 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n70 n101
  let n103 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.rem)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n24 n5
  let n104 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n103 n28
  let n105 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n19 n104
  let n106 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n105 n7
  let n107 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n106 n33
  let n108 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n20 n37
  let n109 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.rem)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n108 n5
  let n110 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n109 n28
  let n111 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n19 n110
  let n112 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n111 n7
  let n113 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n33 n112
  let n114 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n113 n45
  let n115 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n20 n49
  let n116 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.rem)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n115 n5
  let n117 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n116 n28
  let n118 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n19 n117
  let n119 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n118 n7
  let n120 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n33 n119
  let n121 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n120 n57
  let n122 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n114 n121
  let n123 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n107 n122
  let n124 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n123
  let n125 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n106
  let n126 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n114 n125
  let n127 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n121 n125
  let n128 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n112 n45
  let n129 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n128
  let n130 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n127 n129
  let n131 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n126 n130
  let n132 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n124 n131
  let n133 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n102 n132
  let n134 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n135 : SymTerm := SymTerm.const (140737488355328)
  let n136 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n134 n135
  let n137 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n138 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n136 n137
  let n139 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n140 : SymTerm := SymTerm.const (2147483648)
  let n141 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n139 n140
  let n142 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n138 n141
  let n143 : SymTerm := SymTerm.const (18446744073709551616)
  let n144 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n0 n143
  let n145 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 129 (PtxSem.Semantics.Width.w32)) n142 n144
  let n146 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n145 n15
  let n147 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n146 n14
  let n148 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tmapDim 64 1)
  let n149 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n147 n148
  let n150 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n14 n146
  let n151 : SymTerm := SymTerm.const (512)
  let n152 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n3 n151
  let n153 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n152 n11
  let n154 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n153 n18
  let n155 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n154 n32
  let n156 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n150 n155
  let n157 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.codes.problem.a" (PtxSem.Symbolic.SpecElemTy.real)) n156
  let n158 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n32
  let n159 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n149 n157 n158
  let n160 : SymTerm := SymTerm.const (15)
  let n161 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n9 n160
  let n162 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n8 n161
  let n163 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n14 n25
  let n164 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n163 n15
  let n165 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n162 n164
  let n166 : SymTerm := SymTerm.const (6)
  let n167 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n9 n166
  let n168 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n167 n25
  let n169 : SymTerm := SymTerm.const (224)
  let n170 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n168 n169
  let n171 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n165 n170
  let n172 : SymTerm := SymTerm.const (7)
  let n173 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n9 n172
  let n174 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n173 n25
  let n175 : SymTerm := SymTerm.const (576)
  let n176 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n174 n175
  let n177 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n171 n176
  let n178 : SymTerm := SymTerm.const (8)
  let n179 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n9 n178
  let n180 : SymTerm := SymTerm.const (1024)
  let n181 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n179 n180
  let n182 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n177 n181
  let n183 : SymTerm := SymTerm.const (4)
  let n184 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n9 n183
  let n185 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n184 n14
  let n186 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n185 n25
  let n187 : SymTerm := SymTerm.const (16)
  let n188 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n186 n187
  let n189 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n182 n188
  let n190 : SymTerm := SymTerm.const (32800)
  let n191 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n189 n190
  let n192 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initShared (PtxSem.Semantics.Width.w8)) n191
  let n193 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.decodeFloat { ebits := 4, mbits := 3, bias := 7, nonFinite := Spec.Numerics.NonFinite.fn }) n192
  let n194 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n133 n159 n193
  n194

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 0)
  let n2 : SymTerm := SymTerm.const (148)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n1 n2
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n0 n3
  let n5 : SymTerm := SymTerm.const (256)
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n4 n5
  let n7 : SymTerm := SymTerm.const (16)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n6 n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n4 n5
  let n10 : SymTerm := SymTerm.const (0)
  let n11 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.M" (PtxSem.Symbolic.SpecElemTy.nat)) n10
  let n12 : SymTerm := SymTerm.const (127)
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n11 n12
  let n14 : SymTerm := SymTerm.const (128)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n13 n14
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n15 n8
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.min) (PtxSem.Symbolic.ZTy.int)) n7 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n9 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n8 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n19 n14
  let n21 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.boxElem)
  let n22 : SymTerm := SymTerm.const (5)
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n21 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n20 n23
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n24 n11
  let n26 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n27 : SymTerm := SymTerm.const (140737488355328)
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n26 n27
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n28 n0
  let n30 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n31 : SymTerm := SymTerm.const (2147483648)
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n30 n31
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n29 n32
  let n34 : SymTerm := SymTerm.const (18446744073709551616)
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n1 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 129 (PtxSem.Semantics.Width.w32)) n33 n35
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n36 n14
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n23 n37
  let n39 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 1)
  let n40 : SymTerm := SymTerm.const (512)
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n39 n40
  let n42 : SymTerm := SymTerm.const (31)
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n21 n42
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n41 n43
  let n45 : SymTerm := SymTerm.const (32)
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n44 n45
  let n47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n46 n10
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n38 n47
  let n49 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.codes.problem.a" (PtxSem.Symbolic.SpecElemTy.real)) n48
  let n50 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n10
  let n51 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n25 n49 n50
  n51

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_91663a94fc.Functional.Buf90_Write1_Site433
