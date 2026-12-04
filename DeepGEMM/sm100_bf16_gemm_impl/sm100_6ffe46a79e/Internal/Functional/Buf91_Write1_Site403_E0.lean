import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 91 write 1 (site 403): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 4
- Kernel steps: 159, Spec steps: 21, Join steps: 15
- Replay plan: 68 obligations, 76 condRules, 17 kernel stages, 8 spec stages -/

namespace DeepGEMM.sm100_bf16_gemm_impl.sm100_6ffe46a79e.Functional.Buf91_Write1_Site403_E0
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (iter_1 ctaidZ ctaidX ctaidY iter_0 p_0 boxElem tmapDim_192_1 tmapDim_192_0 p_8 tid tmapStride_192_1 tmapBase_192 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_192_0 var_PtxSem_Symbolic_Var_tmapBox_192_1 var_PtxSem_Symbolic_Var_tmapSwizzle_192 : ℤ)
    (e_input_problem_b : List ℤ → ℝ)
    (e_input_problem_grouped_layout : List ℤ → ℤ)
    (e_sz_M : ℤ)
    (e_input_problem_mk_alignment : ℤ)
    (e_sz_G : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (cut_107 : ℤ → ℤ → ℤ)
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
  h_boxElem_hi : boxElem < 2048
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
  h_p_0_lo : (0 : ℤ) ≤ p_0
  h_p_0_hi : p_0 < (18446744073709551616 : ℤ)
  h_tmapDim_192_1_lo : (0 : ℤ) ≤ tmapDim_192_1
  h_tmapDim_192_1_hi : tmapDim_192_1 < (18446744073709551616 : ℤ)
  h_tmapDim_192_0_lo : (0 : ℤ) ≤ tmapDim_192_0
  h_tmapDim_192_0_hi : tmapDim_192_0 < (18446744073709551616 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_tmapStride_192_1_lo : (0 : ℤ) ≤ tmapStride_192_1
  h_tmapStride_192_1_hi : tmapStride_192_1 < (18446744073709551616 : ℤ)
  h_tmapBase_192_lo : (0 : ℤ) ≤ tmapBase_192
  h_tmapBase_192_hi : tmapBase_192 < (18446744073709551616 : ℤ)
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
  h_var_PtxSem_Symbolic_Var_tmapBox_192_0_lo : (0 : ℤ) ≤ var_PtxSem_Symbolic_Var_tmapBox_192_0
  h_var_PtxSem_Symbolic_Var_tmapBox_192_0_hi : var_PtxSem_Symbolic_Var_tmapBox_192_0 < (18446744073709551616 : ℤ)
  h_var_PtxSem_Symbolic_Var_tmapBox_192_1_lo : (0 : ℤ) ≤ var_PtxSem_Symbolic_Var_tmapBox_192_1
  h_var_PtxSem_Symbolic_Var_tmapBox_192_1_hi : var_PtxSem_Symbolic_Var_tmapBox_192_1 < (18446744073709551616 : ℤ)
  h_guard_0 : (¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ))))
  h_guard_1 : (¬ ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) = (2 : ℤ)))
  h_guard_2 : ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) = (1 : ℤ))
  h_guard_3 : (¬ ((toSigned .w32 ((if (((tid) % (32 : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)))) = (0 : ℤ)))
  h_guard_4 : (((((iter_1) % (2 : ℤ)) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = ((((iter_1 * (2 : ℤ)) + (iter_0 * (64 : ℤ))) % (18446744073709551616 : ℤ)) % (4 : ℤ)))
  h_guard_5 : ((0 : ℤ) ≤ iter_1)
  h_guard_6 : (iter_1 < (32 : ℤ))
  h_guard_7 : ((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)))))
  h_guard_8 : ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))
  h_guard_9 : ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))
  h_guard_10 : ((0 : ℤ) ≤ iter_0)
  h_guard_11 : (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ)))
  h_inView_0 : ((0 : ℤ) ≤ (((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)))
  h_inView_1 : ((((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) < (32768 : ℤ))
  h_inView_2 : ((0 : ℤ) ≤ (((iter_1 * (2 : ℤ)) + (iter_0 * (64 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_3 : ((((iter_1 * (2 : ℤ)) + (iter_0 * (64 : ℤ))) % (18446744073709551616 : ℤ)) < (85899345920 : ℤ))
  h_assert_0 : ((0 : ℤ) ≤ (cut_107 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))))
  h_assert_1 : ((cut_107 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) < (65536 : ℤ))
  h_assert_2 : ((if ((32768 : ℤ) ≤ (cut_107 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then ((cut_107 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) - (65536 : ℤ)) else (cut_107 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) = (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))))
  h_assert_3 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((0 : ℤ) ≤ (if ((32768 : ℤ) ≤ (cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (65536 : ℤ)) else (cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))))
  h_assert_4 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((if ((32768 : ℤ) ≤ (cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (65536 : ℤ)) else (cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) < (32 : ℤ)))
  h_assert_5 : ((0 : ℤ) ≤ (cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))))
  h_assert_6 : ((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) < (4294967296 : ℤ))
  h_assert_7 : ((if ((2147483648 : ℤ) ≤ (cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then ((cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ)))) - (4294967296 : ℤ)) else (cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_assert_8 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((0 : ℤ) ≤ (if ((2147483648 : ℤ) ≤ (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))))
  h_assert_9 : ((¬ ((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ (((((0 : ℤ) ≤ (toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ∧ ((toSigned .w64 (((Int.tmod ((toSigned .w64 (((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))))) ((1 : ℤ))) % (18446744073709551616 : ℤ)))) = (0 : ℤ))) ∧ ((toSigned .w64 ((((1 : ℤ) * ((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (4294967295 : ℤ))) ∧ (((0 : ℤ) ≤ iter_0) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))))) ∨ ((if ((2147483648 : ℤ) ≤ (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) < ((p_8 + (255 : ℤ)) / (256 : ℤ))))
  h_assert_10 : ((0 : ℤ) ≤ (cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))))
  h_assert_11 : ((cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) < (65536 : ℤ))
  h_assert_12 : ((if ((32768 : ℤ) ≤ (cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ))))) then ((cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) - (65536 : ℤ)) else (cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ))))) = (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))))
  h_assert_13 : ((0 : ℤ) ≤ (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))))
  h_assert_14 : ((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) < (4294967296 : ℤ))
  h_assert_15 : ((if ((2147483648 : ℤ) ≤ (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ))))) then ((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) - (4294967296 : ℤ)) else (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ))))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_assert_16 : ((0 : ℤ) ≤ (cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))
  h_assert_17 : ((cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) < (65536 : ℤ))
  h_assert_18 : ((if ((32768 : ℤ) ≤ (cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (65536 : ℤ)) else (cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) = (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))))
  h_assert_19 : ((0 : ℤ) ≤ (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))))
  h_assert_20 : ((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) < (4294967296 : ℤ))
  h_assert_21 : ((if ((2147483648 : ℤ) ≤ (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) then ((cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0)))) - (4294967296 : ℤ)) else (cut_112 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) (((0 : ℤ) + ((18446744073709551616 : ℤ) * iter_0))))) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_assert_22 : ((((if ((32768 : ℤ) ≤ (cut_107 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then (0 : ℤ) else (65536 : ℤ)) + (cut_107 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) - (65536 : ℤ)) = (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))))
  h_assert_23 : ((¬ (((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ ((0 : ℤ) ≤ iter_0)) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))) ∨ ((0 : ℤ) ≤ (((if ((32768 : ℤ) ≤ (cut_107 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then (0 : ℤ) else (65536 : ℤ)) + (cut_107 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) - (65536 : ℤ))))
  h_assert_24 : ((¬ (((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ ((0 : ℤ) ≤ iter_0)) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))) ∨ ((((if ((32768 : ℤ) ≤ (cut_107 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then (0 : ℤ) else (65536 : ℤ)) + (cut_107 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) - (65536 : ℤ)) < (32 : ℤ)))
  h_assert_25 : ((((if ((2147483648 : ℤ) ≤ (cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ)) + (cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) - (4294967296 : ℤ)) = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((p_8 + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))))
  h_assert_26 : ((¬ (((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ ((0 : ℤ) ≤ iter_0)) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))) ∨ ((0 : ℤ) ≤ (((if ((2147483648 : ℤ) ≤ (cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ)) + (cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) - (4294967296 : ℤ))))
  h_assert_27 : ((¬ (((¬ (ctaidX ≥ ((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) % (4294967296 : ℤ)))) ∧ ((0 : ℤ) ≤ iter_0)) ∧ (iter_0 < ((((((((((((((((p_8 + (255 : ℤ)) % (4294967296 : ℤ))) / (256 : ℤ)) * (32 : ℤ)) + (((-(ctaidX) - (1 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) / (4 : ℤ)) * (464320789 : ℤ)) / (4294967296 : ℤ)) % (4294967296 : ℤ))) / (4 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))))) ∨ ((((if ((2147483648 : ℤ) ≤ (cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) then (0 : ℤ) else (4294967296 : ℤ)) + (cut_112 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((iter_0 * (18446744073709551616 : ℤ))))) - (4294967296 : ℤ)) < ((p_8 + (255 : ℤ)) / (256 : ℤ))))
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
  h_pre_13 : (var_PtxSem_Symbolic_Var_tmapBox_192_0 = (64 : ℤ))
  h_pre_14 : (var_PtxSem_Symbolic_Var_tmapBox_192_1 = (128 : ℤ))
  h_pre_15 : ((if (var_PtxSem_Symbolic_Var_tmapSwizzle_192 = (0 : ℤ)) then (0 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_192 = (1 : ℤ)) then (32 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_192 = (2 : ℤ)) then (64 : ℤ) else (128 : ℤ)))) = (128 : ℤ))
  h_pre_16 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_M), (((0 : ℤ) ≤ (p_0 + (j_0 * (4 : ℤ)))) ∧ (((p_0 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_17 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4 : ℤ)), (∀ j_1 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (∀ j_2 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), ((((64 : ℤ) = var_PtxSem_Symbolic_Var_tmapBox_192_0) ∧ ((128 : ℤ) = var_PtxSem_Symbolic_Var_tmapBox_192_1)) ∧ (((128 : ℤ) = (if (var_PtxSem_Symbolic_Var_tmapSwizzle_192 = (0 : ℤ)) then (0 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_192 = (1 : ℤ)) then (32 : ℤ) else (if (var_PtxSem_Symbolic_Var_tmapSwizzle_192 = (2 : ℤ)) then (64 : ℤ) else (128 : ℤ))))) ∧ (((4096 : ℤ) = tmapDim_192_0) ∧ ((16384 : ℤ) = tmapDim_192_1)))))))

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
private lemma h_6ffe_bv_xor_16 (a b c : Nat) (ha : a < 8) (hb : b < 8) (hc : c < 16) :
    (16 * a + c) ^^^ (16 * b) = 16 * (a ^^^ b) + c := by
  have hab : a ^^^ b < 8 := Nat.xor_lt_two_pow (n := 3) ha hb
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor]
  by_cases hi4 : i < 4
  · have hbi : (16 * b).testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : (16 * b) / 2 ^ i % 2 = 0 := by interval_cases i <;> ((try norm_num); try omega)
      simp [this]
    rw [hbi, Bool.xor_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    congr 2; interval_cases i <;> ((try norm_num); try omega)
  · by_cases hi7 : i < 7
    · have h1 : (16 * a + c).testBit i = a.testBit (i - 4) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        congr 2; interval_cases i <;> ((try norm_num); try omega)
      have h2 : (16 * b).testBit i = b.testBit (i - 4) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        congr 2; interval_cases i <;> ((try norm_num); try omega)
      have h3 : (16 * (a ^^^ b) + c).testBit i = (a ^^^ b).testBit (i - 4) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        congr 2; interval_cases i <;> ((try norm_num); try omega)
      rw [h1, h2, h3, Nat.testBit_xor]
    · have hpow : 128 ≤ 2 ^ i := by
        have : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega); exact this
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega),
          Nat.testBit_lt_two_pow (by omega)]; rfl

private lemma h_6ffe_swiz_xor (m c : ℤ) (hm0 : 0 ≤ m) (hm1 : m < 16) (hc0 : 1 ≤ c) (hc1 : c ≤ 2) :
    let d : ℤ := (((m.toNat % 2 + 2 * c.toNat) ^^^ (m.toNat / 2) : Nat) : ℤ)
    let r : ℤ := m / 2
    0 ≤ d ∧ d < 8 ∧
    (8 : ℤ) * ((((d + r) % 2) + 2 * (((d / 2) + (r / 2)) % 2)) +
      4 * (((d / 4) + (r / 4)) % 2)) = 8 * (m % 2) + 16 * c := by
  intro d r; dsimp only [d, r]; interval_cases c <;> interval_cases m <;> decide

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {iter_1 ctaidZ ctaidX ctaidY iter_0 p_0 boxElem tmapDim_192_1 tmapDim_192_0 p_8 tid tmapStride_192_1 tmapBase_192 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_192_0 var_PtxSem_Symbolic_Var_tmapBox_192_1 var_PtxSem_Symbolic_Var_tmapSwizzle_192 : ℤ}
  {e_input_problem_b : List ℤ → ℝ}
  {e_input_problem_grouped_layout : List ℤ → ℤ}
  {e_sz_M : ℤ}
  {e_input_problem_mk_alignment : ℤ}
  {e_sz_G : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {cut_107 : ℤ → ℤ → ℤ}
  {cut_112 : ℤ → ℤ → ℤ}
  (H : CertHyps iter_1 ctaidZ ctaidX ctaidY iter_0 p_0 boxElem tmapDim_192_1 tmapDim_192_0 p_8 tid tmapStride_192_1 tmapBase_192 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ var_PtxSem_Symbolic_Var_tmapBox_192_0 var_PtxSem_Symbolic_Var_tmapBox_192_1 var_PtxSem_Symbolic_Var_tmapSwizzle_192 e_input_problem_b e_input_problem_grouped_layout e_sz_M e_input_problem_mk_alignment e_sz_G mem_32 memReal_32 cut_107 cut_112)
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
    ((((cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) * 1024 + p_0) % 18446744073709551616)) =
      p_0 + (cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) * 256) * 4) ∧
    ((p_0 + ((cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) * 256) % 4294967296 * 4)) % 18446744073709551616 =
      p_0 + (cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) * 256) * 4) ∧
    (toSigned .w32 (mem_32 (p_0 + (cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) * 256) * 4)) =
      e_input_problem_grouped_layout [cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) * 256]) ∧
    (e_input_problem_grouped_layout [cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) * 256] = -1 ∨
      (0 ≤ e_input_problem_grouped_layout [cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) * 256] ∧
       e_input_problem_grouped_layout [cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) * 256] < 4)) ∧
    (tmapDim_192_0 = 4096) ∧ (tmapDim_192_1 = 16384) ∧
    (0 ≤ iter_0 ∧ iter_0 < 4294967297) := by
  let K : ℤ := ((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))
  let T : ℤ := iter_0 * (18446744073709551616 : ℤ)
  have hK : K % 18446744073709551616 = K := by
    have := H.h_ctaidZ_lo; have := H.h_ctaidZ_hi
    have := H.h_ctaidX_lo; have := H.h_ctaidX_hi
    have := H.h_ctaidY_lo; have := H.h_ctaidY_hi
    dsimp only [K]; omega
  have hg := And.intro (And.intro H.h_guard_0 H.h_guard_10) H.h_guard_11
  have h23 := H.h_assert_23.resolve_left (not_not.mpr hg)
  have h24 := H.h_assert_24.resolve_left (not_not.mpr hg)
  have h26 := H.h_assert_26.resolve_left (not_not.mpr hg)
  have h27 := H.h_assert_27.resolve_left (not_not.mpr hg)
  have ha0 := H.h_assert_0; have ha1 := H.h_assert_1; have ha22 := H.h_assert_22
  have ha5 := H.h_assert_5; have ha6 := H.h_assert_6; have ha25 := H.h_assert_25
  rw [show (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % 18446744073709551616 = K from hK] at h23 h24 h26 h27 ha0 ha1 ha22 ha5 ha6 ha25
  have hp8 : p_8 = e_sz_M := H.h_pre_4
  have hM_lo : 0 < e_sz_M := by rw [← hp8]; exact H.h_pre_8
  have hM_hi : e_sz_M < 2147483648 := by rw [← hp8]; exact H.h_pre_9
  have hc112_b : 0 ≤ cut_112 K T ∧ cut_112 K T < (e_sz_M + 255) / 256 := by
    rw [hp8] at h27
    set c : ℤ := cut_112 K T; clear_value c
    split_ifs at h26 h27 <;> clear * - ha5 ha6 h26 h27 hM_lo hM_hi <;> omega
  have hc112_eq : cut_112 K T = ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) +
      (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) %
        (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) := by
    rw [hp8] at ha25
    have hlt : ¬ ((2147483648 : ℤ) ≤ cut_112 K T) := by clear * - hc112_b hM_hi; omega
    rw [if_neg hlt] at ha25
    linarith only [ha25]
  have hc107_b : 0 ≤ cut_107 K T ∧ cut_107 K T < 32 := by
    set c : ℤ := cut_107 K T; clear_value c
    split_ifs at h23 h24 <;> clear * - ha0 ha1 h23 h24 <;> omega
  have hc107_eq : cut_107 K T = (((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) /
      (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) := by
    rw [hp8] at ha22
    have hlt : ¬ ((32768 : ℤ) ≤ cut_107 K T) := by clear * - hc107_b; omega
    rw [if_neg hlt] at ha22
    linarith only [ha22]
  have hj_mem : cut_112 K T * 256 ∈ Finset.Ico (0 : ℤ) e_sz_M := by
    rw [Finset.mem_Ico]; clear * - hc112_b hM_lo; omega
  have h16 := H.h_pre_16 (cut_112 K T * 256) hj_mem
  have h1 := H.h_pre_1 (cut_112 K T * 256) hj_mem
  have h2 := H.h_pre_2 (cut_112 K T * 256) hj_mem
  have hG := H.h_pre_5
  have haddr1 : (cut_112 K T * 1024 + p_0) % 18446744073709551616 = p_0 + cut_112 K T * 256 * 4 := by
    have : cut_112 K T * 1024 + p_0 = p_0 + cut_112 K T * 256 * 4 := by ring
    rw [this]; exact Int.emod_eq_of_lt h16.1 (by clear * - h16; omega)
  have haddr2 : (p_0 + (cut_112 K T * 256) % 4294967296 * 4) % 18446744073709551616 = p_0 + cut_112 K T * 256 * 4 := by
    have hm1 : (cut_112 K T * 256) % 4294967296 = cut_112 K T * 256 := Int.emod_eq_of_lt (by clear * - hc112_b; omega) (by clear * - hc112_b hM_hi; omega)
    rw [hm1]; exact Int.emod_eq_of_lt h16.1 (by clear * - h16; omega)
  have h17 := H.h_pre_17 0 (by simp) 0 (by simp) 0 (by simp)
  have ht0 : tmapDim_192_0 = 4096 := h17.2.2.1.symm
  have ht1 : tmapDim_192_1 = 16384 := h17.2.2.2.symm
  have hi0_hi : iter_0 < 4294967297 := by
    have h7 := H.h_guard_7; have h9 := H.h_guard_9; have h11 := H.h_guard_11
    set U : ℤ := (((((((((p_8 + 255) % 4294967296) / 256) * 32) + ((-ctaidX - 1) % 4294967296)) % 4294967296) / 4 * 464320789) / 4294967296) % 4294967296) / 4
    have hU : 0 ≤ U ∧ U < 1073741824 := by clear * -; omega
    clear_value U
    unfold PtxSem.Semantics.toSigned at h7 h9; simp only [PtxSem.Semantics.Width.bits, one_mul] at h7 h9
    split_ifs at h7 h9 <;> clear * - hU h7 h9 h11 <;> omega
  exact ⟨hK, hc112_b, hc112_eq, hc107_b, hc107_eq, haddr1, haddr2, h2.2, by rw [← hG] at h1; exact h1.1, ht0, ht1, H.h_guard_10, hi0_hi⟩

private lemma h_kl_eq_normS :
    (let _s0 : ℤ := (((iter_1 + (2 : ℤ)) / (4 : ℤ)) - (1 : ℤ));
    let _p1 : Prop := ((0 : ℤ) ≤ _s0);
    let _s2 : ℤ := ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ));
    let _s3 : ℤ := (cut_107 (_s2) ((iter_0 * (18446744073709551616 : ℤ))));
    let _s4 : ℤ := (mem_32 (((p_0 + ((((cut_112 (_s2) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) % (4294967296 : ℤ)) * (4 : ℤ))) % (18446744073709551616 : ℤ))));
    let _p5 : Prop := ((toSigned .w32 (_s4)) > (0 : ℤ));
    let _s6 : ℤ := ((((_s3 * (128 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + (if _p5 then (_s4 * (4096 : ℤ)) else (0 : ℤ))) % (4294967296 : ℤ));
    let _p7 : Prop := ((((_s6) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ));
    let _p8 : Prop := (_s6 < tmapDim_192_1);
    let _p9 : Prop := (_p7 ∧ _p8);
    let _s10 : ℤ := ((toSigned .w32 ((_s3) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    let _s11 : ℤ := ((if _p5 then ((toSigned .w32 _s4) % (18446744073709551616 : ℤ)) else (0 : ℤ)) + ((Int.tdiv ((toSigned .w64 (_s10))) ((32 : ℤ))) % (18446744073709551616 : ℤ)));
    let _s12 : ℤ := (((toSigned .w32 (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) + (((Int.tmod ((toSigned .w64 (_s10))) ((32 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ));
    let _s13 : ℤ := (((iter_1 + (1 : ℤ)) / (4 : ℤ)) - (1 : ℤ));
    let _p14 : Prop := ((0 : ℤ) ≤ _s13);
    let _s15 : ℤ := ((((((iter_1 + (3 : ℤ)) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (368 : ℤ)) % (4294967296 : ℤ));
    let _s16 : ℤ := ((((((iter_1 + (1 : ℤ)) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (112 : ℤ)) % (4294967296 : ℤ));
    (if ((((iter_1) % (2 : ℤ)) = (0 : ℤ)) ∧ ((¬ _p1) ∨ (_p1 ∧ (_s0 ≤ ((iter_1 / (4 : ℤ)) - (1 : ℤ)))))) then (if _p9 then (e_input_problem_b [_s11, _s12, ((((toSigned .w32 (((iter_1 / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)) + ((((boxElem) % (16 : ℤ)) + (16 : ℤ)) % (18446744073709551616 : ℤ)))]) else (((0 : ℤ)) : ℝ)) else (if ((((iter_1) % (2 : ℤ)) = (1 : ℤ)) ∧ ((¬ _p14) ∨ (_p14 ∧ (_s13 ≤ (((iter_1 + (3 : ℤ)) / (4 : ℤ)) - (2 : ℤ)))))) then (if (((((((_s15) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s15 < tmapDim_192_0)) ∧ _p7) ∧ _p8) then (e_input_problem_b [_s11, _s12, ((((toSigned .w32 ((((iter_1 + (3 : ℤ)) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)) + (((boxElem) % (16 : ℤ)) - (368 : ℤ)))]) else (((0 : ℤ)) : ℝ)) else (if ((((iter_1) % (2 : ℤ)) = (0 : ℤ)) ∧ _p1) then (if _p9 then (e_input_problem_b [_s11, _s12, ((((toSigned .w32 ((((iter_1 + (2 : ℤ)) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)) + (((boxElem) % (16 : ℤ)) - (240 : ℤ)))]) else (((0 : ℤ)) : ℝ)) else (if (((((((_s16) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s16 < tmapDim_192_0)) ∧ _p7) ∧ _p8) then (e_input_problem_b [_s11, _s12, ((((toSigned .w32 ((((iter_1 + (1 : ℤ)) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)) + (((boxElem) % (16 : ℤ)) - (112 : ℤ)))]) else (((0 : ℤ)) : ℝ)))))) =
    (e_input_problem_b [(max ((0 : ℤ)) ((e_input_problem_grouped_layout [((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)))]))), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) % (32 : ℤ)) * (128 : ℤ))), ((((boxElem) % (16 : ℤ)) + (iter_1 * (128 : ℤ))) + (16 : ℤ))]) := by
  obtain ⟨hK, _, hc112_eq, hc107_b, _, _, haddr2, hmem_gl, hgl_rng, ht0, ht1, _, _⟩ := h_grouped_facts H
  have hb0 := H.h_boxElem_lo; have hb1 := H.h_boxElem_hi
  have hi0 := H.h_iter_1_lo; have hi1 := H.h_iter_1_hi
  extract_lets s0 p1 s2 s3 s4 p5 s6 p7 p8 p9 s10 s11 s12 s13 p14 s15 s16
  have hs2_val : s2 = ((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)) := by dsimp only [s2]; exact hK
  have hs3_b : 0 ≤ s3 ∧ s3 < 32 := by dsimp only [s3]; rw [hs2_val]; exact hc107_b
  have hs4_addr : s4 = mem_32 (p_0 + (cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) * 256) * 4) := by
    dsimp only [s4]; rw [hs2_val, haddr2]
  have hs4_rng := H.h_mem_32_range (p_0 + (cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) * 256) * 4)
  rw [← hs4_addr] at hs4_rng hmem_gl
  have hp5_val : (if p5 then s4 else 0) = max 0 (e_input_problem_grouped_layout [cut_112 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256]) := by
    rw [← hmem_gl]; dsimp only [p5]; unfold PtxSem.Semantics.toSigned; simp only [PtxSem.Semantics.Width.bits]
    split_ifs <;> clear * - hs4_rng <;> omega
  have hp5_bound : 0 ≤ (if p5 then s4 else 0) ∧ (if p5 then s4 else 0) < 4 := by
    rw [hp5_val]; rcases hgl_rng with h | h <;> omega
  have hs10_val : s10 = s3 := by
    dsimp only [s10]; rw [h_6ffe_toSigned32_eq _ hs3_b.1 (by clear * - hs3_b; omega)]; clear * - hs3_b; omega
  have hs10_64 : PtxSem.Semantics.toSigned .w64 s10 = s3 := by
    rw [hs10_val]; unfold PtxSem.Semantics.toSigned; simp only [PtxSem.Semantics.Width.bits]; clear * - hs3_b; omega
  have hs11_val : s11 = max 0 (e_input_problem_grouped_layout [((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)))]) := by
    have hidx : cut_112 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256 =
        ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) := by
      rw [hc112_eq]; ring
    rw [← hidx, ← hp5_val]; dsimp only [s11]; rw [hs10_64]
    have htd : Int.tdiv s3 32 = 0 := by rw [Int.tdiv_eq_ediv_of_nonneg hs3_b.1]; clear * - hs3_b; omega
    rw [htd]; dsimp only [p5]; unfold PtxSem.Semantics.toSigned; simp only [PtxSem.Semantics.Width.bits]
    split_ifs <;> clear * - hs4_rng <;> omega
  have hs12_val : s12 = (boxElem / 16) % 18446744073709551616 + (cut_107 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) % 32) * 128 := by
    dsimp only [s12]; rw [hs10_64]
    have htm : Int.tmod s3 32 = s3 := by rw [Int.tmod_eq_emod_of_nonneg hs3_b.1]; clear * - hs3_b; omega
    have hbe_m : (boxElem / 16) % 18446744073709551616 = boxElem / 16 := by clear * - hb0 hb1; omega
    rw [htm, hbe_m, h_6ffe_toSigned32_eq _ (by clear * - hb0; omega) (by clear * - hb1; omega)]
    have hsm : s3 % 18446744073709551616 = s3 := by clear * - hs3_b; omega
    have hsm32 : s3 % 32 = s3 := by clear * - hs3_b; omega
    have hs3_eq : s3 = cut_107 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) := by dsimp only [s3]; rw [hs2_val]
    rw [hsm, ← hs3_eq, hsm32]; clear * - hs3_b hb0 hb1; omega
  have hs6_val : s6 = s3 * 128 + boxElem / 16 + (if p5 then s4 else 0) * 4096 := by
    dsimp only [s6]
    have hbe_m : (boxElem / 16) % 18446744073709551616 = boxElem / 16 := by clear * - hb0 hb1; omega
    rw [hbe_m, show (if p5 then s4 * 4096 else 0) = (if p5 then s4 else 0) * 4096 by split_ifs <;> ring]
    clear * - hs3_b hb0 hb1 hp5_bound; omega
  have hp7_t : p7 := by dsimp only [p7]; rw [hs6_val]; clear * - hs3_b hb0 hb1 hp5_bound; omega
  have hp8_t : p8 := by dsimp only [p8]; rw [hs6_val, ht1]; clear * - hs3_b hb0 hb1 hp5_bound; omega
  have hp9_t : p9 := ⟨hp7_t, hp8_t⟩
  have hts_i0 : PtxSem.Semantics.toSigned .w32 ((iter_1 / 4) % 4294967296) % 18446744073709551616 = iter_1 / 4 := by
    rw [h_6ffe_toSigned32_eq _ (by clear * - hi0; omega) (by clear * - hi1; omega)]; clear * - hi0 hi1; omega
  have hts_i1 : PtxSem.Semantics.toSigned .w32 (((iter_1 + 1) / 4) % 4294967296) % 18446744073709551616 = (iter_1 + 1) / 4 := by
    rw [h_6ffe_toSigned32_eq _ (by clear * - hi0; omega) (by clear * - hi1; omega)]; clear * - hi0 hi1; omega
  have hts_i2 : PtxSem.Semantics.toSigned .w32 (((iter_1 + 2) / 4) % 4294967296) % 18446744073709551616 = (iter_1 + 2) / 4 := by
    rw [h_6ffe_toSigned32_eq _ (by clear * - hi0; omega) (by clear * - hi1; omega)]; clear * - hi0 hi1; omega
  have hts_i3 : PtxSem.Semantics.toSigned .w32 (((iter_1 + 3) / 4) % 4294967296) % 18446744073709551616 = (iter_1 + 3) / 4 := by
    rw [h_6ffe_toSigned32_eq _ (by clear * - hi0; omega) (by clear * - hi1; omega)]; clear * - hi0 hi1; omega
  simp only [hp7_t, hp8_t, hp9_t, if_true, and_true, hs11_val, hs12_val, hts_i0, hts_i1, hts_i2, hts_i3, ht0]
  dsimp only [s0, p1, s13, p14, s15, s16]
  have hmod : iter_1 % 4 = 0 ∨ iter_1 % 4 = 1 ∨ iter_1 % 4 = 2 ∨ iter_1 % 4 = 3 := by clear * - hi0; omega
  rcases hmod with hm4 | hm4 | hm4 | hm4
  · rw [if_pos (by clear * - hi0 hi1 hm4; omega)]
    congr 1; simp only [List.cons.injEq, and_true, true_and]; clear * - hi0 hi1 hm4; omega
  · rw [if_neg (by clear * - hi0 hi1 hm4; omega), if_pos (by clear * - hi0 hi1 hm4; omega)]
    rw [if_pos (by clear * - hi0 hi1 hb0 hb1 hm4; omega)]
    congr 1; simp only [List.cons.injEq, and_true, true_and]; clear * - hi0 hi1 hm4; omega
  · rw [if_neg (by clear * - hi0 hi1 hm4; omega), if_neg (by clear * - hi0 hi1 hm4; omega), if_pos (by clear * - hi0 hi1 hm4; omega)]
    congr 1; simp only [List.cons.injEq, and_true, true_and]; clear * - hi0 hi1 hm4; omega
  · rw [if_neg (by clear * - hi0 hi1 hm4; omega), if_neg (by clear * - hi0 hi1 hm4; omega), if_neg (by clear * - hi0 hi1 hm4; omega)]
    rw [if_pos (by clear * - hi0 hi1 hb0 hb1 hm4; omega)]
    congr 1; simp only [List.cons.injEq, and_true, true_and]; clear * - hi0 hi1 hm4; omega

theorem milestone_normK_eq_normS :
    (let _s0 : ℤ := (((iter_1 + (2 : ℤ)) / (4 : ℤ)) - (1 : ℤ));
    let _p1 : Prop := ((0 : ℤ) ≤ _s0);
    let _s2 : ℤ := (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)));
    let _s3 : ℤ := (cut_107 (_s2) ((iter_0 * (18446744073709551616 : ℤ))));
    let _s4 : ℤ := (mem_32 (((((cut_112 (_s2) ((iter_0 * (18446744073709551616 : ℤ)))) * (1024 : ℤ)) + p_0) % (18446744073709551616 : ℤ))));
    let _p5 : Prop := ((toSigned .w32 (_s4)) > (0 : ℤ));
    let _s6 : ℤ := ((((_s3 * (128 : ℤ)) + (if _p5 then (_s4 * (4096 : ℤ)) else (0 : ℤ))) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ));
    let _p7 : Prop := ((((_s6) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ));
    let _p8 : Prop := (_s6 < tmapDim_192_1);
    let _p9 : Prop := (_p7 ∧ _p8);
    let _s10 : ℤ := ((_s3 / (32 : ℤ)) + (if _p5 then _s4 else (0 : ℤ)));
    let _s11 : ℤ := ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + ((_s3 % (32 : ℤ)) * (128 : ℤ)));
    let _s12 : ℤ := (((iter_1 + (1 : ℤ)) / (4 : ℤ)) - (1 : ℤ));
    let _p13 : Prop := ((0 : ℤ) ≤ _s12);
    let _s14 : ℤ := (((iter_1 + (3 : ℤ)) / (4 : ℤ)) * (512 : ℤ));
    let _s15 : ℤ := ((_s14 + (((boxElem) % (16 : ℤ)) - (368 : ℤ))) % (4294967296 : ℤ));
    let _s16 : ℤ := (((iter_1 + (1 : ℤ)) / (4 : ℤ)) * (512 : ℤ));
    let _s17 : ℤ := ((_s16 + (((boxElem) % (16 : ℤ)) - (112 : ℤ))) % (4294967296 : ℤ));
    (if ((((iter_1) % (2 : ℤ)) = (0 : ℤ)) ∧ ((¬ _p1) ∨ (_p1 ∧ (_s0 ≤ ((iter_1 / (4 : ℤ)) - (1 : ℤ)))))) then (if _p9 then (e_input_problem_b [_s10, _s11, ((((boxElem) % (16 : ℤ)) + ((iter_1 / (4 : ℤ)) * (512 : ℤ))) + (16 : ℤ))]) else (((0 : ℤ)) : ℝ)) else (if ((((iter_1) % (2 : ℤ)) = (1 : ℤ)) ∧ ((¬ _p13) ∨ (_p13 ∧ (_s12 ≤ (((iter_1 + (3 : ℤ)) / (4 : ℤ)) - (2 : ℤ)))))) then (if (((((((_s15) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s15 < tmapDim_192_0)) ∧ _p7) ∧ _p8) then (e_input_problem_b [_s10, _s11, ((((boxElem) % (16 : ℤ)) + _s14) - (368 : ℤ))]) else (((0 : ℤ)) : ℝ)) else (if ((((iter_1) % (2 : ℤ)) = (0 : ℤ)) ∧ _p1) then (if _p9 then (e_input_problem_b [_s10, _s11, ((((boxElem) % (16 : ℤ)) + (((iter_1 + (2 : ℤ)) / (4 : ℤ)) * (512 : ℤ))) - (240 : ℤ))]) else (((0 : ℤ)) : ℝ)) else (if (((((((_s17) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s17 < tmapDim_192_0)) ∧ _p7) ∧ _p8) then (e_input_problem_b [_s10, _s11, ((((boxElem) % (16 : ℤ)) + _s16) - (112 : ℤ))]) else (((0 : ℤ)) : ℝ)))))) =
    (e_input_problem_b [(max ((0 : ℤ)) ((e_input_problem_grouped_layout [((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)))]))), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) % (32 : ℤ)) * (128 : ℤ))), ((((boxElem) % (16 : ℤ)) + (iter_1 * (128 : ℤ))) + (16 : ℤ))]) := by
  obtain ⟨_, _, hc112_eq, hc107_b, _, haddr1, _, hmem_gl, hgl_rng, ht0, ht1, _, _⟩ := h_grouped_facts H
  have hb0 := H.h_boxElem_lo; have hb1 := H.h_boxElem_hi
  have hi0 := H.h_iter_1_lo; have hi1 := H.h_iter_1_hi
  extract_lets s0 p1 s2 s3 s4 p5 s6 p7 p8 p9 s10 s11 s12 p13 s14 s15 s16 s17
  have hs3_b : 0 ≤ s3 ∧ s3 < 32 := hc107_b
  have hs4_addr : s4 = mem_32 (p_0 + (cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) * 256) * 4) := by
    dsimp only [s4, s2]; rw [haddr1]
  have hs4_rng := H.h_mem_32_range (p_0 + (cut_112 (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) (iter_0 * (18446744073709551616 : ℤ)) * 256) * 4)
  rw [← hs4_addr] at hs4_rng hmem_gl
  have hp5_val : (if p5 then s4 else 0) = max 0 (e_input_problem_grouped_layout [cut_112 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256]) := by
    rw [← hmem_gl]; dsimp only [p5]; unfold PtxSem.Semantics.toSigned; simp only [PtxSem.Semantics.Width.bits]
    split_ifs <;> clear * - hs4_rng <;> omega
  have hp5_bound : 0 ≤ (if p5 then s4 else 0) ∧ (if p5 then s4 else 0) < 4 := by
    rw [hp5_val]; rcases hgl_rng with h | h <;> omega
  have hs10_val : s10 = max 0 (e_input_problem_grouped_layout [((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)))]) := by
    have hidx : cut_112 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) * 256 =
        ((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ))) := by
      rw [hc112_eq]; ring
    rw [← hidx, ← hp5_val]; dsimp only [s10]
    have hd : s3 / 32 = 0 := by clear * - hs3_b; omega
    rw [hd, zero_add]
  have hs6_val : s6 = s3 * 128 + (if p5 then s4 else 0) * 4096 + boxElem / 16 := by
    dsimp only [s6]
    have hbe_m : (boxElem / 16) % 18446744073709551616 = boxElem / 16 := by clear * - hb0 hb1; omega
    rw [hbe_m, show (if p5 then s4 * 4096 else 0) = (if p5 then s4 else 0) * 4096 by split_ifs <;> ring]
    clear * - hs3_b hb0 hb1 hp5_bound; omega
  have hp7_t : p7 := by dsimp only [p7]; rw [hs6_val]; clear * - hs3_b hb0 hb1 hp5_bound; omega
  have hp8_t : p8 := by dsimp only [p8]; rw [hs6_val, ht1]; clear * - hs3_b hb0 hb1 hp5_bound; omega
  have hp9_t : p9 := ⟨hp7_t, hp8_t⟩
  simp only [hp7_t, hp8_t, hp9_t, if_true, and_true, hs10_val, ht0]
  dsimp only [s0, p1, s11, s12, p13, s14, s15, s16, s17, s3, s2]
  have hmod : iter_1 % 4 = 0 ∨ iter_1 % 4 = 1 ∨ iter_1 % 4 = 2 ∨ iter_1 % 4 = 3 := by clear * - hi0; omega
  rcases hmod with hm4 | hm4 | hm4 | hm4
  · rw [if_pos (by clear * - hi0 hi1 hm4; omega)]
    congr 1; simp only [List.cons.injEq, and_true, true_and]; clear * - hi0 hi1 hm4; omega
  · rw [if_neg (by clear * - hi0 hi1 hm4; omega), if_pos (by clear * - hi0 hi1 hm4; omega)]
    rw [if_pos (by clear * - hi0 hi1 hb0 hb1 hm4; omega)]
    congr 1; simp only [List.cons.injEq, and_true, true_and]; clear * - hi0 hi1 hm4; omega
  · rw [if_neg (by clear * - hi0 hi1 hm4; omega), if_neg (by clear * - hi0 hi1 hm4; omega), if_pos (by clear * - hi0 hi1 hm4; omega)]
    congr 1; simp only [List.cons.injEq, and_true, true_and]; clear * - hi0 hi1 hm4; omega
  · rw [if_neg (by clear * - hi0 hi1 hm4; omega), if_neg (by clear * - hi0 hi1 hm4; omega), if_neg (by clear * - hi0 hi1 hm4; omega)]
    rw [if_pos (by clear * - hi0 hi1 hb0 hb1 hm4; omega)]
    congr 1; simp only [List.cons.injEq, and_true, true_and]; clear * - hi0 hi1 hm4; omega

theorem milestone_kl_eq_normK :
    (let _s0 : ℤ := (((iter_1 + (2 : ℤ)) / (4 : ℤ)) - (1 : ℤ));
    let _p1 : Prop := ((0 : ℤ) ≤ _s0);
    let _s2 : ℤ := ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ));
    let _s3 : ℤ := (cut_107 (_s2) ((iter_0 * (18446744073709551616 : ℤ))));
    let _s4 : ℤ := (mem_32 (((p_0 + ((((cut_112 (_s2) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) % (4294967296 : ℤ)) * (4 : ℤ))) % (18446744073709551616 : ℤ))));
    let _p5 : Prop := ((toSigned .w32 (_s4)) > (0 : ℤ));
    let _s6 : ℤ := ((((_s3 * (128 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + (if _p5 then (_s4 * (4096 : ℤ)) else (0 : ℤ))) % (4294967296 : ℤ));
    let _p7 : Prop := ((((_s6) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ));
    let _p8 : Prop := (_s6 < tmapDim_192_1);
    let _p9 : Prop := (_p7 ∧ _p8);
    let _s10 : ℤ := ((toSigned .w32 ((_s3) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    let _s11 : ℤ := ((if _p5 then ((toSigned .w32 _s4) % (18446744073709551616 : ℤ)) else (0 : ℤ)) + ((Int.tdiv ((toSigned .w64 (_s10))) ((32 : ℤ))) % (18446744073709551616 : ℤ)));
    let _s12 : ℤ := (((toSigned .w32 (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) + (((Int.tmod ((toSigned .w64 (_s10))) ((32 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ));
    let _s13 : ℤ := (((iter_1 + (1 : ℤ)) / (4 : ℤ)) - (1 : ℤ));
    let _p14 : Prop := ((0 : ℤ) ≤ _s13);
    let _s15 : ℤ := ((((((iter_1 + (3 : ℤ)) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (368 : ℤ)) % (4294967296 : ℤ));
    let _s16 : ℤ := ((((((iter_1 + (1 : ℤ)) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (112 : ℤ)) % (4294967296 : ℤ));
    (if ((((iter_1) % (2 : ℤ)) = (0 : ℤ)) ∧ ((¬ _p1) ∨ (_p1 ∧ (_s0 ≤ ((iter_1 / (4 : ℤ)) - (1 : ℤ)))))) then (if _p9 then (e_input_problem_b [_s11, _s12, ((((toSigned .w32 (((iter_1 / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)) + ((((boxElem) % (16 : ℤ)) + (16 : ℤ)) % (18446744073709551616 : ℤ)))]) else (((0 : ℤ)) : ℝ)) else (if ((((iter_1) % (2 : ℤ)) = (1 : ℤ)) ∧ ((¬ _p14) ∨ (_p14 ∧ (_s13 ≤ (((iter_1 + (3 : ℤ)) / (4 : ℤ)) - (2 : ℤ)))))) then (if (((((((_s15) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s15 < tmapDim_192_0)) ∧ _p7) ∧ _p8) then (e_input_problem_b [_s11, _s12, ((((toSigned .w32 ((((iter_1 + (3 : ℤ)) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)) + (((boxElem) % (16 : ℤ)) - (368 : ℤ)))]) else (((0 : ℤ)) : ℝ)) else (if ((((iter_1) % (2 : ℤ)) = (0 : ℤ)) ∧ _p1) then (if _p9 then (e_input_problem_b [_s11, _s12, ((((toSigned .w32 ((((iter_1 + (2 : ℤ)) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)) + (((boxElem) % (16 : ℤ)) - (240 : ℤ)))]) else (((0 : ℤ)) : ℝ)) else (if (((((((_s16) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s16 < tmapDim_192_0)) ∧ _p7) ∧ _p8) then (e_input_problem_b [_s11, _s12, ((((toSigned .w32 ((((iter_1 + (1 : ℤ)) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)) + (((boxElem) % (16 : ℤ)) - (112 : ℤ)))]) else (((0 : ℤ)) : ℝ)))))) =
    (let _s0 : ℤ := (((iter_1 + (2 : ℤ)) / (4 : ℤ)) - (1 : ℤ));
    let _p1 : Prop := ((0 : ℤ) ≤ _s0);
    let _s2 : ℤ := (((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)));
    let _s3 : ℤ := (cut_107 (_s2) ((iter_0 * (18446744073709551616 : ℤ))));
    let _s4 : ℤ := (mem_32 (((((cut_112 (_s2) ((iter_0 * (18446744073709551616 : ℤ)))) * (1024 : ℤ)) + p_0) % (18446744073709551616 : ℤ))));
    let _p5 : Prop := ((toSigned .w32 (_s4)) > (0 : ℤ));
    let _s6 : ℤ := ((((_s3 * (128 : ℤ)) + (if _p5 then (_s4 * (4096 : ℤ)) else (0 : ℤ))) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ));
    let _p7 : Prop := ((((_s6) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ));
    let _p8 : Prop := (_s6 < tmapDim_192_1);
    let _p9 : Prop := (_p7 ∧ _p8);
    let _s10 : ℤ := ((_s3 / (32 : ℤ)) + (if _p5 then _s4 else (0 : ℤ)));
    let _s11 : ℤ := ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + ((_s3 % (32 : ℤ)) * (128 : ℤ)));
    let _s12 : ℤ := (((iter_1 + (1 : ℤ)) / (4 : ℤ)) - (1 : ℤ));
    let _p13 : Prop := ((0 : ℤ) ≤ _s12);
    let _s14 : ℤ := (((iter_1 + (3 : ℤ)) / (4 : ℤ)) * (512 : ℤ));
    let _s15 : ℤ := ((_s14 + (((boxElem) % (16 : ℤ)) - (368 : ℤ))) % (4294967296 : ℤ));
    let _s16 : ℤ := (((iter_1 + (1 : ℤ)) / (4 : ℤ)) * (512 : ℤ));
    let _s17 : ℤ := ((_s16 + (((boxElem) % (16 : ℤ)) - (112 : ℤ))) % (4294967296 : ℤ));
    (if ((((iter_1) % (2 : ℤ)) = (0 : ℤ)) ∧ ((¬ _p1) ∨ (_p1 ∧ (_s0 ≤ ((iter_1 / (4 : ℤ)) - (1 : ℤ)))))) then (if _p9 then (e_input_problem_b [_s10, _s11, ((((boxElem) % (16 : ℤ)) + ((iter_1 / (4 : ℤ)) * (512 : ℤ))) + (16 : ℤ))]) else (((0 : ℤ)) : ℝ)) else (if ((((iter_1) % (2 : ℤ)) = (1 : ℤ)) ∧ ((¬ _p13) ∨ (_p13 ∧ (_s12 ≤ (((iter_1 + (3 : ℤ)) / (4 : ℤ)) - (2 : ℤ)))))) then (if (((((((_s15) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s15 < tmapDim_192_0)) ∧ _p7) ∧ _p8) then (e_input_problem_b [_s10, _s11, ((((boxElem) % (16 : ℤ)) + _s14) - (368 : ℤ))]) else (((0 : ℤ)) : ℝ)) else (if ((((iter_1) % (2 : ℤ)) = (0 : ℤ)) ∧ _p1) then (if _p9 then (e_input_problem_b [_s10, _s11, ((((boxElem) % (16 : ℤ)) + (((iter_1 + (2 : ℤ)) / (4 : ℤ)) * (512 : ℤ))) - (240 : ℤ))]) else (((0 : ℤ)) : ℝ)) else (if (((((((_s17) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s17 < tmapDim_192_0)) ∧ _p7) ∧ _p8) then (e_input_problem_b [_s10, _s11, ((((boxElem) % (16 : ℤ)) + _s16) - (112 : ℤ))]) else (((0 : ℤ)) : ℝ)))))) :=
  (h_kl_eq_normS H).trans (milestone_normK_eq_normS H).symm

theorem milestone_normS_eq_rawS :
    (e_input_problem_b [(max ((0 : ℤ)) ((e_input_problem_grouped_layout [((((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (2048 : ℤ)) + ((((ctaidX + (iter_0 * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (iter_0 * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (256 : ℤ)))]))), ((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((cut_107 ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ)))) ((iter_0 * (18446744073709551616 : ℤ)))) % (32 : ℤ)) * (128 : ℤ))), ((((boxElem) % (16 : ℤ)) + (iter_1 * (128 : ℤ))) + (16 : ℤ))]) =
    (e_input_problem_b [(max ((0 : ℤ)) ((e_input_problem_grouped_layout [(((((ctaidX + (((((iter_1 * (2 : ℤ)) + (iter_0 * (64 : ℤ))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (((((iter_1 * (2 : ℤ)) + (iter_0 * (64 : ℤ))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (((((iter_1 * (2 : ℤ)) + (iter_0 * (64 : ℤ))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ))]))), (((((ctaidX + (((((iter_1 * (2 : ℤ)) + (iter_0 * (64 : ℤ))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (((((iter_1 * (2 : ℤ)) + (iter_0 * (64 : ℤ))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) % (8192 : ℤ)) / (64 : ℤ))), ((((((iter_1 * (2 : ℤ)) + (iter_0 * (64 : ℤ))) % (18446744073709551616 : ℤ)) % (64 : ℤ)) * (64 : ℤ)) + (((8 : ℤ) * (((((((((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) + (((((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) / (64 : ℤ)) % (8 : ℤ))) % (2 : ℤ)) + ((2 : ℤ) * ((((((((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) / (2 : ℤ)) + ((((((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) / (64 : ℤ)) % (8 : ℤ)) / (2 : ℤ))) % (2 : ℤ)))) + ((4 : ℤ) * ((((((((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) / (4 : ℤ)) + ((((((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) / (64 : ℤ)) % (8 : ℤ)) / (4 : ℤ))) % (2 : ℤ))))) + ((((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) % (8 : ℤ))))]) := by
  obtain ⟨_, _, hc112_eq, hc107_b, hc107_eq, _, _, _, _, _, _, hi0_lo, hi0_hi⟩ := h_grouped_facts H
  have hb0 := H.h_boxElem_lo; have hb1 := H.h_boxElem_hi
  have hi1_lo := H.h_iter_1_lo; have hi1_hi := H.h_iter_1_hi
  have hs0_mod : (iter_1 * 2 + iter_0 * 64) % 18446744073709551616 = iter_1 * 2 + iter_0 * 64 := by clear * - hi0_lo hi0_hi hi1_lo hi1_hi; omega
  have hs0_d64 : (iter_1 * 2 + iter_0 * 64) / 64 = iter_0 := by clear * - hi0_lo hi1_lo hi1_hi; omega
  have hs0_m64 : (iter_1 * 2 + iter_0 * 64) % 64 = iter_1 * 2 := by clear * - hi0_lo hi1_lo hi1_hi; omega
  obtain ⟨q, hq_def⟩ : ∃ q : ℤ, q = boxElem / 128 := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m : ℤ, m = (boxElem / 8) % 16 := ⟨_, rfl⟩
  obtain ⟨b0, hb_def⟩ : ∃ b0 : ℤ, b0 = boxElem % 8 := ⟨_, rfl⟩
  have hq : 0 ≤ q ∧ q < 16 := by rw [hq_def]; clear * - hb0 hb1; omega
  have hm : 0 ≤ m ∧ m < 16 := by rw [hm_def]; clear * - hb0 hb1; omega
  have hb : 0 ≤ b0 ∧ b0 < 8 := by rw [hb_def]; clear * - hb0 hb1; omega
  have hbe : boxElem = 128 * q + 8 * m + b0 := by rw [hq_def, hm_def, hb_def]; clear * - hb0 hb1; omega
  have hd16 : (boxElem / 16) % 18446744073709551616 = 8 * q + m / 2 := by clear * - hbe hq hm hb; omega
  have hm16 : boxElem % 16 = 8 * (m % 2) + b0 := by clear * - hbe hq hm hb; omega
  set d4 : ℤ := (((m.toNat % 2 + 2 * (1 : ℤ).toNat) ^^^ (m.toNat / 2) : Nat) : ℤ)
  have hsw := h_6ffe_swiz_xor m 1 hm.1 hm.2 (by omega) (by omega)
  have hd4_lo : 0 ≤ d4 := hsw.1
  have hd4_hi : d4 < 8 := hsw.2.1
  have hd4_swiz : (8 : ℤ) * ((((d4 + m / 2) % 2) + 2 * (((d4 / 2) + ((m / 2) / 2)) % 2)) +
      4 * (((d4 / 4) + ((m / 2) / 4)) % 2)) = 8 * (m % 2) + 16 := hsw.2.2
  have hbv_val : (((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ) = 16 * d4 + 2 * b0 := by
    rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hd16, hm16]
    have hA : (((((8 * (m % 2) + b0) * 2 + ((((iter_1 % 2) * 1024 + 1) % 4) * 32)) % 18446744073709551616) % 4294967296)) =
        16 * (m % 2 + 2 * 1) + 2 * b0 := by clear * - hm hb hi1_lo hi1_hi; omega
    have hB : ((((8 * q + m / 2) % 8 * 16) % 18446744073709551616) % 4294967296) = 16 * (m / 2) := by clear * - hq hm; omega
    rw [hA, hB]
    have hAn : (16 * (m % 2 + 2 * 1) + 2 * b0).toNat = 16 * (m.toNat % 2 + 2 * (1 : ℤ).toNat) + 2 * b0.toNat := by clear * - hm hb; omega
    have hBn : (16 * (m / 2)).toNat = 16 * (m.toNat / 2) := by clear * - hm; omega
    have hmod32 : ∀ x : Nat, x < 2 ^ 32 → x % 2 ^ 32 = x := fun x hx => Nat.mod_eq_of_lt hx
    rw [hAn, hBn, hmod32 _ (by clear * - hm hb; omega), hmod32 _ (by clear * - hm; omega)]
    rw [h_6ffe_bv_xor_16 _ _ _ (by clear * - hm; omega) (by clear * - hm; omega) (by clear * - hb; omega)]
    dsimp only [d4]; clear * - hb; omega
  have haddr_val : (((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + (((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) = 16384 * (iter_1 % 2) + 64 * (8 * q + m / 2) + 8 * d4 + b0 := by
    rw [hbv_val, hd16]
    have hd128 : (8 * q + m / 2) % 128 = 8 * q + m / 2 := by clear * - hq hm; omega
    have hp1 : ((iter_1 % 2 * 1024 + 4353) % 18446744073709551616) / 4 % 33554432 =
        iter_1 % 2 * 256 + 1088 := by clear * - hi1_lo hi1_hi; omega
    rw [hd128, hp1]
    clear * - hq hm hb hd4_lo hd4_hi hi1_lo hi1_hi; omega
  have hrow : ((((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + (((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) % 8192) / 64 = 8 * q + m / 2 := by
    rw [haddr_val]; clear * - hq hm hb hd4_lo hd4_hi hi1_lo hi1_hi; omega
  have hs5 : ((((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + (((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) / 8) % 8 = d4 := by
    rw [haddr_val]; clear * - hq hm hb hd4_lo hd4_hi hi1_lo hi1_hi; omega
  have hs6 : ((((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + (((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) / 64) % 8 = m / 2 := by
    rw [haddr_val]; clear * - hq hm hb hd4_lo hd4_hi hi1_lo hi1_hi; omega
  have hm8 : (((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + (((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) % 8 = b0 := by
    rw [haddr_val]; clear * - hq hm hb hd4_lo hd4_hi hi1_lo hi1_hi; omega
  simp only [hs0_mod, hs0_d64, hs0_m64, hrow, hs5, hs6, hm8]
  congr 1; simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩
  · congr 1; congr 1; simp only [List.cons.injEq, and_true]; ring
  · rw [hd16, show cut_107 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) % 32 =
        cut_107 (((ctaidZ * 140737488355328) + ctaidX) + (ctaidY * 2147483648)) (iter_0 * 18446744073709551616) by clear * - hc107_b; omega, hc107_eq]
    ring
  · rw [hd4_swiz, hm16]; ring

theorem milestone_kl_eq_rawS :
    (let _s0 : ℤ := (((iter_1 + (2 : ℤ)) / (4 : ℤ)) - (1 : ℤ));
    let _p1 : Prop := ((0 : ℤ) ≤ _s0);
    let _s2 : ℤ := ((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ));
    let _s3 : ℤ := (cut_107 (_s2) ((iter_0 * (18446744073709551616 : ℤ))));
    let _s4 : ℤ := (mem_32 (((p_0 + ((((cut_112 (_s2) ((iter_0 * (18446744073709551616 : ℤ)))) * (256 : ℤ)) % (4294967296 : ℤ)) * (4 : ℤ))) % (18446744073709551616 : ℤ))));
    let _p5 : Prop := ((toSigned .w32 (_s4)) > (0 : ℤ));
    let _s6 : ℤ := ((((_s3 * (128 : ℤ)) + (((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + (if _p5 then (_s4 * (4096 : ℤ)) else (0 : ℤ))) % (4294967296 : ℤ));
    let _p7 : Prop := ((((_s6) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ));
    let _p8 : Prop := (_s6 < tmapDim_192_1);
    let _p9 : Prop := (_p7 ∧ _p8);
    let _s10 : ℤ := ((toSigned .w32 ((_s3) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ));
    let _s11 : ℤ := ((if _p5 then ((toSigned .w32 _s4) % (18446744073709551616 : ℤ)) else (0 : ℤ)) + ((Int.tdiv ((toSigned .w64 (_s10))) ((32 : ℤ))) % (18446744073709551616 : ℤ)));
    let _s12 : ℤ := (((toSigned .w32 (((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ))) + (((Int.tmod ((toSigned .w64 (_s10))) ((32 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ));
    let _s13 : ℤ := (((iter_1 + (1 : ℤ)) / (4 : ℤ)) - (1 : ℤ));
    let _p14 : Prop := ((0 : ℤ) ≤ _s13);
    let _s15 : ℤ := ((((((iter_1 + (3 : ℤ)) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (368 : ℤ)) % (4294967296 : ℤ));
    let _s16 : ℤ := ((((((iter_1 + (1 : ℤ)) / (4 : ℤ)) * (512 : ℤ)) + ((boxElem) % (16 : ℤ))) - (112 : ℤ)) % (4294967296 : ℤ));
    (if ((((iter_1) % (2 : ℤ)) = (0 : ℤ)) ∧ ((¬ _p1) ∨ (_p1 ∧ (_s0 ≤ ((iter_1 / (4 : ℤ)) - (1 : ℤ)))))) then (if _p9 then (e_input_problem_b [_s11, _s12, ((((toSigned .w32 (((iter_1 / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)) + ((((boxElem) % (16 : ℤ)) + (16 : ℤ)) % (18446744073709551616 : ℤ)))]) else (((0 : ℤ)) : ℝ)) else (if ((((iter_1) % (2 : ℤ)) = (1 : ℤ)) ∧ ((¬ _p14) ∨ (_p14 ∧ (_s13 ≤ (((iter_1 + (3 : ℤ)) / (4 : ℤ)) - (2 : ℤ)))))) then (if (((((((_s15) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s15 < tmapDim_192_0)) ∧ _p7) ∧ _p8) then (e_input_problem_b [_s11, _s12, ((((toSigned .w32 ((((iter_1 + (3 : ℤ)) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)) + (((boxElem) % (16 : ℤ)) - (368 : ℤ)))]) else (((0 : ℤ)) : ℝ)) else (if ((((iter_1) % (2 : ℤ)) = (0 : ℤ)) ∧ _p1) then (if _p9 then (e_input_problem_b [_s11, _s12, ((((toSigned .w32 ((((iter_1 + (2 : ℤ)) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)) + (((boxElem) % (16 : ℤ)) - (240 : ℤ)))]) else (((0 : ℤ)) : ℝ)) else (if (((((((_s16) / (2147483648 : ℤ)) * (2147483648 : ℤ)) = (0 : ℤ)) ∧ (_s16 < tmapDim_192_0)) ∧ _p7) ∧ _p8) then (e_input_problem_b [_s11, _s12, ((((toSigned .w32 ((((iter_1 + (1 : ℤ)) / (4 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (512 : ℤ)) + (((boxElem) % (16 : ℤ)) - (112 : ℤ)))]) else (((0 : ℤ)) : ℝ)))))) =
    (e_input_problem_b [(max ((0 : ℤ)) ((e_input_problem_grouped_layout [(((((ctaidX + (((((iter_1 * (2 : ℤ)) + (iter_0 * (64 : ℤ))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)) + (((ctaidX + (((((iter_1 * (2 : ℤ)) + (iter_0 * (64 : ℤ))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) * (148 : ℤ))) % (256 : ℤ)) % (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (((((iter_1 * (2 : ℤ)) + (iter_0 * (64 : ℤ))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ))))))) * (256 : ℤ))]))), (((((ctaidX + (((((iter_1 * (2 : ℤ)) + (iter_0 * (64 : ℤ))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) * (148 : ℤ))) % (256 : ℤ)) / (min ((8 : ℤ)) ((((e_sz_M + (255 : ℤ)) / (256 : ℤ)) - (((ctaidX + (((((iter_1 * (2 : ℤ)) + (iter_0 * (64 : ℤ))) % (18446744073709551616 : ℤ)) / (64 : ℤ)) * (148 : ℤ))) / (256 : ℤ)) * (8 : ℤ)))))) * (128 : ℤ)) + (((((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) % (8192 : ℤ)) / (64 : ℤ))), ((((((iter_1 * (2 : ℤ)) + (iter_0 * (64 : ℤ))) % (18446744073709551616 : ℤ)) % (64 : ℤ)) * (64 : ℤ)) + (((8 : ℤ) * (((((((((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) + (((((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) / (64 : ℤ)) % (8 : ℤ))) % (2 : ℤ)) + ((2 : ℤ) * ((((((((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) / (2 : ℤ)) + ((((((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) / (64 : ℤ)) % (8 : ℤ)) / (2 : ℤ))) % (2 : ℤ)))) + ((4 : ℤ) * ((((((((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) / (8 : ℤ)) % (8 : ℤ)) / (4 : ℤ)) + ((((((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) / (64 : ℤ)) % (8 : ℤ)) / (4 : ℤ))) % (2 : ℤ))))) + ((((((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (128 : ℤ)) * (128 : ℤ)) + ((((((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (4353 : ℤ)) % (18446744073709551616 : ℤ))) / (4 : ℤ))) % (33554432 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 (((((((boxElem) % (16 : ℤ)) * (2 : ℤ)) + (((((((iter_1) % (2 : ℤ)) * (1024 : ℤ)) + (1 : ℤ))) % (4 : ℤ)) * (32 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((boxElem) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) % (4294967296 : ℤ)) / (2 : ℤ)) - (69632 : ℤ)) % (8 : ℤ))))]) :=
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
  let n6 : SymTerm := SymTerm.const (2)
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n0 n6
  let n8 : SymTerm := SymTerm.const (4)
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n7 n8
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n9 n1
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n5 n10
  let n12 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n11
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n0 n8
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n13 n1
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n10 n14
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n11 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n12 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n4 n17
  let n19 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n20 : SymTerm := SymTerm.const (140737488355328)
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n19 n20
  let n22 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n21 n22
  let n24 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n25 : SymTerm := SymTerm.const (2147483648)
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n24 n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n23 n26
  let n28 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 0)
  let n29 : SymTerm := SymTerm.const (18446744073709551616)
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n28 n29
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 107 (PtxSem.Semantics.Width.w16)) n27 n30
  let n32 : SymTerm := SymTerm.const (128)
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n31 n32
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 112 (PtxSem.Semantics.Width.w32)) n27 n30
  let n35 : SymTerm := SymTerm.const (1024)
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n34 n35
  let n37 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 0 (PtxSem.Semantics.Width.w64))
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) n36 n37
  let n39 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.initCell (PtxSem.Semantics.Width.w32)) n38
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.gt)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n39 n3
  let n41 : SymTerm := SymTerm.const (12)
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n39 n41
  let n43 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n40 n42 n3
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n33 n43
  let n45 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.boxElem)
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n45 n8
  let n47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n44 n46
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n47 n25
  let n49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n48 n3
  let n50 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tmapDim 192 1)
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n47 n50
  let n52 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n49 n51
  let n53 : SymTerm := SymTerm.const (32)
  let n54 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n31 n53
  let n55 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n40 n39 n3
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n54 n55
  let n57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n31 n53
  let n58 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n57 n32
  let n59 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n46 n58
  let n60 : SymTerm := SymTerm.const (15)
  let n61 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n45 n60
  let n62 : SymTerm := SymTerm.const (512)
  let n63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n13 n62
  let n64 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n61 n63
  let n65 : SymTerm := SymTerm.const (16)
  let n66 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n64 n65
  let n67 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n66 n3
  let n68 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n59 n67
  let n69 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n56 n68
  let n70 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.problem.b" (PtxSem.Symbolic.SpecElemTy.real)) n69
  let n71 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n3
  let n72 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n52 n70 n71
  let n73 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n2 n1
  let n74 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n0 n1
  let n75 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n74 n8
  let n76 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n75 n1
  let n77 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n5 n76
  let n78 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) n77
  let n79 : SymTerm := SymTerm.const (3)
  let n80 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n0 n79
  let n81 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n80 n8
  let n82 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n81 n6
  let n83 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.le)) n76 n82
  let n84 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n77 n83
  let n85 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.or)) n78 n84
  let n86 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n73 n85
  let n87 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n81 n62
  let n88 : SymTerm := SymTerm.const (368)
  let n89 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n61 n88
  let n90 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n87 n89
  let n91 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n90 n25
  let n92 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n91 n3
  let n93 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tmapDim 192 0)
  let n94 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n90 n93
  let n95 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n92 n94
  let n96 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n95 n49
  let n97 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n96 n51
  let n98 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n61 n87
  let n99 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n98 n88
  let n100 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n99 n3
  let n101 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n59 n100
  let n102 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n56 n101
  let n103 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.problem.b" (PtxSem.Symbolic.SpecElemTy.real)) n102
  let n104 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n97 n103 n71
  let n105 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n4 n11
  let n106 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n9 n62
  let n107 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n61 n106
  let n108 : SymTerm := SymTerm.const (240)
  let n109 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n107 n108
  let n110 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n109 n3
  let n111 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n59 n110
  let n112 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n56 n111
  let n113 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.problem.b" (PtxSem.Symbolic.SpecElemTy.real)) n112
  let n114 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n52 n113 n71
  let n115 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n75 n62
  let n116 : SymTerm := SymTerm.const (112)
  let n117 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n61 n116
  let n118 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) n115 n117
  let n119 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n118 n25
  let n120 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n119 n3
  let n121 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n118 n93
  let n122 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n120 n121
  let n123 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n122 n49
  let n124 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) n123 n51
  let n125 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n61 n115
  let n126 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) n125 n116
  let n127 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n126 n3
  let n128 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n59 n127
  let n129 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n56 n128
  let n130 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.problem.b" (PtxSem.Symbolic.SpecElemTy.real)) n129
  let n131 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n124 n130 n71
  let n132 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n105 n114 n131
  let n133 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n86 n104 n132
  let n134 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n18 n72 n133
  n134

def termNormSpec : SymTerm :=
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
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n21 n0
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.problem.grouped_layout" (PtxSem.Symbolic.SpecElemTy.int)) n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.max) (PtxSem.Symbolic.ZTy.int)) n0 n23
  let n25 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.boxElem)
  let n26 : SymTerm := SymTerm.const (4)
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n25 n26
  let n28 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n29 : SymTerm := SymTerm.const (140737488355328)
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n28 n29
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n30 n1
  let n32 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n33 : SymTerm := SymTerm.const (2147483648)
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n32 n33
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n31 n34
  let n36 : SymTerm := SymTerm.const (18446744073709551616)
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n36
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 107 (PtxSem.Semantics.Width.w16)) n35 n37
  let n39 : SymTerm := SymTerm.const (32)
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n38 n39
  let n41 : SymTerm := SymTerm.const (128)
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n40 n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n27 n42
  let n44 : SymTerm := SymTerm.const (15)
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n25 n44
  let n46 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 1)
  let n47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n46 n41
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n45 n47
  let n49 : SymTerm := SymTerm.const (16)
  let n50 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n48 n49
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n50 n0
  let n52 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n43 n51
  let n53 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n24 n52
  let n54 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.problem.b" (PtxSem.Symbolic.SpecElemTy.real)) n53
  n54

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end DeepGEMM.sm100_bf16_gemm_impl.sm100_6ffe46a79e.Functional.Buf91_Write1_Site403_E0
