import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated ProofCore replay module for `FA-3/FlashAttnBwdPostprocessConvertdQ/f3c61f769c` `Write17_Site344` (16 certificates). -/

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 17 (site 344): by rewriting, asserted case 0 ((param[96] = 0 ∧ param[104] = 0))` (element 0)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 24, Spec steps: 9, Join steps: 0
- Replay plan: 7 obligations, 7 condRules, 3 kernel stages, 6 spec stages -/

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C0_E0
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidZ ctaidY ctaidX tid p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_input_dQaccum : List ℤ → ℝ)
    (e_input_softmax_scale : ℝ)
    (e_sz_B : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_sz_H : ℤ)
    (e_sz_D : ℤ)
    (e_sz_L : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ) : Prop where
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_L_nonneg : (0 : ℤ) ≤ e_sz_L
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (18446744073709551616 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (18446744073709551616 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (4294967296 : ℤ)
  h_p_52_lo : (0 : ℤ) ≤ p_52
  h_p_52_hi : p_52 < (4294967296 : ℤ)
  h_p_72_lo : (0 : ℤ) ≤ p_72
  h_p_72_hi : p_72 < (18446744073709551616 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_p_60_lo : (0 : ℤ) ≤ p_60
  h_p_60_hi : p_60 < (4294967296 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (4294967296 : ℤ)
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
  h_guard_0 : (¬ (((toSigned .w32 (((ctaidX * (80 : ℤ)) % (4294967296 : ℤ)))) ≥ (toSigned .w32 ((if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else (((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))))) ∧ ((toSigned .w64 (p_96)) ≠ (0 : ℤ))))
  h_guard_1 : (¬ (((toSigned .w32 (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (p_52))) ∨ ((toSigned .w32 ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (((min ((toSigned .w32 ((((ctaidX * (-80 : ℤ)) + (if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else ((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))))) ((80 : ℤ))) % (4294967296 : ℤ)))))))
  h_guard_2 : ((toSigned .w32 (tid)) ≠ (0 : ℤ))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]))
  h_inView_4 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_5 : (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_H)
  h_inView_6 : ((0 : ℤ) ≤ (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_case_0 : ((p_96 = (0 : ℤ)) ∧ (p_104 = (0 : ℤ)))
  h_pre_0 : (((toSigned .w32 ((p_52) % (4294967296 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_1 : ((0 : ℤ) < (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_2 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_3 : (((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_4 : ((0 : ℤ) ≤ (toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))))
  h_pre_5 : ((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) = (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_6 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_7 : ((toSigned .w32 ((p_60) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_8 : ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (((Int.tdiv ((((if (¬ (p_96 = (0 : ℤ))) then ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) + (e_sz_B * (80 : ℤ))) else (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ))) * (80 : ℤ)) * (128 : ℤ)))
  h_pre_9 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))))))))))
  h_pre_11 : ((¬ (p_96 = (0 : ℤ))) → (((p_96 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_96 + ((e_sz_B + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_12 : ((¬ (p_104 = (0 : ℤ))) → (((p_104 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_104 + (e_sz_B * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))))))) ∧ ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))))) else ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))
  h_pre_14 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (if ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then (if ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (if ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))))
  h_pre_15 : (¬ (¬ (p_96 = (0 : ℤ))) → (e_sz_L = (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))
  h_pre_16 : (e_sz_L < (2147483648 : ℤ))
  h_pre_17 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) = (e_sz_seqlen_q [j_0]))) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_q [j_0])))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))))
  h_pre_18 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_19 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_20 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (Int.tdiv (((e_sz_L + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = e_sz_H) else (nctaidZ = e_sz_B))))
  h_pre_21 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_22 : (ntidX = (256 : ℤ))
  h_pre_23 : (ntidY = (1 : ℤ))
  h_pre_24 : (ntidZ = (1 : ℤ))
  h_pre_25 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))
  h_pre_26 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))))
  h_pre_27 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_28 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidZ ctaidY ctaidX tid p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_input_dQaccum : List ℤ → ℝ}
  {e_input_softmax_scale : ℝ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_sz_H : ℤ}
  {e_sz_D : ℤ}
  {e_sz_L : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  (H : CertHyps ctaidZ ctaidY ctaidX tid p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_input_dQaccum e_input_softmax_scale e_sz_B e_sz_seqlen_q e_sz_H e_sz_D e_sz_L mem_32 memReal_32)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_1 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_2 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_4 :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_6 :
    (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidZ) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_7 :
    (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidY) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_8 :
    (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_1 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_2 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_4 :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_7 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_8 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans (stage_k_2 H))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  rfl

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_s_1 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_7 H]

/-- Spec stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_s_2 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 3: `norm.r0.a.rules0` -/
private lemma stage_s_3 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_4 H, rule_step_8 H]

/-- Spec stage 4: `norm.r0.a.normal0` -/
private lemma stage_s_4 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 5: `align` -/
private lemma stage_s_5 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_align [obl_align_6 H, obl_align_7 H, obl_align_8 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans (stage_s_5 H)))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ)) % (18446744073709551616 : ℤ))])) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n14 : SymTerm := SymTerm.const (8)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n14
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n7 n15
  let n17 : SymTerm := SymTerm.const (0)
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n16 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n20
  let n22 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n17
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n22 n23
  n24

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n14 : SymTerm := SymTerm.const (8)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n14
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n7 n15
  let n17 : SymTerm := SymTerm.const (0)
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n16 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n20
  let n22 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n17
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n22 n23
  n24

/-- Exact structural identity on `SymTerm.denote` between normalized kernel and spec. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp) :
    termNormKernel.denote I [] = termNormSpec.denote I [] := rfl

end FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C0_E0

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 17 (site 344): by rewriting, asserted case 0 ((param[96] = 0 ∧ param[104] = 0))` (element 1)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 63, Spec steps: 9, Join steps: 1
- Replay plan: 22 obligations, 23 condRules, 7 kernel stages, 6 spec stages -/

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C0_E1
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_sz_D : ℤ)
    (e_input_dQaccum : List ℤ → ℝ)
    (e_input_softmax_scale : ℝ)
    (e_sz_B : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_sz_H : ℤ)
    (e_sz_L : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (buf_5_16 : ℤ → ℤ)
    (decodeBits : ℤ → ℝ) : Prop where
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_L_nonneg : (0 : ℤ) ≤ e_sz_L
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (18446744073709551616 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (18446744073709551616 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (4294967296 : ℤ)
  h_p_52_lo : (0 : ℤ) ≤ p_52
  h_p_52_hi : p_52 < (4294967296 : ℤ)
  h_p_72_lo : (0 : ℤ) ≤ p_72
  h_p_72_hi : p_72 < (18446744073709551616 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_p_60_lo : (0 : ℤ) ≤ p_60
  h_p_60_hi : p_60 < (4294967296 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (4294967296 : ℤ)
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
  h_guard_0 : (¬ (((toSigned .w32 (((ctaidX * (80 : ℤ)) % (4294967296 : ℤ)))) ≥ (toSigned .w32 ((if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else (((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))))) ∧ ((toSigned .w64 (p_96)) ≠ (0 : ℤ))))
  h_guard_1 : (¬ (((toSigned .w32 (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (p_52))) ∨ ((toSigned .w32 ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (((min ((toSigned .w32 ((((ctaidX * (-80 : ℤ)) + (if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else ((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))))) ((80 : ℤ))) % (4294967296 : ℤ)))))))
  h_guard_2 : ((toSigned .w32 (tid)) ≠ (0 : ℤ))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]))
  h_inView_4 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_5 : (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_H)
  h_inView_6 : ((0 : ℤ) ≤ (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_case_0 : ((p_96 = (0 : ℤ)) ∧ (p_104 = (0 : ℤ)))
  h_pre_0 : (((toSigned .w32 ((p_52) % (4294967296 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_1 : ((0 : ℤ) < (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_2 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_3 : (((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_4 : ((0 : ℤ) ≤ (toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))))
  h_pre_5 : ((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) = (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_6 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_7 : ((toSigned .w32 ((p_60) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_8 : ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (((Int.tdiv ((((if (¬ (p_96 = (0 : ℤ))) then ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) + (e_sz_B * (80 : ℤ))) else (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ))) * (80 : ℤ)) * (128 : ℤ)))
  h_pre_9 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))))))))))
  h_pre_11 : ((¬ (p_96 = (0 : ℤ))) → (((p_96 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_96 + ((e_sz_B + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_12 : ((¬ (p_104 = (0 : ℤ))) → (((p_104 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_104 + (e_sz_B * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))))))) ∧ ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))))) else ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))
  h_pre_14 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (if ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then (if ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (if ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))))
  h_pre_15 : (¬ (¬ (p_96 = (0 : ℤ))) → (e_sz_L = (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))
  h_pre_16 : (e_sz_L < (2147483648 : ℤ))
  h_pre_17 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) = (e_sz_seqlen_q [j_0]))) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_q [j_0])))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))))
  h_pre_18 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_19 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_20 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (Int.tdiv (((e_sz_L + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = e_sz_H) else (nctaidZ = e_sz_B))))
  h_pre_21 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_22 : (ntidX = (256 : ℤ))
  h_pre_23 : (ntidY = (1 : ℤ))
  h_pre_24 : (ntidZ = (1 : ℤ))
  h_pre_25 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))
  h_pre_26 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))))
  h_pre_27 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_28 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_sz_D : ℤ}
  {e_input_dQaccum : List ℤ → ℝ}
  {e_input_softmax_scale : ℝ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_sz_H : ℤ}
  {e_sz_L : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {buf_5_16 : ℤ → ℤ}
  {decodeBits : ℤ → ℝ}
  (H : CertHyps tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_sz_D e_input_dQaccum e_input_softmax_scale e_sz_B e_sz_seqlen_q e_sz_H e_sz_L mem_32 memReal_32 buf_5_16 decodeBits)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_4 :
    ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_5 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_6 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_9 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_10 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_11 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_12 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_16 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_20 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_21 :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_22 :
    (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidZ) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_23 :
    (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidY) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_24 :
    (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_5 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_rule_step [obl_rule_6 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_7 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_6 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_rule_step [obl_rule_8 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_7 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_9 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_8 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_10 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_9 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_11 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))) := by
  recon_rule_step [obl_rule_12 H]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_11 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_13 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_12 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_14 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_15 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))) := by
  recon_rule_step [obl_rule_16 H hg_0]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_16 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_17 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_18 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_19 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_20 H hg_0]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_20 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_21 :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_21 H]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_22 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H, rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H, rule_step_8 H, rule_step_9 H, rule_step_10 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_11 H, rule_step_12 H, rule_step_13 H, rule_step_14 H, rule_step_15 H, rule_step_16 H, rule_step_17 H, rule_step_18 H, rule_step_19 H]

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 5: `decideInCase.normal` -/
private lemma stage_k_5 :
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 6: `norm.r0.init` -/
private lemma stage_k_6 :
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans (stage_k_6 H))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_s_1 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_20 H]

/-- Spec stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_s_2 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 3: `norm.r0.a.rules0` -/
private lemma stage_s_3 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_21 H, rule_step_22 H]

/-- Spec stage 4: `norm.r0.a.normal0` -/
private lemma stage_s_4 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 5: `align` -/
private lemma stage_s_5 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_align [obl_align_22 H, obl_align_23 H, obl_align_24 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans (stage_s_5 H)))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ))))))) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (5)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  let n10 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n11 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n13 : SymTerm := SymTerm.const (80)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n12 n13
  let n15 : SymTerm := SymTerm.const (48)
  let n16 : SymTerm := SymTerm.const (4)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n17 n2
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n15 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n14 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n6 n7
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n20 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n11 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n7
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n25 n26
  let n28 : SymTerm := SymTerm.const (1)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n28
  let n30 : SymTerm := SymTerm.const (7)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n29 n30
  let n32 : SymTerm := SymTerm.const (2560)
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n31 n32
  let n34 : SymTerm := SymTerm.const (32)
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n18 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n33 n35
  let n37 : SymTerm := SymTerm.const (6)
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n38
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n39 n28
  let n41 : SymTerm := SymTerm.const (16)
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n40 n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n36 n42
  let n44 : SymTerm := SymTerm.const (42506)
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n43 n44
  let n46 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.bufferCell 5 (PtxSem.Semantics.Width.w16)) n45
  let n47 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.decodeFloat { ebits := 8, mbits := 7, bias := 127, nonFinite := Spec.Numerics.NonFinite.ieee }) n46
  let n48 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n9 n27 n47
  n48

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.const (5)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n15 : SymTerm := SymTerm.const (8)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n16
  let n18 : SymTerm := SymTerm.const (0)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n17 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n23 n24
  n25

def termNormGuard : SymTerm :=
  let n0 : SymTerm := SymTerm.const (5)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  n9

/-- Guarded `SymTerm.denote` join: when `termNormGuard` evaluates to `1`, `termNormKernel` denotes `termNormSpec`. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp)
    (hguard : termNormGuard.denote I [] = some (.int 1)) :
    termNormKernel.denote I [] = termNormSpec.denote I [] :=
  denote_selp_true I [] hguard

end FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C0_E1

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 17 (site 344): by rewriting, asserted case 0 ((param[96] = 0 ∧ param[104] = 0))` (element 2)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 63, Spec steps: 9, Join steps: 1
- Replay plan: 22 obligations, 23 condRules, 7 kernel stages, 6 spec stages -/

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C0_E2
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_sz_D : ℤ)
    (e_input_dQaccum : List ℤ → ℝ)
    (e_input_softmax_scale : ℝ)
    (e_sz_B : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_sz_H : ℤ)
    (e_sz_L : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (buf_5_16 : ℤ → ℤ)
    (decodeBits : ℤ → ℝ) : Prop where
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_L_nonneg : (0 : ℤ) ≤ e_sz_L
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (18446744073709551616 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (18446744073709551616 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (4294967296 : ℤ)
  h_p_52_lo : (0 : ℤ) ≤ p_52
  h_p_52_hi : p_52 < (4294967296 : ℤ)
  h_p_72_lo : (0 : ℤ) ≤ p_72
  h_p_72_hi : p_72 < (18446744073709551616 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_p_60_lo : (0 : ℤ) ≤ p_60
  h_p_60_hi : p_60 < (4294967296 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (4294967296 : ℤ)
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
  h_guard_0 : (¬ (((toSigned .w32 (((ctaidX * (80 : ℤ)) % (4294967296 : ℤ)))) ≥ (toSigned .w32 ((if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else (((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))))) ∧ ((toSigned .w64 (p_96)) ≠ (0 : ℤ))))
  h_guard_1 : (¬ (((toSigned .w32 (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (p_52))) ∨ ((toSigned .w32 ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (((min ((toSigned .w32 ((((ctaidX * (-80 : ℤ)) + (if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else ((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))))) ((80 : ℤ))) % (4294967296 : ℤ)))))))
  h_guard_2 : ((toSigned .w32 (tid)) ≠ (0 : ℤ))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]))
  h_inView_4 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_5 : (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_H)
  h_inView_6 : ((0 : ℤ) ≤ (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_case_0 : ((p_96 = (0 : ℤ)) ∧ (p_104 = (0 : ℤ)))
  h_pre_0 : (((toSigned .w32 ((p_52) % (4294967296 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_1 : ((0 : ℤ) < (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_2 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_3 : (((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_4 : ((0 : ℤ) ≤ (toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))))
  h_pre_5 : ((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) = (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_6 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_7 : ((toSigned .w32 ((p_60) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_8 : ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (((Int.tdiv ((((if (¬ (p_96 = (0 : ℤ))) then ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) + (e_sz_B * (80 : ℤ))) else (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ))) * (80 : ℤ)) * (128 : ℤ)))
  h_pre_9 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))))))))))
  h_pre_11 : ((¬ (p_96 = (0 : ℤ))) → (((p_96 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_96 + ((e_sz_B + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_12 : ((¬ (p_104 = (0 : ℤ))) → (((p_104 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_104 + (e_sz_B * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))))))) ∧ ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))))) else ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))
  h_pre_14 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (if ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then (if ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (if ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))))
  h_pre_15 : (¬ (¬ (p_96 = (0 : ℤ))) → (e_sz_L = (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))
  h_pre_16 : (e_sz_L < (2147483648 : ℤ))
  h_pre_17 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) = (e_sz_seqlen_q [j_0]))) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_q [j_0])))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))))
  h_pre_18 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_19 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_20 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (Int.tdiv (((e_sz_L + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = e_sz_H) else (nctaidZ = e_sz_B))))
  h_pre_21 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_22 : (ntidX = (256 : ℤ))
  h_pre_23 : (ntidY = (1 : ℤ))
  h_pre_24 : (ntidZ = (1 : ℤ))
  h_pre_25 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))
  h_pre_26 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))))
  h_pre_27 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_28 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_sz_D : ℤ}
  {e_input_dQaccum : List ℤ → ℝ}
  {e_input_softmax_scale : ℝ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_sz_H : ℤ}
  {e_sz_L : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {buf_5_16 : ℤ → ℤ}
  {decodeBits : ℤ → ℝ}
  (H : CertHyps tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_sz_D e_input_dQaccum e_input_softmax_scale e_sz_B e_sz_seqlen_q e_sz_H e_sz_L mem_32 memReal_32 buf_5_16 decodeBits)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_4 :
    ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_5 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_6 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_9 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_10 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_11 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_12 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_16 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_20 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_21 :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_22 :
    (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidZ) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_23 :
    (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidY) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_24 :
    (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_5 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_rule_step [obl_rule_6 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_7 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_6 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_rule_step [obl_rule_8 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_7 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_9 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_8 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_10 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_9 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_11 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))) := by
  recon_rule_step [obl_rule_12 H]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_11 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_13 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_12 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_14 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_15 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))) := by
  recon_rule_step [obl_rule_16 H hg_0]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_16 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_17 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_18 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_19 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_20 H hg_0]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_20 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_21 :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_21 H]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_22 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H, rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H, rule_step_8 H, rule_step_9 H, rule_step_10 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_11 H, rule_step_12 H, rule_step_13 H, rule_step_14 H, rule_step_15 H, rule_step_16 H, rule_step_17 H, rule_step_18 H, rule_step_19 H]

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 5: `decideInCase.normal` -/
private lemma stage_k_5 :
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 6: `norm.r0.init` -/
private lemma stage_k_6 :
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans (stage_k_6 H))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (2 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_s_1 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_20 H]

/-- Spec stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_s_2 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 3: `norm.r0.a.rules0` -/
private lemma stage_s_3 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_21 H, rule_step_22 H]

/-- Spec stage 4: `norm.r0.a.normal0` -/
private lemma stage_s_4 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 5: `align` -/
private lemma stage_s_5 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_align [obl_align_22 H, obl_align_23 H, obl_align_24 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (2 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans (stage_s_5 H)))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ))))))) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (2 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (6)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  let n10 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n11 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n13 : SymTerm := SymTerm.const (80)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n12 n13
  let n15 : SymTerm := SymTerm.const (48)
  let n16 : SymTerm := SymTerm.const (4)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n17 n2
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n15 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n14 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n6 n7
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n20 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n11 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n7
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n25 n26
  let n28 : SymTerm := SymTerm.const (1)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n28
  let n30 : SymTerm := SymTerm.const (7)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n29 n30
  let n32 : SymTerm := SymTerm.const (2560)
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n31 n32
  let n34 : SymTerm := SymTerm.const (32)
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n18 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n33 n35
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n0
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n38 n28
  let n40 : SymTerm := SymTerm.const (16)
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n39 n40
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n36 n41
  let n43 : SymTerm := SymTerm.const (42508)
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n42 n43
  let n45 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.bufferCell 5 (PtxSem.Semantics.Width.w16)) n44
  let n46 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.decodeFloat { ebits := 8, mbits := 7, bias := 127, nonFinite := Spec.Numerics.NonFinite.ieee }) n45
  let n47 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n9 n27 n46
  n47

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.const (6)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n15 : SymTerm := SymTerm.const (8)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n16
  let n18 : SymTerm := SymTerm.const (0)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n17 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n23 n24
  n25

def termNormGuard : SymTerm :=
  let n0 : SymTerm := SymTerm.const (6)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  n9

/-- Guarded `SymTerm.denote` join: when `termNormGuard` evaluates to `1`, `termNormKernel` denotes `termNormSpec`. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp)
    (hguard : termNormGuard.denote I [] = some (.int 1)) :
    termNormKernel.denote I [] = termNormSpec.denote I [] :=
  denote_selp_true I [] hguard

end FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C0_E2

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 17 (site 344): by rewriting, asserted case 0 ((param[96] = 0 ∧ param[104] = 0))` (element 3)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 63, Spec steps: 9, Join steps: 1
- Replay plan: 22 obligations, 23 condRules, 7 kernel stages, 6 spec stages -/

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C0_E3
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_sz_D : ℤ)
    (e_input_dQaccum : List ℤ → ℝ)
    (e_input_softmax_scale : ℝ)
    (e_sz_B : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_sz_H : ℤ)
    (e_sz_L : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (buf_5_16 : ℤ → ℤ)
    (decodeBits : ℤ → ℝ) : Prop where
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_L_nonneg : (0 : ℤ) ≤ e_sz_L
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (18446744073709551616 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (18446744073709551616 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (4294967296 : ℤ)
  h_p_52_lo : (0 : ℤ) ≤ p_52
  h_p_52_hi : p_52 < (4294967296 : ℤ)
  h_p_72_lo : (0 : ℤ) ≤ p_72
  h_p_72_hi : p_72 < (18446744073709551616 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_p_60_lo : (0 : ℤ) ≤ p_60
  h_p_60_hi : p_60 < (4294967296 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (4294967296 : ℤ)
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
  h_guard_0 : (¬ (((toSigned .w32 (((ctaidX * (80 : ℤ)) % (4294967296 : ℤ)))) ≥ (toSigned .w32 ((if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else (((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))))) ∧ ((toSigned .w64 (p_96)) ≠ (0 : ℤ))))
  h_guard_1 : (¬ (((toSigned .w32 (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (p_52))) ∨ ((toSigned .w32 ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (((min ((toSigned .w32 ((((ctaidX * (-80 : ℤ)) + (if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else ((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))))) ((80 : ℤ))) % (4294967296 : ℤ)))))))
  h_guard_2 : ((toSigned .w32 (tid)) ≠ (0 : ℤ))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]))
  h_inView_4 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_5 : (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_H)
  h_inView_6 : ((0 : ℤ) ≤ (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_case_0 : ((p_96 = (0 : ℤ)) ∧ (p_104 = (0 : ℤ)))
  h_pre_0 : (((toSigned .w32 ((p_52) % (4294967296 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_1 : ((0 : ℤ) < (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_2 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_3 : (((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_4 : ((0 : ℤ) ≤ (toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))))
  h_pre_5 : ((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) = (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_6 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_7 : ((toSigned .w32 ((p_60) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_8 : ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (((Int.tdiv ((((if (¬ (p_96 = (0 : ℤ))) then ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) + (e_sz_B * (80 : ℤ))) else (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ))) * (80 : ℤ)) * (128 : ℤ)))
  h_pre_9 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))))))))))
  h_pre_11 : ((¬ (p_96 = (0 : ℤ))) → (((p_96 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_96 + ((e_sz_B + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_12 : ((¬ (p_104 = (0 : ℤ))) → (((p_104 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_104 + (e_sz_B * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))))))) ∧ ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))))) else ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))
  h_pre_14 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (if ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then (if ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (if ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))))
  h_pre_15 : (¬ (¬ (p_96 = (0 : ℤ))) → (e_sz_L = (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))
  h_pre_16 : (e_sz_L < (2147483648 : ℤ))
  h_pre_17 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) = (e_sz_seqlen_q [j_0]))) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_q [j_0])))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))))
  h_pre_18 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_19 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_20 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (Int.tdiv (((e_sz_L + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = e_sz_H) else (nctaidZ = e_sz_B))))
  h_pre_21 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_22 : (ntidX = (256 : ℤ))
  h_pre_23 : (ntidY = (1 : ℤ))
  h_pre_24 : (ntidZ = (1 : ℤ))
  h_pre_25 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))
  h_pre_26 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))))
  h_pre_27 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_28 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_sz_D : ℤ}
  {e_input_dQaccum : List ℤ → ℝ}
  {e_input_softmax_scale : ℝ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_sz_H : ℤ}
  {e_sz_L : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {buf_5_16 : ℤ → ℤ}
  {decodeBits : ℤ → ℝ}
  (H : CertHyps tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_sz_D e_input_dQaccum e_input_softmax_scale e_sz_B e_sz_seqlen_q e_sz_H e_sz_L mem_32 memReal_32 buf_5_16 decodeBits)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_4 :
    ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_5 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_6 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_9 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_10 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_11 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_12 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_16 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_20 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_21 :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_22 :
    (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidZ) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_23 :
    (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidY) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_24 :
    (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_5 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_rule_step [obl_rule_6 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_7 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_6 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_rule_step [obl_rule_8 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_7 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_9 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_8 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_10 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_9 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_11 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))) := by
  recon_rule_step [obl_rule_12 H]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_11 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_13 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_12 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_14 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_15 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))) := by
  recon_rule_step [obl_rule_16 H hg_0]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_16 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_17 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_18 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_19 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_20 H hg_0]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_20 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_21 :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_21 H]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_22 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H, rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H, rule_step_8 H, rule_step_9 H, rule_step_10 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_11 H, rule_step_12 H, rule_step_13 H, rule_step_14 H, rule_step_15 H, rule_step_16 H, rule_step_17 H, rule_step_18 H, rule_step_19 H]

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 5: `decideInCase.normal` -/
private lemma stage_k_5 :
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 6: `norm.r0.init` -/
private lemma stage_k_6 :
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans (stage_k_6 H))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_s_1 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_20 H]

/-- Spec stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_s_2 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 3: `norm.r0.a.rules0` -/
private lemma stage_s_3 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_21 H, rule_step_22 H]

/-- Spec stage 4: `norm.r0.a.normal0` -/
private lemma stage_s_4 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 5: `align` -/
private lemma stage_s_5 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_align [obl_align_22 H, obl_align_23 H, obl_align_24 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans (stage_s_5 H)))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ))))))) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (7)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  let n10 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n11 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n13 : SymTerm := SymTerm.const (80)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n12 n13
  let n15 : SymTerm := SymTerm.const (48)
  let n16 : SymTerm := SymTerm.const (4)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n17 n2
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n15 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n14 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n6 n7
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n20 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n11 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n7
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n25 n26
  let n28 : SymTerm := SymTerm.const (1)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n28
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n29 n0
  let n31 : SymTerm := SymTerm.const (2560)
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n30 n31
  let n33 : SymTerm := SymTerm.const (32)
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n18 n33
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n32 n34
  let n36 : SymTerm := SymTerm.const (6)
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n36
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n38 n28
  let n40 : SymTerm := SymTerm.const (16)
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n39 n40
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n35 n41
  let n43 : SymTerm := SymTerm.const (42510)
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n42 n43
  let n45 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.bufferCell 5 (PtxSem.Semantics.Width.w16)) n44
  let n46 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.decodeFloat { ebits := 8, mbits := 7, bias := 127, nonFinite := Spec.Numerics.NonFinite.ieee }) n45
  let n47 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n9 n27 n46
  n47

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.const (7)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n15 : SymTerm := SymTerm.const (8)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n16
  let n18 : SymTerm := SymTerm.const (0)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n17 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n23 n24
  n25

def termNormGuard : SymTerm :=
  let n0 : SymTerm := SymTerm.const (7)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  n9

/-- Guarded `SymTerm.denote` join: when `termNormGuard` evaluates to `1`, `termNormKernel` denotes `termNormSpec`. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp)
    (hguard : termNormGuard.denote I [] = some (.int 1)) :
    termNormKernel.denote I [] = termNormSpec.denote I [] :=
  denote_selp_true I [] hguard

end FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C0_E3

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 17 (site 344): by rewriting, asserted case 1 ((param[96] = 0 ∧ ¬(param[104] = 0)))` (element 0)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 24, Spec steps: 9, Join steps: 0
- Replay plan: 7 obligations, 7 condRules, 3 kernel stages, 6 spec stages -/

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C1_E0
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidZ ctaidY ctaidX tid p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_input_dQaccum : List ℤ → ℝ)
    (e_input_softmax_scale : ℝ)
    (e_sz_B : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_sz_H : ℤ)
    (e_sz_D : ℤ)
    (e_sz_L : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ) : Prop where
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_L_nonneg : (0 : ℤ) ≤ e_sz_L
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (18446744073709551616 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (18446744073709551616 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (4294967296 : ℤ)
  h_p_52_lo : (0 : ℤ) ≤ p_52
  h_p_52_hi : p_52 < (4294967296 : ℤ)
  h_p_72_lo : (0 : ℤ) ≤ p_72
  h_p_72_hi : p_72 < (18446744073709551616 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_p_60_lo : (0 : ℤ) ≤ p_60
  h_p_60_hi : p_60 < (4294967296 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (4294967296 : ℤ)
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
  h_guard_0 : (¬ (((toSigned .w32 (((ctaidX * (80 : ℤ)) % (4294967296 : ℤ)))) ≥ (toSigned .w32 ((if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else (((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))))) ∧ ((toSigned .w64 (p_96)) ≠ (0 : ℤ))))
  h_guard_1 : (¬ (((toSigned .w32 (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (p_52))) ∨ ((toSigned .w32 ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (((min ((toSigned .w32 ((((ctaidX * (-80 : ℤ)) + (if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else ((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))))) ((80 : ℤ))) % (4294967296 : ℤ)))))))
  h_guard_2 : ((toSigned .w32 (tid)) ≠ (0 : ℤ))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]))
  h_inView_4 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_5 : (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_H)
  h_inView_6 : ((0 : ℤ) ≤ (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_case_0 : ((p_96 = (0 : ℤ)) ∧ (¬ (p_104 = (0 : ℤ))))
  h_pre_0 : (((toSigned .w32 ((p_52) % (4294967296 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_1 : ((0 : ℤ) < (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_2 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_3 : (((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_4 : ((0 : ℤ) ≤ (toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))))
  h_pre_5 : ((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) = (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_6 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_7 : ((toSigned .w32 ((p_60) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_8 : ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (((Int.tdiv ((((if (¬ (p_96 = (0 : ℤ))) then ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) + (e_sz_B * (80 : ℤ))) else (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ))) * (80 : ℤ)) * (128 : ℤ)))
  h_pre_9 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))))))))))
  h_pre_11 : ((¬ (p_96 = (0 : ℤ))) → (((p_96 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_96 + ((e_sz_B + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_12 : ((¬ (p_104 = (0 : ℤ))) → (((p_104 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_104 + (e_sz_B * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))))))) ∧ ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))))) else ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))
  h_pre_14 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (if ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then (if ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (if ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))))
  h_pre_15 : (¬ (¬ (p_96 = (0 : ℤ))) → (e_sz_L = (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))
  h_pre_16 : (e_sz_L < (2147483648 : ℤ))
  h_pre_17 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) = (e_sz_seqlen_q [j_0]))) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_q [j_0])))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))))
  h_pre_18 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_19 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_20 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (Int.tdiv (((e_sz_L + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = e_sz_H) else (nctaidZ = e_sz_B))))
  h_pre_21 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_22 : (ntidX = (256 : ℤ))
  h_pre_23 : (ntidY = (1 : ℤ))
  h_pre_24 : (ntidZ = (1 : ℤ))
  h_pre_25 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))
  h_pre_26 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))))
  h_pre_27 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_28 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidZ ctaidY ctaidX tid p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_input_dQaccum : List ℤ → ℝ}
  {e_input_softmax_scale : ℝ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_sz_H : ℤ}
  {e_sz_D : ℤ}
  {e_sz_L : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  (H : CertHyps ctaidZ ctaidY ctaidX tid p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_input_dQaccum e_input_softmax_scale e_sz_B e_sz_seqlen_q e_sz_H e_sz_D e_sz_L mem_32 memReal_32)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_1 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_2 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_4 :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_6 :
    (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidZ) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_7 :
    (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidY) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_8 :
    (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_1 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_2 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_4 :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_7 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_8 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans (stage_k_2 H))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  rfl

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_s_1 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_7 H]

/-- Spec stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_s_2 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 3: `norm.r0.a.rules0` -/
private lemma stage_s_3 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_4 H, rule_step_8 H]

/-- Spec stage 4: `norm.r0.a.normal0` -/
private lemma stage_s_4 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 5: `align` -/
private lemma stage_s_5 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_align [obl_align_6 H, obl_align_7 H, obl_align_8 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans (stage_s_5 H)))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ)) % (18446744073709551616 : ℤ))])) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n14 : SymTerm := SymTerm.const (8)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n14
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n7 n15
  let n17 : SymTerm := SymTerm.const (0)
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n16 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n20
  let n22 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n17
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n22 n23
  n24

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n14 : SymTerm := SymTerm.const (8)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n14
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n7 n15
  let n17 : SymTerm := SymTerm.const (0)
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n16 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n20
  let n22 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n17
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n22 n23
  n24

/-- Exact structural identity on `SymTerm.denote` between normalized kernel and spec. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp) :
    termNormKernel.denote I [] = termNormSpec.denote I [] := rfl

end FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C1_E0

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 17 (site 344): by rewriting, asserted case 1 ((param[96] = 0 ∧ ¬(param[104] = 0)))` (element 1)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 63, Spec steps: 9, Join steps: 1
- Replay plan: 22 obligations, 23 condRules, 7 kernel stages, 6 spec stages -/

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C1_E1
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_sz_D : ℤ)
    (e_input_dQaccum : List ℤ → ℝ)
    (e_input_softmax_scale : ℝ)
    (e_sz_B : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_sz_H : ℤ)
    (e_sz_L : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (buf_5_16 : ℤ → ℤ)
    (decodeBits : ℤ → ℝ) : Prop where
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_L_nonneg : (0 : ℤ) ≤ e_sz_L
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (18446744073709551616 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (18446744073709551616 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (4294967296 : ℤ)
  h_p_52_lo : (0 : ℤ) ≤ p_52
  h_p_52_hi : p_52 < (4294967296 : ℤ)
  h_p_72_lo : (0 : ℤ) ≤ p_72
  h_p_72_hi : p_72 < (18446744073709551616 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_p_60_lo : (0 : ℤ) ≤ p_60
  h_p_60_hi : p_60 < (4294967296 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (4294967296 : ℤ)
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
  h_guard_0 : (¬ (((toSigned .w32 (((ctaidX * (80 : ℤ)) % (4294967296 : ℤ)))) ≥ (toSigned .w32 ((if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else (((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))))) ∧ ((toSigned .w64 (p_96)) ≠ (0 : ℤ))))
  h_guard_1 : (¬ (((toSigned .w32 (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (p_52))) ∨ ((toSigned .w32 ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (((min ((toSigned .w32 ((((ctaidX * (-80 : ℤ)) + (if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else ((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))))) ((80 : ℤ))) % (4294967296 : ℤ)))))))
  h_guard_2 : ((toSigned .w32 (tid)) ≠ (0 : ℤ))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]))
  h_inView_4 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_5 : (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_H)
  h_inView_6 : ((0 : ℤ) ≤ (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_case_0 : ((p_96 = (0 : ℤ)) ∧ (¬ (p_104 = (0 : ℤ))))
  h_pre_0 : (((toSigned .w32 ((p_52) % (4294967296 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_1 : ((0 : ℤ) < (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_2 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_3 : (((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_4 : ((0 : ℤ) ≤ (toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))))
  h_pre_5 : ((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) = (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_6 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_7 : ((toSigned .w32 ((p_60) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_8 : ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (((Int.tdiv ((((if (¬ (p_96 = (0 : ℤ))) then ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) + (e_sz_B * (80 : ℤ))) else (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ))) * (80 : ℤ)) * (128 : ℤ)))
  h_pre_9 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))))))))))
  h_pre_11 : ((¬ (p_96 = (0 : ℤ))) → (((p_96 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_96 + ((e_sz_B + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_12 : ((¬ (p_104 = (0 : ℤ))) → (((p_104 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_104 + (e_sz_B * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))))))) ∧ ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))))) else ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))
  h_pre_14 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (if ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then (if ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (if ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))))
  h_pre_15 : (¬ (¬ (p_96 = (0 : ℤ))) → (e_sz_L = (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))
  h_pre_16 : (e_sz_L < (2147483648 : ℤ))
  h_pre_17 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) = (e_sz_seqlen_q [j_0]))) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_q [j_0])))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))))
  h_pre_18 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_19 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_20 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (Int.tdiv (((e_sz_L + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = e_sz_H) else (nctaidZ = e_sz_B))))
  h_pre_21 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_22 : (ntidX = (256 : ℤ))
  h_pre_23 : (ntidY = (1 : ℤ))
  h_pre_24 : (ntidZ = (1 : ℤ))
  h_pre_25 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))
  h_pre_26 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))))
  h_pre_27 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_28 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_sz_D : ℤ}
  {e_input_dQaccum : List ℤ → ℝ}
  {e_input_softmax_scale : ℝ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_sz_H : ℤ}
  {e_sz_L : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {buf_5_16 : ℤ → ℤ}
  {decodeBits : ℤ → ℝ}
  (H : CertHyps tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_sz_D e_input_dQaccum e_input_softmax_scale e_sz_B e_sz_seqlen_q e_sz_H e_sz_L mem_32 memReal_32 buf_5_16 decodeBits)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_4 :
    ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_5 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_6 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_9 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_10 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_11 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_12 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_16 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_20 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_21 :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_22 :
    (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidZ) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_23 :
    (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidY) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_24 :
    (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_5 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_rule_step [obl_rule_6 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_7 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_6 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_rule_step [obl_rule_8 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_7 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_9 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_8 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_10 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_9 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_11 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))) := by
  recon_rule_step [obl_rule_12 H]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_11 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_13 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_12 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_14 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_15 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))) := by
  recon_rule_step [obl_rule_16 H hg_0]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_16 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_17 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_18 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_19 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_20 H hg_0]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_20 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_21 :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_21 H]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_22 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H, rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H, rule_step_8 H, rule_step_9 H, rule_step_10 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_11 H, rule_step_12 H, rule_step_13 H, rule_step_14 H, rule_step_15 H, rule_step_16 H, rule_step_17 H, rule_step_18 H, rule_step_19 H]

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 5: `decideInCase.normal` -/
private lemma stage_k_5 :
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 6: `norm.r0.init` -/
private lemma stage_k_6 :
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans (stage_k_6 H))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_s_1 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_20 H]

/-- Spec stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_s_2 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 3: `norm.r0.a.rules0` -/
private lemma stage_s_3 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_21 H, rule_step_22 H]

/-- Spec stage 4: `norm.r0.a.normal0` -/
private lemma stage_s_4 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 5: `align` -/
private lemma stage_s_5 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_align [obl_align_22 H, obl_align_23 H, obl_align_24 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans (stage_s_5 H)))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ))))))) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (5)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  let n10 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n11 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n13 : SymTerm := SymTerm.const (80)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n12 n13
  let n15 : SymTerm := SymTerm.const (48)
  let n16 : SymTerm := SymTerm.const (4)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n17 n2
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n15 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n14 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n6 n7
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n20 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n11 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n7
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n25 n26
  let n28 : SymTerm := SymTerm.const (1)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n28
  let n30 : SymTerm := SymTerm.const (7)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n29 n30
  let n32 : SymTerm := SymTerm.const (2560)
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n31 n32
  let n34 : SymTerm := SymTerm.const (32)
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n18 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n33 n35
  let n37 : SymTerm := SymTerm.const (6)
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n38
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n39 n28
  let n41 : SymTerm := SymTerm.const (16)
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n40 n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n36 n42
  let n44 : SymTerm := SymTerm.const (42506)
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n43 n44
  let n46 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.bufferCell 5 (PtxSem.Semantics.Width.w16)) n45
  let n47 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.decodeFloat { ebits := 8, mbits := 7, bias := 127, nonFinite := Spec.Numerics.NonFinite.ieee }) n46
  let n48 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n9 n27 n47
  n48

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.const (5)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n15 : SymTerm := SymTerm.const (8)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n16
  let n18 : SymTerm := SymTerm.const (0)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n17 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n23 n24
  n25

def termNormGuard : SymTerm :=
  let n0 : SymTerm := SymTerm.const (5)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  n9

/-- Guarded `SymTerm.denote` join: when `termNormGuard` evaluates to `1`, `termNormKernel` denotes `termNormSpec`. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp)
    (hguard : termNormGuard.denote I [] = some (.int 1)) :
    termNormKernel.denote I [] = termNormSpec.denote I [] :=
  denote_selp_true I [] hguard

end FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C1_E1

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 17 (site 344): by rewriting, asserted case 1 ((param[96] = 0 ∧ ¬(param[104] = 0)))` (element 2)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 63, Spec steps: 9, Join steps: 1
- Replay plan: 22 obligations, 23 condRules, 7 kernel stages, 6 spec stages -/

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C1_E2
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_sz_D : ℤ)
    (e_input_dQaccum : List ℤ → ℝ)
    (e_input_softmax_scale : ℝ)
    (e_sz_B : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_sz_H : ℤ)
    (e_sz_L : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (buf_5_16 : ℤ → ℤ)
    (decodeBits : ℤ → ℝ) : Prop where
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_L_nonneg : (0 : ℤ) ≤ e_sz_L
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (18446744073709551616 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (18446744073709551616 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (4294967296 : ℤ)
  h_p_52_lo : (0 : ℤ) ≤ p_52
  h_p_52_hi : p_52 < (4294967296 : ℤ)
  h_p_72_lo : (0 : ℤ) ≤ p_72
  h_p_72_hi : p_72 < (18446744073709551616 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_p_60_lo : (0 : ℤ) ≤ p_60
  h_p_60_hi : p_60 < (4294967296 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (4294967296 : ℤ)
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
  h_guard_0 : (¬ (((toSigned .w32 (((ctaidX * (80 : ℤ)) % (4294967296 : ℤ)))) ≥ (toSigned .w32 ((if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else (((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))))) ∧ ((toSigned .w64 (p_96)) ≠ (0 : ℤ))))
  h_guard_1 : (¬ (((toSigned .w32 (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (p_52))) ∨ ((toSigned .w32 ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (((min ((toSigned .w32 ((((ctaidX * (-80 : ℤ)) + (if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else ((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))))) ((80 : ℤ))) % (4294967296 : ℤ)))))))
  h_guard_2 : ((toSigned .w32 (tid)) ≠ (0 : ℤ))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]))
  h_inView_4 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_5 : (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_H)
  h_inView_6 : ((0 : ℤ) ≤ (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_case_0 : ((p_96 = (0 : ℤ)) ∧ (¬ (p_104 = (0 : ℤ))))
  h_pre_0 : (((toSigned .w32 ((p_52) % (4294967296 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_1 : ((0 : ℤ) < (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_2 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_3 : (((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_4 : ((0 : ℤ) ≤ (toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))))
  h_pre_5 : ((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) = (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_6 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_7 : ((toSigned .w32 ((p_60) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_8 : ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (((Int.tdiv ((((if (¬ (p_96 = (0 : ℤ))) then ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) + (e_sz_B * (80 : ℤ))) else (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ))) * (80 : ℤ)) * (128 : ℤ)))
  h_pre_9 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))))))))))
  h_pre_11 : ((¬ (p_96 = (0 : ℤ))) → (((p_96 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_96 + ((e_sz_B + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_12 : ((¬ (p_104 = (0 : ℤ))) → (((p_104 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_104 + (e_sz_B * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))))))) ∧ ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))))) else ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))
  h_pre_14 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (if ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then (if ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (if ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))))
  h_pre_15 : (¬ (¬ (p_96 = (0 : ℤ))) → (e_sz_L = (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))
  h_pre_16 : (e_sz_L < (2147483648 : ℤ))
  h_pre_17 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) = (e_sz_seqlen_q [j_0]))) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_q [j_0])))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))))
  h_pre_18 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_19 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_20 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (Int.tdiv (((e_sz_L + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = e_sz_H) else (nctaidZ = e_sz_B))))
  h_pre_21 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_22 : (ntidX = (256 : ℤ))
  h_pre_23 : (ntidY = (1 : ℤ))
  h_pre_24 : (ntidZ = (1 : ℤ))
  h_pre_25 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))
  h_pre_26 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))))
  h_pre_27 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_28 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_sz_D : ℤ}
  {e_input_dQaccum : List ℤ → ℝ}
  {e_input_softmax_scale : ℝ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_sz_H : ℤ}
  {e_sz_L : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {buf_5_16 : ℤ → ℤ}
  {decodeBits : ℤ → ℝ}
  (H : CertHyps tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_sz_D e_input_dQaccum e_input_softmax_scale e_sz_B e_sz_seqlen_q e_sz_H e_sz_L mem_32 memReal_32 buf_5_16 decodeBits)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_4 :
    ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_5 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_6 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_9 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_10 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_11 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_12 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_16 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_20 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_21 :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_22 :
    (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidZ) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_23 :
    (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidY) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_24 :
    (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_5 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_rule_step [obl_rule_6 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_7 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_6 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_rule_step [obl_rule_8 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_7 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_9 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_8 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_10 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_9 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_11 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))) := by
  recon_rule_step [obl_rule_12 H]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_11 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_13 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_12 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_14 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_15 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))) := by
  recon_rule_step [obl_rule_16 H hg_0]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_16 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_17 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_18 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_19 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_20 H hg_0]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_20 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_21 :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_21 H]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_22 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H, rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H, rule_step_8 H, rule_step_9 H, rule_step_10 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_11 H, rule_step_12 H, rule_step_13 H, rule_step_14 H, rule_step_15 H, rule_step_16 H, rule_step_17 H, rule_step_18 H, rule_step_19 H]

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 5: `decideInCase.normal` -/
private lemma stage_k_5 :
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 6: `norm.r0.init` -/
private lemma stage_k_6 :
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans (stage_k_6 H))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (2 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_s_1 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_20 H]

/-- Spec stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_s_2 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 3: `norm.r0.a.rules0` -/
private lemma stage_s_3 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_21 H, rule_step_22 H]

/-- Spec stage 4: `norm.r0.a.normal0` -/
private lemma stage_s_4 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 5: `align` -/
private lemma stage_s_5 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_align [obl_align_22 H, obl_align_23 H, obl_align_24 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (2 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans (stage_s_5 H)))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ))))))) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (2 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (6)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  let n10 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n11 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n13 : SymTerm := SymTerm.const (80)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n12 n13
  let n15 : SymTerm := SymTerm.const (48)
  let n16 : SymTerm := SymTerm.const (4)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n17 n2
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n15 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n14 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n6 n7
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n20 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n11 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n7
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n25 n26
  let n28 : SymTerm := SymTerm.const (1)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n28
  let n30 : SymTerm := SymTerm.const (7)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n29 n30
  let n32 : SymTerm := SymTerm.const (2560)
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n31 n32
  let n34 : SymTerm := SymTerm.const (32)
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n18 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n33 n35
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n0
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n38 n28
  let n40 : SymTerm := SymTerm.const (16)
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n39 n40
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n36 n41
  let n43 : SymTerm := SymTerm.const (42508)
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n42 n43
  let n45 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.bufferCell 5 (PtxSem.Semantics.Width.w16)) n44
  let n46 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.decodeFloat { ebits := 8, mbits := 7, bias := 127, nonFinite := Spec.Numerics.NonFinite.ieee }) n45
  let n47 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n9 n27 n46
  n47

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.const (6)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n15 : SymTerm := SymTerm.const (8)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n16
  let n18 : SymTerm := SymTerm.const (0)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n17 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n23 n24
  n25

def termNormGuard : SymTerm :=
  let n0 : SymTerm := SymTerm.const (6)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  n9

/-- Guarded `SymTerm.denote` join: when `termNormGuard` evaluates to `1`, `termNormKernel` denotes `termNormSpec`. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp)
    (hguard : termNormGuard.denote I [] = some (.int 1)) :
    termNormKernel.denote I [] = termNormSpec.denote I [] :=
  denote_selp_true I [] hguard

end FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C1_E2

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 17 (site 344): by rewriting, asserted case 1 ((param[96] = 0 ∧ ¬(param[104] = 0)))` (element 3)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 63, Spec steps: 9, Join steps: 1
- Replay plan: 22 obligations, 23 condRules, 7 kernel stages, 6 spec stages -/

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C1_E3
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_sz_D : ℤ)
    (e_input_dQaccum : List ℤ → ℝ)
    (e_input_softmax_scale : ℝ)
    (e_sz_B : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_sz_H : ℤ)
    (e_sz_L : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (buf_5_16 : ℤ → ℤ)
    (decodeBits : ℤ → ℝ) : Prop where
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_L_nonneg : (0 : ℤ) ≤ e_sz_L
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (18446744073709551616 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (18446744073709551616 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (4294967296 : ℤ)
  h_p_52_lo : (0 : ℤ) ≤ p_52
  h_p_52_hi : p_52 < (4294967296 : ℤ)
  h_p_72_lo : (0 : ℤ) ≤ p_72
  h_p_72_hi : p_72 < (18446744073709551616 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_p_60_lo : (0 : ℤ) ≤ p_60
  h_p_60_hi : p_60 < (4294967296 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (4294967296 : ℤ)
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
  h_guard_0 : (¬ (((toSigned .w32 (((ctaidX * (80 : ℤ)) % (4294967296 : ℤ)))) ≥ (toSigned .w32 ((if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else (((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))))) ∧ ((toSigned .w64 (p_96)) ≠ (0 : ℤ))))
  h_guard_1 : (¬ (((toSigned .w32 (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (p_52))) ∨ ((toSigned .w32 ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (((min ((toSigned .w32 ((((ctaidX * (-80 : ℤ)) + (if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else ((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))))) ((80 : ℤ))) % (4294967296 : ℤ)))))))
  h_guard_2 : ((toSigned .w32 (tid)) ≠ (0 : ℤ))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]))
  h_inView_4 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_5 : (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_H)
  h_inView_6 : ((0 : ℤ) ≤ (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_case_0 : ((p_96 = (0 : ℤ)) ∧ (¬ (p_104 = (0 : ℤ))))
  h_pre_0 : (((toSigned .w32 ((p_52) % (4294967296 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_1 : ((0 : ℤ) < (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_2 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_3 : (((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_4 : ((0 : ℤ) ≤ (toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))))
  h_pre_5 : ((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) = (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_6 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_7 : ((toSigned .w32 ((p_60) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_8 : ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (((Int.tdiv ((((if (¬ (p_96 = (0 : ℤ))) then ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) + (e_sz_B * (80 : ℤ))) else (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ))) * (80 : ℤ)) * (128 : ℤ)))
  h_pre_9 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))))))))))
  h_pre_11 : ((¬ (p_96 = (0 : ℤ))) → (((p_96 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_96 + ((e_sz_B + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_12 : ((¬ (p_104 = (0 : ℤ))) → (((p_104 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_104 + (e_sz_B * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))))))) ∧ ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))))) else ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))
  h_pre_14 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (if ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then (if ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (if ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))))
  h_pre_15 : (¬ (¬ (p_96 = (0 : ℤ))) → (e_sz_L = (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))
  h_pre_16 : (e_sz_L < (2147483648 : ℤ))
  h_pre_17 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) = (e_sz_seqlen_q [j_0]))) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_q [j_0])))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))))
  h_pre_18 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_19 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_20 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (Int.tdiv (((e_sz_L + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = e_sz_H) else (nctaidZ = e_sz_B))))
  h_pre_21 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_22 : (ntidX = (256 : ℤ))
  h_pre_23 : (ntidY = (1 : ℤ))
  h_pre_24 : (ntidZ = (1 : ℤ))
  h_pre_25 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))
  h_pre_26 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))))
  h_pre_27 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_28 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_sz_D : ℤ}
  {e_input_dQaccum : List ℤ → ℝ}
  {e_input_softmax_scale : ℝ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_sz_H : ℤ}
  {e_sz_L : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {buf_5_16 : ℤ → ℤ}
  {decodeBits : ℤ → ℝ}
  (H : CertHyps tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_sz_D e_input_dQaccum e_input_softmax_scale e_sz_B e_sz_seqlen_q e_sz_H e_sz_L mem_32 memReal_32 buf_5_16 decodeBits)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_4 :
    ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_5 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_6 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_9 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_10 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_11 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_12 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_16 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_20 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_21 :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_22 :
    (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidZ) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_23 :
    (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidY) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_24 :
    (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_5 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_rule_step [obl_rule_6 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_7 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_6 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_rule_step [obl_rule_8 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_7 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_9 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_8 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_10 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_9 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_11 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))) := by
  recon_rule_step [obl_rule_12 H]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_11 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_13 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_12 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_14 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_15 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))) := by
  recon_rule_step [obl_rule_16 H hg_0]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_16 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_17 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_18 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_19 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_20 H hg_0]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_20 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_21 :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_21 H]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_22 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H, rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H, rule_step_8 H, rule_step_9 H, rule_step_10 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_11 H, rule_step_12 H, rule_step_13 H, rule_step_14 H, rule_step_15 H, rule_step_16 H, rule_step_17 H, rule_step_18 H, rule_step_19 H]

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 5: `decideInCase.normal` -/
private lemma stage_k_5 :
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 6: `norm.r0.init` -/
private lemma stage_k_6 :
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans (stage_k_6 H))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_s_1 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_20 H]

/-- Spec stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_s_2 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 3: `norm.r0.a.rules0` -/
private lemma stage_s_3 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_21 H, rule_step_22 H]

/-- Spec stage 4: `norm.r0.a.normal0` -/
private lemma stage_s_4 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 5: `align` -/
private lemma stage_s_5 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_align [obl_align_22 H, obl_align_23 H, obl_align_24 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans (stage_s_5 H)))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ))))))) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (7)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  let n10 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n11 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n13 : SymTerm := SymTerm.const (80)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n12 n13
  let n15 : SymTerm := SymTerm.const (48)
  let n16 : SymTerm := SymTerm.const (4)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n17 n2
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n15 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n14 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n6 n7
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n20 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n11 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n7
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n25 n26
  let n28 : SymTerm := SymTerm.const (1)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n28
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n29 n0
  let n31 : SymTerm := SymTerm.const (2560)
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n30 n31
  let n33 : SymTerm := SymTerm.const (32)
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n18 n33
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n32 n34
  let n36 : SymTerm := SymTerm.const (6)
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n36
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n38 n28
  let n40 : SymTerm := SymTerm.const (16)
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n39 n40
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n35 n41
  let n43 : SymTerm := SymTerm.const (42510)
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n42 n43
  let n45 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.bufferCell 5 (PtxSem.Semantics.Width.w16)) n44
  let n46 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.decodeFloat { ebits := 8, mbits := 7, bias := 127, nonFinite := Spec.Numerics.NonFinite.ieee }) n45
  let n47 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n9 n27 n46
  n47

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.const (7)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n15 : SymTerm := SymTerm.const (8)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n16
  let n18 : SymTerm := SymTerm.const (0)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n17 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n23 n24
  n25

def termNormGuard : SymTerm :=
  let n0 : SymTerm := SymTerm.const (7)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  n9

/-- Guarded `SymTerm.denote` join: when `termNormGuard` evaluates to `1`, `termNormKernel` denotes `termNormSpec`. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp)
    (hguard : termNormGuard.denote I [] = some (.int 1)) :
    termNormKernel.denote I [] = termNormSpec.denote I [] :=
  denote_selp_true I [] hguard

end FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C1_E3

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 17 (site 344): by rewriting, asserted case 2 ((¬(param[96] = 0) ∧ param[104] = 0))` (element 0)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 24, Spec steps: 9, Join steps: 0
- Replay plan: 7 obligations, 7 condRules, 3 kernel stages, 6 spec stages -/

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C2_E0
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidZ ctaidY ctaidX tid p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_input_dQaccum : List ℤ → ℝ)
    (e_input_softmax_scale : ℝ)
    (e_sz_B : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_sz_H : ℤ)
    (e_sz_D : ℤ)
    (e_sz_L : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ) : Prop where
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_L_nonneg : (0 : ℤ) ≤ e_sz_L
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (18446744073709551616 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (18446744073709551616 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (4294967296 : ℤ)
  h_p_52_lo : (0 : ℤ) ≤ p_52
  h_p_52_hi : p_52 < (4294967296 : ℤ)
  h_p_72_lo : (0 : ℤ) ≤ p_72
  h_p_72_hi : p_72 < (18446744073709551616 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_p_60_lo : (0 : ℤ) ≤ p_60
  h_p_60_hi : p_60 < (4294967296 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (4294967296 : ℤ)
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
  h_guard_0 : (¬ (((toSigned .w32 (((ctaidX * (80 : ℤ)) % (4294967296 : ℤ)))) ≥ (toSigned .w32 ((if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else (((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))))) ∧ ((toSigned .w64 (p_96)) ≠ (0 : ℤ))))
  h_guard_1 : (¬ (((toSigned .w32 (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (p_52))) ∨ ((toSigned .w32 ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (((min ((toSigned .w32 ((((ctaidX * (-80 : ℤ)) + (if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else ((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))))) ((80 : ℤ))) % (4294967296 : ℤ)))))))
  h_guard_2 : ((toSigned .w32 (tid)) ≠ (0 : ℤ))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]))
  h_inView_4 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_5 : (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_H)
  h_inView_6 : ((0 : ℤ) ≤ (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_case_0 : ((¬ (p_96 = (0 : ℤ))) ∧ (p_104 = (0 : ℤ)))
  h_pre_0 : (((toSigned .w32 ((p_52) % (4294967296 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_1 : ((0 : ℤ) < (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_2 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_3 : (((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_4 : ((0 : ℤ) ≤ (toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))))
  h_pre_5 : ((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) = (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_6 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_7 : ((toSigned .w32 ((p_60) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_8 : ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (((Int.tdiv ((((if (¬ (p_96 = (0 : ℤ))) then ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) + (e_sz_B * (80 : ℤ))) else (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ))) * (80 : ℤ)) * (128 : ℤ)))
  h_pre_9 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))))))))))
  h_pre_11 : ((¬ (p_96 = (0 : ℤ))) → (((p_96 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_96 + ((e_sz_B + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_12 : ((¬ (p_104 = (0 : ℤ))) → (((p_104 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_104 + (e_sz_B * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))))))) ∧ ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))))) else ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))
  h_pre_14 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (if ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then (if ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (if ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))))
  h_pre_15 : (¬ (¬ (p_96 = (0 : ℤ))) → (e_sz_L = (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))
  h_pre_16 : (e_sz_L < (2147483648 : ℤ))
  h_pre_17 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) = (e_sz_seqlen_q [j_0]))) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_q [j_0])))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))))
  h_pre_18 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_19 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_20 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (Int.tdiv (((e_sz_L + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = e_sz_H) else (nctaidZ = e_sz_B))))
  h_pre_21 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_22 : (ntidX = (256 : ℤ))
  h_pre_23 : (ntidY = (1 : ℤ))
  h_pre_24 : (ntidZ = (1 : ℤ))
  h_pre_25 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))
  h_pre_26 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))))
  h_pre_27 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_28 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidZ ctaidY ctaidX tid p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_input_dQaccum : List ℤ → ℝ}
  {e_input_softmax_scale : ℝ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_sz_H : ℤ}
  {e_sz_D : ℤ}
  {e_sz_L : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  (H : CertHyps ctaidZ ctaidY ctaidX tid p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_input_dQaccum e_input_softmax_scale e_sz_B e_sz_seqlen_q e_sz_H e_sz_D e_sz_L mem_32 memReal_32)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_1 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_2 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_4 :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_6 :
    (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidZ) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_7 :
    (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidY) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_8 :
    (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_1 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_2 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_4 :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_7 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_8 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans (stage_k_2 H))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  rfl

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_s_1 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_7 H]

/-- Spec stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_s_2 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 3: `norm.r0.a.rules0` -/
private lemma stage_s_3 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_4 H, rule_step_8 H]

/-- Spec stage 4: `norm.r0.a.normal0` -/
private lemma stage_s_4 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 5: `align` -/
private lemma stage_s_5 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_align [obl_align_6 H, obl_align_7 H, obl_align_8 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans (stage_s_5 H)))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ)) % (18446744073709551616 : ℤ))])) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n14 : SymTerm := SymTerm.const (8)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n14
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n7 n15
  let n17 : SymTerm := SymTerm.const (0)
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n16 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n20
  let n22 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n17
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n22 n23
  n24

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n14 : SymTerm := SymTerm.const (8)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n14
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n7 n15
  let n17 : SymTerm := SymTerm.const (0)
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n16 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n20
  let n22 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n17
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n22 n23
  n24

/-- Exact structural identity on `SymTerm.denote` between normalized kernel and spec. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp) :
    termNormKernel.denote I [] = termNormSpec.denote I [] := rfl

end FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C2_E0

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 17 (site 344): by rewriting, asserted case 2 ((¬(param[96] = 0) ∧ param[104] = 0))` (element 1)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 63, Spec steps: 9, Join steps: 1
- Replay plan: 22 obligations, 23 condRules, 7 kernel stages, 6 spec stages -/

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C2_E1
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_sz_D : ℤ)
    (e_input_dQaccum : List ℤ → ℝ)
    (e_input_softmax_scale : ℝ)
    (e_sz_B : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_sz_H : ℤ)
    (e_sz_L : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (buf_5_16 : ℤ → ℤ)
    (decodeBits : ℤ → ℝ) : Prop where
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_L_nonneg : (0 : ℤ) ≤ e_sz_L
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (18446744073709551616 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (18446744073709551616 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (4294967296 : ℤ)
  h_p_52_lo : (0 : ℤ) ≤ p_52
  h_p_52_hi : p_52 < (4294967296 : ℤ)
  h_p_72_lo : (0 : ℤ) ≤ p_72
  h_p_72_hi : p_72 < (18446744073709551616 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_p_60_lo : (0 : ℤ) ≤ p_60
  h_p_60_hi : p_60 < (4294967296 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (4294967296 : ℤ)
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
  h_guard_0 : (¬ (((toSigned .w32 (((ctaidX * (80 : ℤ)) % (4294967296 : ℤ)))) ≥ (toSigned .w32 ((if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else (((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))))) ∧ ((toSigned .w64 (p_96)) ≠ (0 : ℤ))))
  h_guard_1 : (¬ (((toSigned .w32 (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (p_52))) ∨ ((toSigned .w32 ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (((min ((toSigned .w32 ((((ctaidX * (-80 : ℤ)) + (if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else ((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))))) ((80 : ℤ))) % (4294967296 : ℤ)))))))
  h_guard_2 : ((toSigned .w32 (tid)) ≠ (0 : ℤ))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]))
  h_inView_4 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_5 : (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_H)
  h_inView_6 : ((0 : ℤ) ≤ (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_case_0 : ((¬ (p_96 = (0 : ℤ))) ∧ (p_104 = (0 : ℤ)))
  h_pre_0 : (((toSigned .w32 ((p_52) % (4294967296 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_1 : ((0 : ℤ) < (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_2 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_3 : (((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_4 : ((0 : ℤ) ≤ (toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))))
  h_pre_5 : ((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) = (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_6 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_7 : ((toSigned .w32 ((p_60) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_8 : ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (((Int.tdiv ((((if (¬ (p_96 = (0 : ℤ))) then ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) + (e_sz_B * (80 : ℤ))) else (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ))) * (80 : ℤ)) * (128 : ℤ)))
  h_pre_9 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))))))))))
  h_pre_11 : ((¬ (p_96 = (0 : ℤ))) → (((p_96 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_96 + ((e_sz_B + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_12 : ((¬ (p_104 = (0 : ℤ))) → (((p_104 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_104 + (e_sz_B * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))))))) ∧ ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))))) else ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))
  h_pre_14 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (if ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then (if ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (if ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))))
  h_pre_15 : (¬ (¬ (p_96 = (0 : ℤ))) → (e_sz_L = (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))
  h_pre_16 : (e_sz_L < (2147483648 : ℤ))
  h_pre_17 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) = (e_sz_seqlen_q [j_0]))) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_q [j_0])))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))))
  h_pre_18 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_19 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_20 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (Int.tdiv (((e_sz_L + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = e_sz_H) else (nctaidZ = e_sz_B))))
  h_pre_21 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_22 : (ntidX = (256 : ℤ))
  h_pre_23 : (ntidY = (1 : ℤ))
  h_pre_24 : (ntidZ = (1 : ℤ))
  h_pre_25 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))
  h_pre_26 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))))
  h_pre_27 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_28 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_sz_D : ℤ}
  {e_input_dQaccum : List ℤ → ℝ}
  {e_input_softmax_scale : ℝ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_sz_H : ℤ}
  {e_sz_L : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {buf_5_16 : ℤ → ℤ}
  {decodeBits : ℤ → ℝ}
  (H : CertHyps tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_sz_D e_input_dQaccum e_input_softmax_scale e_sz_B e_sz_seqlen_q e_sz_H e_sz_L mem_32 memReal_32 buf_5_16 decodeBits)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_4 :
    ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_5 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_6 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_9 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_10 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_11 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_12 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_16 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_20 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_21 :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_22 :
    (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidZ) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_23 :
    (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidY) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_24 :
    (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_5 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_rule_step [obl_rule_6 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_7 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_6 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_rule_step [obl_rule_8 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_7 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_9 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_8 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_10 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_9 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_11 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))) := by
  recon_rule_step [obl_rule_12 H]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_11 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_13 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_12 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_14 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_15 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))) := by
  recon_rule_step [obl_rule_16 H hg_0]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_16 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_17 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_18 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_19 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_20 H hg_0]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_20 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_21 :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_21 H]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_22 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H, rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H, rule_step_8 H, rule_step_9 H, rule_step_10 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_11 H, rule_step_12 H, rule_step_13 H, rule_step_14 H, rule_step_15 H, rule_step_16 H, rule_step_17 H, rule_step_18 H, rule_step_19 H]

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 5: `decideInCase.normal` -/
private lemma stage_k_5 :
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 6: `norm.r0.init` -/
private lemma stage_k_6 :
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans (stage_k_6 H))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_s_1 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_20 H]

/-- Spec stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_s_2 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 3: `norm.r0.a.rules0` -/
private lemma stage_s_3 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_21 H, rule_step_22 H]

/-- Spec stage 4: `norm.r0.a.normal0` -/
private lemma stage_s_4 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 5: `align` -/
private lemma stage_s_5 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_align [obl_align_22 H, obl_align_23 H, obl_align_24 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans (stage_s_5 H)))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ))))))) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (5)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  let n10 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n11 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n13 : SymTerm := SymTerm.const (80)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n12 n13
  let n15 : SymTerm := SymTerm.const (48)
  let n16 : SymTerm := SymTerm.const (4)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n17 n2
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n15 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n14 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n6 n7
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n20 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n11 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n7
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n25 n26
  let n28 : SymTerm := SymTerm.const (1)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n28
  let n30 : SymTerm := SymTerm.const (7)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n29 n30
  let n32 : SymTerm := SymTerm.const (2560)
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n31 n32
  let n34 : SymTerm := SymTerm.const (32)
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n18 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n33 n35
  let n37 : SymTerm := SymTerm.const (6)
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n38
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n39 n28
  let n41 : SymTerm := SymTerm.const (16)
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n40 n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n36 n42
  let n44 : SymTerm := SymTerm.const (42506)
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n43 n44
  let n46 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.bufferCell 5 (PtxSem.Semantics.Width.w16)) n45
  let n47 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.decodeFloat { ebits := 8, mbits := 7, bias := 127, nonFinite := Spec.Numerics.NonFinite.ieee }) n46
  let n48 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n9 n27 n47
  n48

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.const (5)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n15 : SymTerm := SymTerm.const (8)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n16
  let n18 : SymTerm := SymTerm.const (0)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n17 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n23 n24
  n25

def termNormGuard : SymTerm :=
  let n0 : SymTerm := SymTerm.const (5)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  n9

/-- Guarded `SymTerm.denote` join: when `termNormGuard` evaluates to `1`, `termNormKernel` denotes `termNormSpec`. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp)
    (hguard : termNormGuard.denote I [] = some (.int 1)) :
    termNormKernel.denote I [] = termNormSpec.denote I [] :=
  denote_selp_true I [] hguard

end FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C2_E1

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 17 (site 344): by rewriting, asserted case 2 ((¬(param[96] = 0) ∧ param[104] = 0))` (element 2)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 63, Spec steps: 9, Join steps: 1
- Replay plan: 22 obligations, 23 condRules, 7 kernel stages, 6 spec stages -/

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C2_E2
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_sz_D : ℤ)
    (e_input_dQaccum : List ℤ → ℝ)
    (e_input_softmax_scale : ℝ)
    (e_sz_B : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_sz_H : ℤ)
    (e_sz_L : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (buf_5_16 : ℤ → ℤ)
    (decodeBits : ℤ → ℝ) : Prop where
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_L_nonneg : (0 : ℤ) ≤ e_sz_L
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (18446744073709551616 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (18446744073709551616 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (4294967296 : ℤ)
  h_p_52_lo : (0 : ℤ) ≤ p_52
  h_p_52_hi : p_52 < (4294967296 : ℤ)
  h_p_72_lo : (0 : ℤ) ≤ p_72
  h_p_72_hi : p_72 < (18446744073709551616 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_p_60_lo : (0 : ℤ) ≤ p_60
  h_p_60_hi : p_60 < (4294967296 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (4294967296 : ℤ)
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
  h_guard_0 : (¬ (((toSigned .w32 (((ctaidX * (80 : ℤ)) % (4294967296 : ℤ)))) ≥ (toSigned .w32 ((if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else (((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))))) ∧ ((toSigned .w64 (p_96)) ≠ (0 : ℤ))))
  h_guard_1 : (¬ (((toSigned .w32 (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (p_52))) ∨ ((toSigned .w32 ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (((min ((toSigned .w32 ((((ctaidX * (-80 : ℤ)) + (if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else ((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))))) ((80 : ℤ))) % (4294967296 : ℤ)))))))
  h_guard_2 : ((toSigned .w32 (tid)) ≠ (0 : ℤ))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]))
  h_inView_4 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_5 : (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_H)
  h_inView_6 : ((0 : ℤ) ≤ (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_case_0 : ((¬ (p_96 = (0 : ℤ))) ∧ (p_104 = (0 : ℤ)))
  h_pre_0 : (((toSigned .w32 ((p_52) % (4294967296 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_1 : ((0 : ℤ) < (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_2 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_3 : (((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_4 : ((0 : ℤ) ≤ (toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))))
  h_pre_5 : ((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) = (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_6 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_7 : ((toSigned .w32 ((p_60) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_8 : ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (((Int.tdiv ((((if (¬ (p_96 = (0 : ℤ))) then ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) + (e_sz_B * (80 : ℤ))) else (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ))) * (80 : ℤ)) * (128 : ℤ)))
  h_pre_9 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))))))))))
  h_pre_11 : ((¬ (p_96 = (0 : ℤ))) → (((p_96 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_96 + ((e_sz_B + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_12 : ((¬ (p_104 = (0 : ℤ))) → (((p_104 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_104 + (e_sz_B * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))))))) ∧ ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))))) else ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))
  h_pre_14 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (if ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then (if ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (if ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))))
  h_pre_15 : (¬ (¬ (p_96 = (0 : ℤ))) → (e_sz_L = (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))
  h_pre_16 : (e_sz_L < (2147483648 : ℤ))
  h_pre_17 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) = (e_sz_seqlen_q [j_0]))) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_q [j_0])))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))))
  h_pre_18 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_19 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_20 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (Int.tdiv (((e_sz_L + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = e_sz_H) else (nctaidZ = e_sz_B))))
  h_pre_21 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_22 : (ntidX = (256 : ℤ))
  h_pre_23 : (ntidY = (1 : ℤ))
  h_pre_24 : (ntidZ = (1 : ℤ))
  h_pre_25 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))
  h_pre_26 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))))
  h_pre_27 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_28 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_sz_D : ℤ}
  {e_input_dQaccum : List ℤ → ℝ}
  {e_input_softmax_scale : ℝ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_sz_H : ℤ}
  {e_sz_L : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {buf_5_16 : ℤ → ℤ}
  {decodeBits : ℤ → ℝ}
  (H : CertHyps tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_sz_D e_input_dQaccum e_input_softmax_scale e_sz_B e_sz_seqlen_q e_sz_H e_sz_L mem_32 memReal_32 buf_5_16 decodeBits)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_4 :
    ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_5 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_6 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_9 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_10 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_11 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_12 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_16 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_20 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_21 :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_22 :
    (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidZ) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_23 :
    (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidY) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_24 :
    (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_5 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_rule_step [obl_rule_6 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_7 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_6 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_rule_step [obl_rule_8 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_7 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_9 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_8 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_10 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_9 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_11 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))) := by
  recon_rule_step [obl_rule_12 H]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_11 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_13 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_12 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_14 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_15 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))) := by
  recon_rule_step [obl_rule_16 H hg_0]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_16 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_17 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_18 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_19 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_20 H hg_0]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_20 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_21 :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_21 H]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_22 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H, rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H, rule_step_8 H, rule_step_9 H, rule_step_10 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_11 H, rule_step_12 H, rule_step_13 H, rule_step_14 H, rule_step_15 H, rule_step_16 H, rule_step_17 H, rule_step_18 H, rule_step_19 H]

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 5: `decideInCase.normal` -/
private lemma stage_k_5 :
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 6: `norm.r0.init` -/
private lemma stage_k_6 :
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans (stage_k_6 H))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (2 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_s_1 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_20 H]

/-- Spec stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_s_2 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 3: `norm.r0.a.rules0` -/
private lemma stage_s_3 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_21 H, rule_step_22 H]

/-- Spec stage 4: `norm.r0.a.normal0` -/
private lemma stage_s_4 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 5: `align` -/
private lemma stage_s_5 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_align [obl_align_22 H, obl_align_23 H, obl_align_24 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (2 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans (stage_s_5 H)))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ))))))) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (2 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (6)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  let n10 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n11 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n13 : SymTerm := SymTerm.const (80)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n12 n13
  let n15 : SymTerm := SymTerm.const (48)
  let n16 : SymTerm := SymTerm.const (4)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n17 n2
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n15 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n14 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n6 n7
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n20 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n11 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n7
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n25 n26
  let n28 : SymTerm := SymTerm.const (1)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n28
  let n30 : SymTerm := SymTerm.const (7)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n29 n30
  let n32 : SymTerm := SymTerm.const (2560)
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n31 n32
  let n34 : SymTerm := SymTerm.const (32)
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n18 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n33 n35
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n0
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n38 n28
  let n40 : SymTerm := SymTerm.const (16)
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n39 n40
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n36 n41
  let n43 : SymTerm := SymTerm.const (42508)
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n42 n43
  let n45 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.bufferCell 5 (PtxSem.Semantics.Width.w16)) n44
  let n46 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.decodeFloat { ebits := 8, mbits := 7, bias := 127, nonFinite := Spec.Numerics.NonFinite.ieee }) n45
  let n47 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n9 n27 n46
  n47

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.const (6)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n15 : SymTerm := SymTerm.const (8)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n16
  let n18 : SymTerm := SymTerm.const (0)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n17 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n23 n24
  n25

def termNormGuard : SymTerm :=
  let n0 : SymTerm := SymTerm.const (6)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  n9

/-- Guarded `SymTerm.denote` join: when `termNormGuard` evaluates to `1`, `termNormKernel` denotes `termNormSpec`. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp)
    (hguard : termNormGuard.denote I [] = some (.int 1)) :
    termNormKernel.denote I [] = termNormSpec.denote I [] :=
  denote_selp_true I [] hguard

end FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C2_E2

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 17 (site 344): by rewriting, asserted case 2 ((¬(param[96] = 0) ∧ param[104] = 0))` (element 3)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 63, Spec steps: 9, Join steps: 1
- Replay plan: 22 obligations, 23 condRules, 7 kernel stages, 6 spec stages -/

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C2_E3
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_sz_D : ℤ)
    (e_input_dQaccum : List ℤ → ℝ)
    (e_input_softmax_scale : ℝ)
    (e_sz_B : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_sz_H : ℤ)
    (e_sz_L : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (buf_5_16 : ℤ → ℤ)
    (decodeBits : ℤ → ℝ) : Prop where
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_L_nonneg : (0 : ℤ) ≤ e_sz_L
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (18446744073709551616 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (18446744073709551616 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (4294967296 : ℤ)
  h_p_52_lo : (0 : ℤ) ≤ p_52
  h_p_52_hi : p_52 < (4294967296 : ℤ)
  h_p_72_lo : (0 : ℤ) ≤ p_72
  h_p_72_hi : p_72 < (18446744073709551616 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_p_60_lo : (0 : ℤ) ≤ p_60
  h_p_60_hi : p_60 < (4294967296 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (4294967296 : ℤ)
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
  h_guard_0 : (¬ (((toSigned .w32 (((ctaidX * (80 : ℤ)) % (4294967296 : ℤ)))) ≥ (toSigned .w32 ((if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else (((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))))) ∧ ((toSigned .w64 (p_96)) ≠ (0 : ℤ))))
  h_guard_1 : (¬ (((toSigned .w32 (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (p_52))) ∨ ((toSigned .w32 ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (((min ((toSigned .w32 ((((ctaidX * (-80 : ℤ)) + (if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else ((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))))) ((80 : ℤ))) % (4294967296 : ℤ)))))))
  h_guard_2 : ((toSigned .w32 (tid)) ≠ (0 : ℤ))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]))
  h_inView_4 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_5 : (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_H)
  h_inView_6 : ((0 : ℤ) ≤ (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_case_0 : ((¬ (p_96 = (0 : ℤ))) ∧ (p_104 = (0 : ℤ)))
  h_pre_0 : (((toSigned .w32 ((p_52) % (4294967296 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_1 : ((0 : ℤ) < (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_2 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_3 : (((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_4 : ((0 : ℤ) ≤ (toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))))
  h_pre_5 : ((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) = (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_6 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_7 : ((toSigned .w32 ((p_60) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_8 : ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (((Int.tdiv ((((if (¬ (p_96 = (0 : ℤ))) then ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) + (e_sz_B * (80 : ℤ))) else (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ))) * (80 : ℤ)) * (128 : ℤ)))
  h_pre_9 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))))))))))
  h_pre_11 : ((¬ (p_96 = (0 : ℤ))) → (((p_96 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_96 + ((e_sz_B + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_12 : ((¬ (p_104 = (0 : ℤ))) → (((p_104 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_104 + (e_sz_B * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))))))) ∧ ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))))) else ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))
  h_pre_14 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (if ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then (if ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (if ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))))
  h_pre_15 : (¬ (¬ (p_96 = (0 : ℤ))) → (e_sz_L = (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))
  h_pre_16 : (e_sz_L < (2147483648 : ℤ))
  h_pre_17 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) = (e_sz_seqlen_q [j_0]))) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_q [j_0])))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))))
  h_pre_18 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_19 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_20 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (Int.tdiv (((e_sz_L + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = e_sz_H) else (nctaidZ = e_sz_B))))
  h_pre_21 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_22 : (ntidX = (256 : ℤ))
  h_pre_23 : (ntidY = (1 : ℤ))
  h_pre_24 : (ntidZ = (1 : ℤ))
  h_pre_25 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))
  h_pre_26 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))))
  h_pre_27 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_28 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_sz_D : ℤ}
  {e_input_dQaccum : List ℤ → ℝ}
  {e_input_softmax_scale : ℝ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_sz_H : ℤ}
  {e_sz_L : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {buf_5_16 : ℤ → ℤ}
  {decodeBits : ℤ → ℝ}
  (H : CertHyps tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_sz_D e_input_dQaccum e_input_softmax_scale e_sz_B e_sz_seqlen_q e_sz_H e_sz_L mem_32 memReal_32 buf_5_16 decodeBits)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_4 :
    ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_5 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_6 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_9 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_10 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_11 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_12 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_16 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_20 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_21 :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_22 :
    (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidZ) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_23 :
    (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidY) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_24 :
    (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_5 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_rule_step [obl_rule_6 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_7 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_6 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_rule_step [obl_rule_8 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_7 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_9 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_8 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_10 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_9 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_11 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))) := by
  recon_rule_step [obl_rule_12 H]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_11 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_13 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_12 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_14 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_15 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))) := by
  recon_rule_step [obl_rule_16 H hg_0]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_16 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_17 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_18 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_19 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_20 H hg_0]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_20 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_21 :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_21 H]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_22 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H, rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H, rule_step_8 H, rule_step_9 H, rule_step_10 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_11 H, rule_step_12 H, rule_step_13 H, rule_step_14 H, rule_step_15 H, rule_step_16 H, rule_step_17 H, rule_step_18 H, rule_step_19 H]

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 5: `decideInCase.normal` -/
private lemma stage_k_5 :
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 6: `norm.r0.init` -/
private lemma stage_k_6 :
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans (stage_k_6 H))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_s_1 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_20 H]

/-- Spec stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_s_2 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 3: `norm.r0.a.rules0` -/
private lemma stage_s_3 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_21 H, rule_step_22 H]

/-- Spec stage 4: `norm.r0.a.normal0` -/
private lemma stage_s_4 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 5: `align` -/
private lemma stage_s_5 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_align [obl_align_22 H, obl_align_23 H, obl_align_24 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans (stage_s_5 H)))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ))))))) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (7)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  let n10 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n11 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n13 : SymTerm := SymTerm.const (80)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n12 n13
  let n15 : SymTerm := SymTerm.const (48)
  let n16 : SymTerm := SymTerm.const (4)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n17 n2
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n15 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n14 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n6 n7
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n20 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n11 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n7
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n25 n26
  let n28 : SymTerm := SymTerm.const (1)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n28
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n29 n0
  let n31 : SymTerm := SymTerm.const (2560)
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n30 n31
  let n33 : SymTerm := SymTerm.const (32)
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n18 n33
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n32 n34
  let n36 : SymTerm := SymTerm.const (6)
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n36
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n38 n28
  let n40 : SymTerm := SymTerm.const (16)
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n39 n40
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n35 n41
  let n43 : SymTerm := SymTerm.const (42510)
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n42 n43
  let n45 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.bufferCell 5 (PtxSem.Semantics.Width.w16)) n44
  let n46 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.decodeFloat { ebits := 8, mbits := 7, bias := 127, nonFinite := Spec.Numerics.NonFinite.ieee }) n45
  let n47 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n9 n27 n46
  n47

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.const (7)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n15 : SymTerm := SymTerm.const (8)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n16
  let n18 : SymTerm := SymTerm.const (0)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n17 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n23 n24
  n25

def termNormGuard : SymTerm :=
  let n0 : SymTerm := SymTerm.const (7)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  n9

/-- Guarded `SymTerm.denote` join: when `termNormGuard` evaluates to `1`, `termNormKernel` denotes `termNormSpec`. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp)
    (hguard : termNormGuard.denote I [] = some (.int 1)) :
    termNormKernel.denote I [] = termNormSpec.denote I [] :=
  denote_selp_true I [] hguard

end FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C2_E3

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 17 (site 344): by rewriting, asserted case 3 ((¬(param[96] = 0) ∧ ¬(param[104] = 0)))` (element 0)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 24, Spec steps: 9, Join steps: 0
- Replay plan: 7 obligations, 7 condRules, 3 kernel stages, 6 spec stages -/

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C3_E0
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidZ ctaidY ctaidX tid p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_input_dQaccum : List ℤ → ℝ)
    (e_input_softmax_scale : ℝ)
    (e_sz_B : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_sz_H : ℤ)
    (e_sz_D : ℤ)
    (e_sz_L : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ) : Prop where
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_L_nonneg : (0 : ℤ) ≤ e_sz_L
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (18446744073709551616 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (18446744073709551616 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (4294967296 : ℤ)
  h_p_52_lo : (0 : ℤ) ≤ p_52
  h_p_52_hi : p_52 < (4294967296 : ℤ)
  h_p_72_lo : (0 : ℤ) ≤ p_72
  h_p_72_hi : p_72 < (18446744073709551616 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_p_60_lo : (0 : ℤ) ≤ p_60
  h_p_60_hi : p_60 < (4294967296 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (4294967296 : ℤ)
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
  h_guard_0 : (¬ (((toSigned .w32 (((ctaidX * (80 : ℤ)) % (4294967296 : ℤ)))) ≥ (toSigned .w32 ((if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else (((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))))) ∧ ((toSigned .w64 (p_96)) ≠ (0 : ℤ))))
  h_guard_1 : (¬ (((toSigned .w32 (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (p_52))) ∨ ((toSigned .w32 ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (((min ((toSigned .w32 ((((ctaidX * (-80 : ℤ)) + (if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else ((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))))) ((80 : ℤ))) % (4294967296 : ℤ)))))))
  h_guard_2 : ((toSigned .w32 (tid)) ≠ (0 : ℤ))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]))
  h_inView_4 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_5 : (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_H)
  h_inView_6 : ((0 : ℤ) ≤ (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_case_0 : ((¬ (p_96 = (0 : ℤ))) ∧ (¬ (p_104 = (0 : ℤ))))
  h_pre_0 : (((toSigned .w32 ((p_52) % (4294967296 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_1 : ((0 : ℤ) < (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_2 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_3 : (((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_4 : ((0 : ℤ) ≤ (toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))))
  h_pre_5 : ((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) = (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_6 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_7 : ((toSigned .w32 ((p_60) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_8 : ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (((Int.tdiv ((((if (¬ (p_96 = (0 : ℤ))) then ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) + (e_sz_B * (80 : ℤ))) else (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ))) * (80 : ℤ)) * (128 : ℤ)))
  h_pre_9 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))))))))))
  h_pre_11 : ((¬ (p_96 = (0 : ℤ))) → (((p_96 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_96 + ((e_sz_B + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_12 : ((¬ (p_104 = (0 : ℤ))) → (((p_104 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_104 + (e_sz_B * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))))))) ∧ ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))))) else ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))
  h_pre_14 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (if ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then (if ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (if ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))))
  h_pre_15 : (¬ (¬ (p_96 = (0 : ℤ))) → (e_sz_L = (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))
  h_pre_16 : (e_sz_L < (2147483648 : ℤ))
  h_pre_17 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) = (e_sz_seqlen_q [j_0]))) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_q [j_0])))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))))
  h_pre_18 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_19 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_20 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (Int.tdiv (((e_sz_L + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = e_sz_H) else (nctaidZ = e_sz_B))))
  h_pre_21 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_22 : (ntidX = (256 : ℤ))
  h_pre_23 : (ntidY = (1 : ℤ))
  h_pre_24 : (ntidZ = (1 : ℤ))
  h_pre_25 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))
  h_pre_26 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))))
  h_pre_27 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_28 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidZ ctaidY ctaidX tid p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_input_dQaccum : List ℤ → ℝ}
  {e_input_softmax_scale : ℝ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_sz_H : ℤ}
  {e_sz_D : ℤ}
  {e_sz_L : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  (H : CertHyps ctaidZ ctaidY ctaidX tid p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_input_dQaccum e_input_softmax_scale e_sz_B e_sz_seqlen_q e_sz_H e_sz_D e_sz_L mem_32 memReal_32)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_1 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_2 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_4 :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_6 :
    (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidZ) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_7 :
    (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidY) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_8 :
    (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_1 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_2 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_4 :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_7 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_8 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans (stage_k_2 H))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  rfl

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_s_1 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_7 H]

/-- Spec stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_s_2 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 3: `norm.r0.a.rules0` -/
private lemma stage_s_3 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_4 H, rule_step_8 H]

/-- Spec stage 4: `norm.r0.a.normal0` -/
private lemma stage_s_4 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 5: `align` -/
private lemma stage_s_5 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_align [obl_align_6 H, obl_align_7 H, obl_align_8 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans (stage_s_5 H)))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (4 : ℤ)) % (18446744073709551616 : ℤ))])) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n14 : SymTerm := SymTerm.const (8)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n14
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n7 n15
  let n17 : SymTerm := SymTerm.const (0)
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n16 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n20
  let n22 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n17
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n22 n23
  n24

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n14 : SymTerm := SymTerm.const (8)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n14
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n7 n15
  let n17 : SymTerm := SymTerm.const (0)
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n16 n17
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n20
  let n22 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n17
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n22 n23
  n24

/-- Exact structural identity on `SymTerm.denote` between normalized kernel and spec. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp) :
    termNormKernel.denote I [] = termNormSpec.denote I [] := rfl

end FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C3_E0

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 17 (site 344): by rewriting, asserted case 3 ((¬(param[96] = 0) ∧ ¬(param[104] = 0)))` (element 1)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 63, Spec steps: 9, Join steps: 1
- Replay plan: 22 obligations, 23 condRules, 7 kernel stages, 6 spec stages -/

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C3_E1
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_sz_D : ℤ)
    (e_input_dQaccum : List ℤ → ℝ)
    (e_input_softmax_scale : ℝ)
    (e_sz_B : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_sz_H : ℤ)
    (e_sz_L : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (buf_5_16 : ℤ → ℤ)
    (decodeBits : ℤ → ℝ) : Prop where
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_L_nonneg : (0 : ℤ) ≤ e_sz_L
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (18446744073709551616 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (18446744073709551616 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (4294967296 : ℤ)
  h_p_52_lo : (0 : ℤ) ≤ p_52
  h_p_52_hi : p_52 < (4294967296 : ℤ)
  h_p_72_lo : (0 : ℤ) ≤ p_72
  h_p_72_hi : p_72 < (18446744073709551616 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_p_60_lo : (0 : ℤ) ≤ p_60
  h_p_60_hi : p_60 < (4294967296 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (4294967296 : ℤ)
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
  h_guard_0 : (¬ (((toSigned .w32 (((ctaidX * (80 : ℤ)) % (4294967296 : ℤ)))) ≥ (toSigned .w32 ((if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else (((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))))) ∧ ((toSigned .w64 (p_96)) ≠ (0 : ℤ))))
  h_guard_1 : (¬ (((toSigned .w32 (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (p_52))) ∨ ((toSigned .w32 ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (((min ((toSigned .w32 ((((ctaidX * (-80 : ℤ)) + (if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else ((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))))) ((80 : ℤ))) % (4294967296 : ℤ)))))))
  h_guard_2 : ((toSigned .w32 (tid)) ≠ (0 : ℤ))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]))
  h_inView_4 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_5 : (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_H)
  h_inView_6 : ((0 : ℤ) ≤ (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_case_0 : ((¬ (p_96 = (0 : ℤ))) ∧ (¬ (p_104 = (0 : ℤ))))
  h_pre_0 : (((toSigned .w32 ((p_52) % (4294967296 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_1 : ((0 : ℤ) < (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_2 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_3 : (((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_4 : ((0 : ℤ) ≤ (toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))))
  h_pre_5 : ((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) = (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_6 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_7 : ((toSigned .w32 ((p_60) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_8 : ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (((Int.tdiv ((((if (¬ (p_96 = (0 : ℤ))) then ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) + (e_sz_B * (80 : ℤ))) else (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ))) * (80 : ℤ)) * (128 : ℤ)))
  h_pre_9 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))))))))))
  h_pre_11 : ((¬ (p_96 = (0 : ℤ))) → (((p_96 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_96 + ((e_sz_B + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_12 : ((¬ (p_104 = (0 : ℤ))) → (((p_104 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_104 + (e_sz_B * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))))))) ∧ ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))))) else ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))
  h_pre_14 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (if ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then (if ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (if ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))))
  h_pre_15 : (¬ (¬ (p_96 = (0 : ℤ))) → (e_sz_L = (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))
  h_pre_16 : (e_sz_L < (2147483648 : ℤ))
  h_pre_17 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) = (e_sz_seqlen_q [j_0]))) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_q [j_0])))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))))
  h_pre_18 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_19 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_20 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (Int.tdiv (((e_sz_L + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = e_sz_H) else (nctaidZ = e_sz_B))))
  h_pre_21 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_22 : (ntidX = (256 : ℤ))
  h_pre_23 : (ntidY = (1 : ℤ))
  h_pre_24 : (ntidZ = (1 : ℤ))
  h_pre_25 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))
  h_pre_26 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))))
  h_pre_27 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_28 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_sz_D : ℤ}
  {e_input_dQaccum : List ℤ → ℝ}
  {e_input_softmax_scale : ℝ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_sz_H : ℤ}
  {e_sz_L : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {buf_5_16 : ℤ → ℤ}
  {decodeBits : ℤ → ℝ}
  (H : CertHyps tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_sz_D e_input_dQaccum e_input_softmax_scale e_sz_B e_sz_seqlen_q e_sz_H e_sz_L mem_32 memReal_32 buf_5_16 decodeBits)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_4 :
    ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_5 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_6 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_9 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_10 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_11 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_12 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_16 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_20 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_21 :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_22 :
    (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidZ) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_23 :
    (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidY) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_24 :
    (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_5 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_rule_step [obl_rule_6 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_7 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_6 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_rule_step [obl_rule_8 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_7 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_9 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_8 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_10 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_9 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_11 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))) := by
  recon_rule_step [obl_rule_12 H]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_11 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_13 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_12 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_14 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_15 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))) := by
  recon_rule_step [obl_rule_16 H hg_0]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_16 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_17 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_18 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_19 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_20 H hg_0]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_20 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_21 :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_21 H]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_22 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H, rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H, rule_step_8 H, rule_step_9 H, rule_step_10 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_11 H, rule_step_12 H, rule_step_13 H, rule_step_14 H, rule_step_15 H, rule_step_16 H, rule_step_17 H, rule_step_18 H, rule_step_19 H]

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 5: `decideInCase.normal` -/
private lemma stage_k_5 :
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 6: `norm.r0.init` -/
private lemma stage_k_6 :
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans (stage_k_6 H))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if ((((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42506 : ℤ))))))) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_s_1 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_20 H]

/-- Spec stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_s_2 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 3: `norm.r0.a.rules0` -/
private lemma stage_s_3 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_21 H, rule_step_22 H]

/-- Spec stage 4: `norm.r0.a.normal0` -/
private lemma stage_s_4 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 5: `align` -/
private lemma stage_s_5 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_align [obl_align_22 H, obl_align_23 H, obl_align_24 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((5 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans (stage_s_5 H)))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (5 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42506 : ℤ)) % (4294967296 : ℤ))))))) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (5)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  let n10 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n11 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n13 : SymTerm := SymTerm.const (80)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n12 n13
  let n15 : SymTerm := SymTerm.const (48)
  let n16 : SymTerm := SymTerm.const (4)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n17 n2
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n15 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n14 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n6 n7
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n20 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n11 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n7
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n25 n26
  let n28 : SymTerm := SymTerm.const (1)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n28
  let n30 : SymTerm := SymTerm.const (7)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n29 n30
  let n32 : SymTerm := SymTerm.const (2560)
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n31 n32
  let n34 : SymTerm := SymTerm.const (32)
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n18 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n33 n35
  let n37 : SymTerm := SymTerm.const (6)
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n38
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n39 n28
  let n41 : SymTerm := SymTerm.const (16)
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n40 n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n36 n42
  let n44 : SymTerm := SymTerm.const (42506)
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n43 n44
  let n46 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.bufferCell 5 (PtxSem.Semantics.Width.w16)) n45
  let n47 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.decodeFloat { ebits := 8, mbits := 7, bias := 127, nonFinite := Spec.Numerics.NonFinite.ieee }) n46
  let n48 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n9 n27 n47
  n48

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.const (5)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n15 : SymTerm := SymTerm.const (8)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n16
  let n18 : SymTerm := SymTerm.const (0)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n17 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n23 n24
  n25

def termNormGuard : SymTerm :=
  let n0 : SymTerm := SymTerm.const (5)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  n9

/-- Guarded `SymTerm.denote` join: when `termNormGuard` evaluates to `1`, `termNormKernel` denotes `termNormSpec`. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp)
    (hguard : termNormGuard.denote I [] = some (.int 1)) :
    termNormKernel.denote I [] = termNormSpec.denote I [] :=
  denote_selp_true I [] hguard

end FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C3_E1

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 17 (site 344): by rewriting, asserted case 3 ((¬(param[96] = 0) ∧ ¬(param[104] = 0)))` (element 2)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 63, Spec steps: 9, Join steps: 1
- Replay plan: 22 obligations, 23 condRules, 7 kernel stages, 6 spec stages -/

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C3_E2
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_sz_D : ℤ)
    (e_input_dQaccum : List ℤ → ℝ)
    (e_input_softmax_scale : ℝ)
    (e_sz_B : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_sz_H : ℤ)
    (e_sz_L : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (buf_5_16 : ℤ → ℤ)
    (decodeBits : ℤ → ℝ) : Prop where
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_L_nonneg : (0 : ℤ) ≤ e_sz_L
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (18446744073709551616 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (18446744073709551616 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (4294967296 : ℤ)
  h_p_52_lo : (0 : ℤ) ≤ p_52
  h_p_52_hi : p_52 < (4294967296 : ℤ)
  h_p_72_lo : (0 : ℤ) ≤ p_72
  h_p_72_hi : p_72 < (18446744073709551616 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_p_60_lo : (0 : ℤ) ≤ p_60
  h_p_60_hi : p_60 < (4294967296 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (4294967296 : ℤ)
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
  h_guard_0 : (¬ (((toSigned .w32 (((ctaidX * (80 : ℤ)) % (4294967296 : ℤ)))) ≥ (toSigned .w32 ((if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else (((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))))) ∧ ((toSigned .w64 (p_96)) ≠ (0 : ℤ))))
  h_guard_1 : (¬ (((toSigned .w32 (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (p_52))) ∨ ((toSigned .w32 ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (((min ((toSigned .w32 ((((ctaidX * (-80 : ℤ)) + (if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else ((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))))) ((80 : ℤ))) % (4294967296 : ℤ)))))))
  h_guard_2 : ((toSigned .w32 (tid)) ≠ (0 : ℤ))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]))
  h_inView_4 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_5 : (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_H)
  h_inView_6 : ((0 : ℤ) ≤ (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_case_0 : ((¬ (p_96 = (0 : ℤ))) ∧ (¬ (p_104 = (0 : ℤ))))
  h_pre_0 : (((toSigned .w32 ((p_52) % (4294967296 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_1 : ((0 : ℤ) < (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_2 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_3 : (((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_4 : ((0 : ℤ) ≤ (toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))))
  h_pre_5 : ((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) = (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_6 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_7 : ((toSigned .w32 ((p_60) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_8 : ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (((Int.tdiv ((((if (¬ (p_96 = (0 : ℤ))) then ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) + (e_sz_B * (80 : ℤ))) else (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ))) * (80 : ℤ)) * (128 : ℤ)))
  h_pre_9 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))))))))))
  h_pre_11 : ((¬ (p_96 = (0 : ℤ))) → (((p_96 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_96 + ((e_sz_B + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_12 : ((¬ (p_104 = (0 : ℤ))) → (((p_104 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_104 + (e_sz_B * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))))))) ∧ ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))))) else ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))
  h_pre_14 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (if ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then (if ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (if ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))))
  h_pre_15 : (¬ (¬ (p_96 = (0 : ℤ))) → (e_sz_L = (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))
  h_pre_16 : (e_sz_L < (2147483648 : ℤ))
  h_pre_17 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) = (e_sz_seqlen_q [j_0]))) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_q [j_0])))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))))
  h_pre_18 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_19 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_20 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (Int.tdiv (((e_sz_L + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = e_sz_H) else (nctaidZ = e_sz_B))))
  h_pre_21 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_22 : (ntidX = (256 : ℤ))
  h_pre_23 : (ntidY = (1 : ℤ))
  h_pre_24 : (ntidZ = (1 : ℤ))
  h_pre_25 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))
  h_pre_26 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))))
  h_pre_27 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_28 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_sz_D : ℤ}
  {e_input_dQaccum : List ℤ → ℝ}
  {e_input_softmax_scale : ℝ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_sz_H : ℤ}
  {e_sz_L : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {buf_5_16 : ℤ → ℤ}
  {decodeBits : ℤ → ℝ}
  (H : CertHyps tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_sz_D e_input_dQaccum e_input_softmax_scale e_sz_B e_sz_seqlen_q e_sz_H e_sz_L mem_32 memReal_32 buf_5_16 decodeBits)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_4 :
    ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_5 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_6 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_9 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_10 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_11 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_12 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_16 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_20 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_21 :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_22 :
    (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidZ) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_23 :
    (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidY) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_24 :
    (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_5 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_rule_step [obl_rule_6 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_7 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_6 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_rule_step [obl_rule_8 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_7 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_9 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_8 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_10 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_9 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_11 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))) := by
  recon_rule_step [obl_rule_12 H]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_11 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_13 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_12 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_14 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_15 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))) := by
  recon_rule_step [obl_rule_16 H hg_0]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_16 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_17 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_18 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_19 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_20 H hg_0]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_20 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_21 :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_21 H]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_22 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H, rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H, rule_step_8 H, rule_step_9 H, rule_step_10 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_11 H, rule_step_12 H, rule_step_13 H, rule_step_14 H, rule_step_15 H, rule_step_16 H, rule_step_17 H, rule_step_18 H, rule_step_19 H]

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 5: `decideInCase.normal` -/
private lemma stage_k_5 :
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 6: `norm.r0.init` -/
private lemma stage_k_6 :
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans (stage_k_6 H))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if ((((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42508 : ℤ))))))) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (2 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_s_1 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_20 H]

/-- Spec stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_s_2 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 3: `norm.r0.a.rules0` -/
private lemma stage_s_3 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_21 H, rule_step_22 H]

/-- Spec stage 4: `norm.r0.a.normal0` -/
private lemma stage_s_4 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 5: `align` -/
private lemma stage_s_5 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_align [obl_align_22 H, obl_align_23 H, obl_align_24 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((6 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (2 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans (stage_s_5 H)))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (6 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42508 : ℤ)) % (4294967296 : ℤ))))))) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (2 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (6)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  let n10 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n11 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n13 : SymTerm := SymTerm.const (80)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n12 n13
  let n15 : SymTerm := SymTerm.const (48)
  let n16 : SymTerm := SymTerm.const (4)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n17 n2
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n15 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n14 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n6 n7
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n20 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n11 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n7
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n25 n26
  let n28 : SymTerm := SymTerm.const (1)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n28
  let n30 : SymTerm := SymTerm.const (7)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n29 n30
  let n32 : SymTerm := SymTerm.const (2560)
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n31 n32
  let n34 : SymTerm := SymTerm.const (32)
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n18 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n33 n35
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n0
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n38 n28
  let n40 : SymTerm := SymTerm.const (16)
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n39 n40
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n36 n41
  let n43 : SymTerm := SymTerm.const (42508)
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n42 n43
  let n45 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.bufferCell 5 (PtxSem.Semantics.Width.w16)) n44
  let n46 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.decodeFloat { ebits := 8, mbits := 7, bias := 127, nonFinite := Spec.Numerics.NonFinite.ieee }) n45
  let n47 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n9 n27 n46
  n47

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.const (6)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n15 : SymTerm := SymTerm.const (8)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n16
  let n18 : SymTerm := SymTerm.const (0)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n17 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n23 n24
  n25

def termNormGuard : SymTerm :=
  let n0 : SymTerm := SymTerm.const (6)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  n9

/-- Guarded `SymTerm.denote` join: when `termNormGuard` evaluates to `1`, `termNormKernel` denotes `termNormSpec`. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp)
    (hguard : termNormGuard.denote I [] = some (.int 1)) :
    termNormKernel.denote I [] = termNormSpec.denote I [] :=
  denote_selp_true I [] hguard

end FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C3_E2

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 17 (site 344): by rewriting, asserted case 3 ((¬(param[96] = 0) ∧ ¬(param[104] = 0)))` (element 3)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 0
- Kernel steps: 63, Spec steps: 9, Join steps: 1
- Replay plan: 22 obligations, 23 condRules, 7 kernel stages, 6 spec stages -/

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C3_E3
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_sz_D : ℤ)
    (e_input_dQaccum : List ℤ → ℝ)
    (e_input_softmax_scale : ℝ)
    (e_sz_B : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_sz_H : ℤ)
    (e_sz_L : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ)
    (buf_5_16 : ℤ → ℤ)
    (decodeBits : ℤ → ℝ) : Prop where
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_L_nonneg : (0 : ℤ) ≤ e_sz_L
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (18446744073709551616 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (18446744073709551616 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (4294967296 : ℤ)
  h_p_52_lo : (0 : ℤ) ≤ p_52
  h_p_52_hi : p_52 < (4294967296 : ℤ)
  h_p_72_lo : (0 : ℤ) ≤ p_72
  h_p_72_hi : p_72 < (18446744073709551616 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_p_60_lo : (0 : ℤ) ≤ p_60
  h_p_60_hi : p_60 < (4294967296 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_56_lo : (0 : ℤ) ≤ p_56
  h_p_56_hi : p_56 < (4294967296 : ℤ)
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
  h_guard_0 : (¬ (((toSigned .w32 (((ctaidX * (80 : ℤ)) % (4294967296 : ℤ)))) ≥ (toSigned .w32 ((if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else (((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ))))) % (4294967296 : ℤ))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))))) ∧ ((toSigned .w64 (p_96)) ≠ (0 : ℤ))))
  h_guard_1 : (¬ (((toSigned .w32 (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (p_52))) ∨ ((toSigned .w32 ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) ≥ (toSigned .w32 (((min ((toSigned .w32 ((((ctaidX * (-80 : ℤ)) + (if ((toSigned .w64 (p_104)) = (0 : ℤ)) then (if ((toSigned .w64 (p_96)) = (0 : ℤ)) then p_48 else ((mem_32 ((((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) + (4 : ℤ)) % (18446744073709551616 : ℤ)))) - (mem_32 (((p_96 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) else (mem_32 (((p_104 + ((toSigned .w32 (ctaidZ)) * (4 : ℤ))) % (18446744073709551616 : ℤ)))))) % (4294967296 : ℤ))))) ((80 : ℤ))) % (4294967296 : ℤ)))))))
  h_guard_2 : ((toSigned .w32 (tid)) ≠ (0 : ℤ))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]))
  h_inView_4 : ((0 : ℤ) ≤ ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_5 : (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_H)
  h_inView_6 : ((0 : ℤ) ≤ (((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_case_0 : ((¬ (p_96 = (0 : ℤ))) ∧ (¬ (p_104 = (0 : ℤ))))
  h_pre_0 : (((toSigned .w32 ((p_52) % (4294967296 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_1 : ((0 : ℤ) < (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_2 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_3 : (((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_4 : ((0 : ℤ) ≤ (toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))))
  h_pre_5 : ((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) = (toSigned .w32 ((p_52) % (4294967296 : ℤ))))
  h_pre_6 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_7 : ((toSigned .w32 ((p_60) % (4294967296 : ℤ))) = (if (¬ (p_96 = (0 : ℤ))) then (1 : ℤ) else e_sz_B))
  h_pre_8 : ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (((Int.tdiv ((((if (¬ (p_96 = (0 : ℤ))) then ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) + (e_sz_B * (80 : ℤ))) else (toSigned .w32 ((p_48) % (4294967296 : ℤ)))) + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ))) * (80 : ℤ)) * (128 : ℤ)))
  h_pre_9 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))))
  h_pre_10 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ ((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))))))))))
  h_pre_11 : ((¬ (p_96 = (0 : ℤ))) → (((p_96 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_96 + ((e_sz_B + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_12 : ((¬ (p_104 = (0 : ℤ))) → (((p_104 % (4 : ℤ)) = (0 : ℤ)) ∧ ((p_104 + (e_sz_B * (4 : ℤ))) ≤ (18446744073709551616 : ℤ))))
  h_pre_13 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))))))) ∧ ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))))) else ((¬ (p_104 = (0 : ℤ))) → ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))))))))
  h_pre_14 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (if ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then (if ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (if ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) ≤ e_sz_L)) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))) else (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) ≤ e_sz_L))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) ≤ e_sz_L))))
  h_pre_15 : (¬ (¬ (p_96 = (0 : ℤ))) → (e_sz_L = (toSigned .w32 ((p_48) % (4294967296 : ℤ)))))
  h_pre_16 : (e_sz_L < (2147483648 : ℤ))
  h_pre_17 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then ((¬ ((p_104 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_104 + (j_0 * (4 : ℤ)))))) = (e_sz_seqlen_q [j_0]))) else (if (¬ (p_96 = (0 : ℤ))) then ((¬ ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_96 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_96 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_q [j_0])))) else ((toSigned .w32 ((p_48) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))))
  h_pre_18 : ((toSigned .w32 ((p_56) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_19 : ((toSigned .w32 ((p_52) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_20 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = (Int.tdiv (((e_sz_L + (80 : ℤ)) - (1 : ℤ))) ((80 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = e_sz_H) else (nctaidZ = e_sz_B))))
  h_pre_21 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (256 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_22 : (ntidX = (256 : ℤ))
  h_pre_23 : (ntidY = (1 : ℤ))
  h_pre_24 : (ntidZ = (1 : ℤ))
  h_pre_25 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))
  h_pre_26 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_96 = (0 : ℤ))) → ((¬ (p_104 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))))
  h_pre_27 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_28 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_104 = (0 : ℤ))) then (((0 : ℤ) ≤ (p_104 + (j_0 * (4 : ℤ)))) ∧ (((p_104 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) else ((¬ (p_96 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_96 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_96 + (j_0 * (4 : ℤ)))) ∧ (((p_96 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_sz_D : ℤ}
  {e_input_dQaccum : List ℤ → ℝ}
  {e_input_softmax_scale : ℝ}
  {e_sz_B : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_sz_H : ℤ}
  {e_sz_L : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  {buf_5_16 : ℤ → ℤ}
  {decodeBits : ℤ → ℝ}
  (H : CertHyps tid ctaidZ ctaidY ctaidX p_104 p_96 p_48 p_52 p_72 p_16 p_60 p_8 p_56 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_sz_D e_input_dQaccum e_input_softmax_scale e_sz_B e_sz_seqlen_q e_sz_H e_sz_L mem_32 memReal_32 buf_5_16 decodeBits)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_4 :
    ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_5 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_6 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_9 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_10 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_11 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_12 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_16 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_20 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_21 :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_22 :
    (((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidZ) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_23 :
    (((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = ctaidY) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_24 :
    (((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 :
    ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 :
    ((((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_5 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 :
    ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) % (4294967296 : ℤ)) = ((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ))) := by
  recon_rule_step [obl_rule_6 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 :
    ((((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_7 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_6 :
    (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) % (4294967296 : ℤ)) = (((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)))) := by
  recon_rule_step [obl_rule_8 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_7 :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_9 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_8 :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_10 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_9 :
    ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) = ((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)))) := by
  recon_rule_step [obl_rule_11 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 :
    (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ)) = (((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))) := by
  recon_rule_step [obl_rule_12 H]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_11 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_13 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_12 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))) := by
  recon_rule_step [obl_rule_14 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_13 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((((tid) % (16 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (16 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_15 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_14 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))) := by
  recon_rule_step [obl_rule_16 H hg_0]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_15 (hg_0 : (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) = (e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_16 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_17 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_17 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) := by
  recon_rule_step [obl_rule_18 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_18 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    (((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = (tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) := by
  recon_rule_step [obl_rule_19 H hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_19 (hg_0 : ¬ (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D)) :
    ((((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ)) = ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) := by
  recon_rule_step [obl_rule_20 H hg_0]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_20 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_21 :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_21 H]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_22 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H, rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H, rule_step_8 H, rule_step_9 H, rule_step_10 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) =
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))))))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_11 H, rule_step_12 H, rule_step_13 H, rule_step_14 H, rule_step_15 H, rule_step_16 H, rule_step_17 H, rule_step_18 H, rule_step_19 H]

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (if (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) + (ctaidX * (80 : ℤ))), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 5: `decideInCase.normal` -/
private lemma stage_k_5 :
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) := by
  recon_stage_normal

/-- Kernel stage 6: `norm.r0.init` -/
private lemma stage_k_6 :
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ))))))) =
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans (stage_k_6 H))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if ((((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D) then ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) else (decodeBits ((buf_5_16 ((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + (((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) * (32 : ℤ)) % (18446744073709551616 : ℤ))) + (((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ)) % (18446744073709551616 : ℤ))) + (42510 : ℤ))))))) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 0: `spec.initNorm` -/
private lemma stage_s_0 :
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ))])) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_s_1 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_20 H]

/-- Spec stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_s_2 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 3: `norm.r0.a.rules0` -/
private lemma stage_s_3 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_rules [rule_step_21 H, rule_step_22 H]

/-- Spec stage 4: `norm.r0.a.normal0` -/
private lemma stage_s_4 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_stage_normal

/-- Spec stage 5: `align` -/
private lemma stage_s_5 :
    ((e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) := by
  recon_apply_align [obl_align_22 H, obl_align_23 H, obl_align_24 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), (((7 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * e_input_softmax_scale) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans (stage_s_5 H)))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if ((((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ)) < e_sz_D) then (e_input_softmax_scale * (e_input_dQaccum [ctaidZ, ctaidY, ((ctaidX * (80 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (48 : ℤ)) % (18446744073709551616 : ℤ))), (((((tid) % (16 : ℤ)) * (8 : ℤ)) + (7 : ℤ)) % (18446744073709551616 : ℤ))])) else (decodeBits ((buf_5_16 (((((((((((tid) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (2560 : ℤ)) + ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) * (32 : ℤ))) + ((((tid + (((tid) / (64 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ)) * (16 : ℤ))) + (42510 : ℤ)) % (4294967296 : ℤ))))))) =
    (e_input_softmax_scale * (e_input_dQaccum [((toSigned .w32 ((ctaidZ) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 ((ctaidY) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((((toSigned .w32 ((ctaidX) % (4294967296 : ℤ))) * (80 : ℤ)) + ((48 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ((((4 : ℤ) + (((tid) % (16 : ℤ)) * (8 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ))])) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (7)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  let n10 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n11 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n13 : SymTerm := SymTerm.const (80)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n12 n13
  let n15 : SymTerm := SymTerm.const (48)
  let n16 : SymTerm := SymTerm.const (4)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n17 n2
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n15 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n14 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n6 n7
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n20 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n11 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n23
  let n25 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n7
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n25 n26
  let n28 : SymTerm := SymTerm.const (1)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n28
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n29 n0
  let n31 : SymTerm := SymTerm.const (2560)
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n30 n31
  let n33 : SymTerm := SymTerm.const (32)
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n18 n33
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n32 n34
  let n36 : SymTerm := SymTerm.const (6)
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n36
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n1 n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n38 n28
  let n40 : SymTerm := SymTerm.const (16)
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n39 n40
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n35 n41
  let n43 : SymTerm := SymTerm.const (42510)
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n42 n43
  let n45 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.bufferCell 5 (PtxSem.Semantics.Width.w16)) n44
  let n46 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.decodeFloat { ebits := 8, mbits := 7, bias := 127, nonFinite := Spec.Numerics.NonFinite.ieee }) n45
  let n47 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n9 n27 n46
  n47

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n3 : SymTerm := SymTerm.const (80)
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n2 n3
  let n5 : SymTerm := SymTerm.const (48)
  let n6 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n7 : SymTerm := SymTerm.const (4)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.const (15)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n8 n9
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n5 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n4 n11
  let n13 : SymTerm := SymTerm.const (7)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n6 n9
  let n15 : SymTerm := SymTerm.const (8)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n16
  let n18 : SymTerm := SymTerm.const (0)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n17 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n20
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n0 n21
  let n23 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.dQaccum" (PtxSem.Symbolic.SpecElemTy.real)) n22
  let n24 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softmax_scale" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n23 n24
  n25

def termNormGuard : SymTerm :=
  let n0 : SymTerm := SymTerm.const (7)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n2 : SymTerm := SymTerm.const (15)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n1 n2
  let n4 : SymTerm := SymTerm.const (8)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n3 n4
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n0 n5
  let n7 : SymTerm := SymTerm.const (0)
  let n8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.D" (PtxSem.Symbolic.SpecElemTy.nat)) n7
  let n9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zcmp (PtxSem.Semantics.Cmp.lt)) n6 n8
  n9

/-- Guarded `SymTerm.denote` join: when `termNormGuard` evaluates to `1`, `termNormKernel` denotes `termNormSpec`. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp)
    (hguard : termNormGuard.denote I [] = some (.int 1)) :
    termNormKernel.denote I [] = termNormSpec.denote I [] :=
  denote_selp_true I [] hguard

end FA_3.FlashAttnBwdPostprocessConvertdQ.f3c61f769c.Functional.Write17_Site344.C3_E3
