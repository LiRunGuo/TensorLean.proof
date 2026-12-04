import Reconstruct.CertTactic

/-! Auto-generated ProofCore replay module for `FA-2/flash_fwd_kernel/sm100_7e0b7a03f1` `Write35_Site1883` (4 certificates). -/

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 35 (site 1883): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 7, lifted cells: 0
- Kernel steps: 51, Spec steps: 11, Join steps: 4
- Replay plan: 12 obligations, 14 condRules, 5 kernel stages, 8 spec stages -/

namespace FA_2.flash_fwd_kernel.sm100_7e0b7a03f1.Functional.Write35_Site1883.E0
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidY ctaidZ tid ctaidX p_180 given_input_alibi_slopes p_441 p_176 p_96 p_100 p_104 p_192 p_204 p_196 p_200 p_184 p_224 p_232 p_248 p_240 p_464 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ p_212 : ℤ)
    (e_input_softcap : ℝ)
    (e_sz_seqlen_k : List ℤ → ℤ)
    (e_input_v : List ℤ → ℝ)
    (e_sz_G : ℤ)
    (e_input_k : List ℤ → ℝ)
    (e_input_q : List ℤ → ℝ)
    (e_input_scale_softmax : ℝ)
    (e_input_window_size_left : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_input_window_size_right : ℤ)
    (e_sz_D : ℤ)
    (e_sz_B : ℤ)
    (e_sz_Hk : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ) : Prop where
  h_e_sz_seqlen_k_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_k xs
  h_e_sz_G_nonneg : (0 : ℤ) ≤ e_sz_G
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_Hk_nonneg : (0 : ℤ) ≤ e_sz_Hk
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (128 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_180_lo : (0 : ℤ) ≤ p_180
  h_p_180_hi : p_180 < (4294967296 : ℤ)
  h_p_441_lo : (0 : ℤ) ≤ p_441
  h_p_441_hi : p_441 < (256 : ℤ)
  h_p_176_lo : (0 : ℤ) ≤ p_176
  h_p_176_hi : p_176 < (4294967296 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (4294967296 : ℤ)
  h_p_100_lo : (0 : ℤ) ≤ p_100
  h_p_100_hi : p_100 < (4294967296 : ℤ)
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (4294967296 : ℤ)
  h_p_192_lo : (0 : ℤ) ≤ p_192
  h_p_192_hi : p_192 < (4294967296 : ℤ)
  h_p_204_lo : (0 : ℤ) ≤ p_204
  h_p_204_hi : p_204 < (4294967296 : ℤ)
  h_p_196_lo : (0 : ℤ) ≤ p_196
  h_p_196_hi : p_196 < (4294967296 : ℤ)
  h_p_200_lo : (0 : ℤ) ≤ p_200
  h_p_200_hi : p_200 < (4294967296 : ℤ)
  h_p_184_lo : (0 : ℤ) ≤ p_184
  h_p_184_hi : p_184 < (4294967296 : ℤ)
  h_p_224_lo : (0 : ℤ) ≤ p_224
  h_p_224_hi : p_224 < (18446744073709551616 : ℤ)
  h_p_232_lo : (0 : ℤ) ≤ p_232
  h_p_232_hi : p_232 < (18446744073709551616 : ℤ)
  h_p_248_lo : (0 : ℤ) ≤ p_248
  h_p_248_hi : p_248 < (18446744073709551616 : ℤ)
  h_p_240_lo : (0 : ℤ) ≤ p_240
  h_p_240_hi : p_240 < (18446744073709551616 : ℤ)
  h_p_464_lo : (0 : ℤ) ≤ p_464
  h_p_464_hi : p_464 < (256 : ℤ)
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
  h_p_212_lo : (0 : ℤ) ≤ p_212
  h_p_212_hi : p_212 < (4294967296 : ℤ)
  h_guard_0 : (¬ ((toSigned .w32 (p_180)) ≤ (toSigned .w32 (((ctaidX * (128 : ℤ)) % (4294967296 : ℤ))))))
  h_inView_0 : ((0 : ℤ) ≤ ctaidY)
  h_inView_1 : (ctaidY < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [ctaidY]))
  h_inView_4 : ((0 : ℤ) ≤ ctaidZ)
  h_inView_5 : (ctaidZ < (e_sz_Hk * e_sz_G))
  h_inView_6 : ((0 : ℤ) ≤ (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_pre_0 : ((0 : ℤ) = given_input_alibi_slopes)
  h_pre_1 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))
  h_pre_2 : ((-1 : ℤ) = e_input_window_size_left)
  h_pre_3 : ((-1 : ℤ) = e_input_window_size_right)
  h_pre_4 : (p_441 = (if ((e_input_window_size_left < (0 : ℤ)) ∧ (e_input_window_size_right = (0 : ℤ))) then (1 : ℤ) else 0))
  h_pre_5 : ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) = e_sz_B)
  h_pre_6 : ((toSigned .w32 ((p_96) % (4294967296 : ℤ))) = (e_sz_Hk * e_sz_G))
  h_pre_7 : ((toSigned .w32 ((p_100) % (4294967296 : ℤ))) = e_sz_Hk)
  h_pre_8 : ((toSigned .w32 ((p_104) % (4294967296 : ℤ))) = e_sz_G)
  h_pre_9 : ((toSigned .w32 ((p_192) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_10 : ((toSigned .w32 ((p_204) % (4294967296 : ℤ))) = ((((toSigned .w32 ((p_192) % (4294967296 : ℤ))) + (31 : ℤ)) / (32 : ℤ)) * (32 : ℤ)))
  h_pre_11 : ((toSigned .w32 ((p_196) % (4294967296 : ℤ))) = ((((toSigned .w32 ((p_180) % (4294967296 : ℤ))) + (127 : ℤ)) / (128 : ℤ)) * (128 : ℤ)))
  h_pre_12 : ((toSigned .w32 ((p_200) % (4294967296 : ℤ))) = ((((toSigned .w32 ((p_184) % (4294967296 : ℤ))) + (127 : ℤ)) / (128 : ℤ)) * (128 : ℤ)))
  h_pre_13 : ((¬ (p_224 = (0 : ℤ))) → ((p_224 + (((toSigned .w32 ((p_176) % (4294967296 : ℤ))) + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ)))
  h_pre_14 : ((¬ (p_232 = (0 : ℤ))) → ((p_232 + (((toSigned .w32 ((p_176) % (4294967296 : ℤ))) + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ)))
  h_pre_15 : ((¬ (p_248 = (0 : ℤ))) → ((p_248 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ)))
  h_pre_16 : ((¬ (p_240 = (0 : ℤ))) → ((p_240 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ)))
  h_pre_17 : ((0 : ℤ) < (toSigned .w32 ((p_184) % (4294967296 : ℤ))))
  h_pre_18 : ((0 : ℤ) < (toSigned .w32 ((p_100) % (4294967296 : ℤ))))
  h_pre_19 : (p_464 ≤ (1 : ℤ))
  h_pre_20 : ((¬ (p_464 = (0 : ℤ))) → (¬ (p_224 = (0 : ℤ))))
  h_pre_21 : ((toSigned .w32 ((p_192) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_22 : ((toSigned .w32 ((p_192) % (4294967296 : ℤ))) = (128 : ℤ))
  h_pre_23 : (((toSigned .w32 ((p_192) % (4294967296 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_24 : (p_224 = (0 : ℤ))
  h_pre_25 : (p_232 = (0 : ℤ))
  h_pre_26 : (p_240 = (0 : ℤ))
  h_pre_27 : (p_248 = (0 : ℤ))
  h_pre_28 : (((toSigned .w32 ((p_184) % (4294967296 : ℤ))) % (32 : ℤ)) = (0 : ℤ))
  h_pre_29 : (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) % (128 : ℤ)) = (0 : ℤ))
  h_pre_30 : (nctaidX = ((((toSigned .w32 ((p_180) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ)))
  h_pre_31 : (nctaidY = (toSigned .w32 ((p_176) % (4294967296 : ℤ))))
  h_pre_32 : (nctaidZ = (toSigned .w32 ((p_96) % (4294967296 : ℤ))))
  h_pre_33 : (ntidX = (128 : ℤ))
  h_pre_34 : (ntidY = (1 : ℤ))
  h_pre_35 : (ntidZ = (1 : ℤ))
  h_pre_36 : ((¬ (p_224 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_224 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ)))) ∧ (((p_224 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_37 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((e_sz_seqlen_k [j_0]) ≤ (131072 : ℤ)))
  h_pre_38 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_224 = (0 : ℤ))) then ((¬ ((p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_224 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_q [j_0])))) else ((toSigned .w32 ((p_180) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0]))))
  h_pre_39 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_248 = (0 : ℤ))) then ((¬ ((p_248 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (if (¬ (p_240 = (0 : ℤ))) then ((¬ ((p_240 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_240 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_k [j_0]))) else (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) - (0 : ℤ)) = (e_sz_seqlen_k [j_0])))) else (if (¬ (p_232 = (0 : ℤ))) then ((¬ ((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_232 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (if (¬ (p_240 = (0 : ℤ))) then ((¬ ((p_240 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((((toSigned .w32 (mem_32 ((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((p_240 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_k [j_0]))) else ((((toSigned .w32 (mem_32 ((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ))))))) - (0 : ℤ)) = (e_sz_seqlen_k [j_0]))))) else (if (¬ (p_240 = (0 : ℤ))) then ((¬ ((p_240 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 ((p_184) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_240 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_k [j_0]))) else (((toSigned .w32 ((p_184) % (4294967296 : ℤ))) - (0 : ℤ)) = (e_sz_seqlen_k [j_0]))))))
  h_pre_40 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (let _p0 : Prop := ((p_224 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _r1 : ℝ := ((((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ))))))) : ℤ) : ℝ);
    let _s2 : ℤ := (p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _p3 : Prop := (_s2 < (0 : ℤ));
    let _r4 : ℝ := ((((toSigned .w32 (mem_32 (_s2)))) : ℤ) : ℝ);
    let _s5 : ℤ := ((toSigned .w32 (mem_32 (_s2))) - (toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))));
    ((¬ (p_224 = (0 : ℤ))) → ((¬ _p0) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ))))))) ∧ ((¬ _p0) ∧ ((¬ _p3) ∧ (((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s2)))) ∧ ((¬ _p3) ∧ (((toSigned .w32 (mem_32 (_s2))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ)))) ∧ ((¬ _p3) ∧ ((¬ _p0) ∧ (_s5 ≤ (toSigned .w32 ((p_180) % (4294967296 : ℤ))))))))))))))))
  h_pre_41 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (let _p0 : Prop := ((p_232 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _r1 : ℝ := ((((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ))))))) : ℤ) : ℝ);
    let _s2 : ℤ := (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _p3 : Prop := (_s2 < (0 : ℤ));
    let _s4 : ℤ := ((toSigned .w32 (mem_32 (_s2))) - (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))));
    ((¬ (p_232 = (0 : ℤ))) → ((¬ _p0) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ))))))) ∧ ((¬ _p0) ∧ ((¬ _p3) ∧ (((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s2)))) ∧ ((¬ _p3) ∧ ((¬ _p0) ∧ (_s4 ≤ (toSigned .w32 ((p_184) % (4294967296 : ℤ))))))))))))))
  h_pre_42 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (let _p0 : Prop := ((p_248 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _r1 : ℝ := ((((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ))))))) : ℤ) : ℝ);
    let _s2 : ℤ := (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _p3 : Prop := (_s2 < (0 : ℤ));
    let _p4 : Prop := ((p_232 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _s5 : ℤ := ((toSigned .w32 (mem_32 (_s2))) - (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))));
    ((¬ (p_248 = (0 : ℤ))) → ((¬ _p0) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ))))))) ∧ ((¬ _p0) ∧ (@ite _ ((¬ (p_232 = (0 : ℤ)))) (Classical.propDecidable _) ((@ite _ (_p3) (Classical.propDecidable _) (((¬ _p0) ∧ (@ite _ ((¬ (p_232 = (0 : ℤ)))) (Classical.propDecidable _) (((¬ _p3) ∧ ((¬ _p4) ∧ ((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ _s5)))) (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_184) % (4294967296 : ℤ)))))))) ((@ite _ (_p4) (Classical.propDecidable _) (((¬ _p0) ∧ (@ite _ ((¬ (p_232 = (0 : ℤ)))) (Classical.propDecidable _) (((¬ _p3) ∧ ((¬ _p4) ∧ ((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ _s5)))) (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_184) % (4294967296 : ℤ)))))))) (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ _s5)))))) (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_184) % (4294967296 : ℤ))))))))))))
  h_pre_43 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_240 = (0 : ℤ))) → ((¬ ((p_240 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_240 + (j_0 * (4 : ℤ))))))))))
  h_pre_44 : ((¬ (p_224 = (0 : ℤ))) → ((¬ ((p_224 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_224 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))))
  h_pre_45 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = ((((toSigned .w32 ((p_180) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (toSigned .w32 ((p_176) % (4294967296 : ℤ)))) else (nctaidZ = (toSigned .w32 ((p_96) % (4294967296 : ℤ)))))))
  h_pre_46 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (128 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_47 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_224 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (((p_224 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))
  h_pre_48 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_248 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_248 + (j_0 * (4 : ℤ)))) ∧ (((p_248 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_240 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_240 + (j_0 * (4 : ℤ)))) ∧ (((p_240 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))) else (if (¬ (p_232 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (((p_232 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_240 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_240 + (j_0 * (4 : ℤ)))) ∧ (((p_240 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))) else ((¬ (p_240 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_240 + (j_0 * (4 : ℤ)))) ∧ (((p_240 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_49 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (let _s0 : ℤ := ((p_224 + (j_0 * (4 : ℤ))) + (4 : ℤ));
    let _p1 : Prop := ((p_224 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _r2 : ℝ := ((((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ))))))) : ℤ) : ℝ);
    let _s3 : ℤ := (p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _s4 : ℤ := (_s3 + (4 : ℤ));
    let _s5 : ℤ := (p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _p6 : Prop := (_s5 < (0 : ℤ));
    let _r7 : ℝ := ((((toSigned .w32 (mem_32 (_s5)))) : ℤ) : ℝ);
    let _p8 : Prop := (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ)))));
    let _p9 : Prop := (¬ ((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5)))));
    ((¬ (p_224 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))) ((@ite _ (_p6) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))) ((¬ _p9 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))))))))) ((¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))) ((@ite _ (_p6) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))) ((¬ _p9 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))))))))))))))))))
  h_pre_50 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (let _s0 : ℤ := ((p_232 + (j_0 * (4 : ℤ))) + (4 : ℤ));
    let _p1 : Prop := ((p_232 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _r2 : ℝ := ((((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ))))))) : ℤ) : ℝ);
    let _s3 : ℤ := (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _s4 : ℤ := (_s3 + (4 : ℤ));
    let _s5 : ℤ := (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _p6 : Prop := (_s5 < (0 : ℤ));
    let _p7 : Prop := (¬ ((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5)))));
    ((¬ (p_232 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))) ((@ite _ (_p6) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))) ((¬ _p7 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))))) ((¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))) ((@ite _ (_p6) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))) ((¬ _p7 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))))))))))))))
  h_pre_51 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_248 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_248 + (j_0 * (4 : ℤ)))) ∧ (((p_248 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (if ((p_248 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (¬ ((p_248 + (j_0 * (4 : ℤ))) < (0 : ℤ)) → (¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_248 + (j_0 * (4 : ℤ)))) ∧ (((p_248 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_232 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (((p_232 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))) else (¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_248 + (j_0 * (4 : ℤ)))) ∧ (((p_248 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_232 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (((p_232 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))))))
  h_pre_52 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_240 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_240 + (j_0 * (4 : ℤ)))) ∧ (((p_240 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidY ctaidZ tid ctaidX p_180 given_input_alibi_slopes p_441 p_176 p_96 p_100 p_104 p_192 p_204 p_196 p_200 p_184 p_224 p_232 p_248 p_240 p_464 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ p_212 : ℤ}
  {e_input_softcap : ℝ}
  {e_sz_seqlen_k : List ℤ → ℤ}
  {e_input_v : List ℤ → ℝ}
  {e_sz_G : ℤ}
  {e_input_k : List ℤ → ℝ}
  {e_input_q : List ℤ → ℝ}
  {e_input_scale_softmax : ℝ}
  {e_input_window_size_left : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_input_window_size_right : ℤ}
  {e_sz_D : ℤ}
  {e_sz_B : ℤ}
  {e_sz_Hk : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  (H : CertHyps ctaidY ctaidZ tid ctaidX p_180 given_input_alibi_slopes p_441 p_176 p_96 p_100 p_104 p_192 p_204 p_196 p_200 p_184 p_224 p_232 p_248 p_240 p_464 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ p_212 e_input_softcap e_sz_seqlen_k e_input_v e_sz_G e_input_k e_input_q e_input_scale_softmax e_input_window_size_left e_sz_seqlen_q e_input_window_size_right e_sz_D e_sz_B e_sz_Hk mem_32 memReal_32)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_6 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) :
    ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < e_sz_D) :
    ((((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (112 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_9 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_10 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer of the launch the case fixes, its value" [the value the bounds of the parameters give, Int.le_antisymm (lo ≤ x ≤ hi, lo = hi)] -/
private lemma obl_rule_11 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (e_sz_D = (128 : ℤ)) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_12 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (((0 : ℤ) ≤ (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_13 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_14 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : ¬ (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_15 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : ¬ (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ))) := by
  recon_cert_int

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_16 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) :
    (((0 : ℤ) ≤ (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_17 :
    ((((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_stage_normal

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_6 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) :
    ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ))) := by
  recon_rule_step [obl_rule_7 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < e_sz_D) :
    ((((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (112 : ℤ))) := by
  recon_rule_step [obl_rule_8 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < e_sz_D) :
    ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (112 : ℤ))), ctaidZ, j_1]) = (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_9 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ))) := by
  recon_rule_step [obl_rule_10 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "an integer of the launch the case fixes, its value" [the value the bounds of the parameters give, Int.le_antisymm (lo ≤ x ≤ hi, lo = hi)] -/
private lemma rule_step_6 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (e_sz_D = (128 : ℤ)) := by
  recon_rule_step [obl_rule_11 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_7 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_12 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_8 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ))) := by
  recon_rule_step [obl_rule_13 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_9 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ))), ctaidZ, j_1]) = (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : ¬ (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_14 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_11 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : ¬ (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ))) := by
  recon_rule_step [obl_rule_15 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_12 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) :
    ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_13 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) :
    ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_16 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

set_option maxHeartbeats 800000 in
/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ)) % (18446744073709551616 : ℤ))]))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ)) % (18446744073709551616 : ℤ))])))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H]

set_option maxHeartbeats 800000 in
/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) := by
  recon_apply_rules [rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H, rule_step_8 H, rule_step_9 H, rule_step_10 H, rule_step_11 H]

set_option maxHeartbeats 800000 in
/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ)) % (18446744073709551616 : ℤ))]))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ)) % (18446744073709551616 : ℤ))])))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans (stage_k_4 H))))

set_option maxHeartbeats 800000 in
/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Spec stage 0: `specPrep` -/
private lemma stage_s_0 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (Real.exp ((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else ((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (Real.exp ((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else ((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Spec stage 1: `spec.initNorm` -/
private lemma stage_s_1 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (Real.exp ((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else ((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (Real.exp ((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else ((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_stage_init_norm

set_option maxHeartbeats 800000 in
/-- Spec stage 2: `spec.decide` -/
private lemma stage_s_2 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Spec stage 3: `norm.r0.a.rules_cf` -/
private lemma stage_s_3 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_apply_rules [rule_step_12 H]

set_option maxHeartbeats 800000 in
/-- Spec stage 4: `norm.r0.a.normal_cf` -/
private lemma stage_s_4 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Spec stage 5: `norm.r0.a.rules0` -/
private lemma stage_s_5 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_apply_rules [rule_step_12 H, rule_step_13 H]

set_option maxHeartbeats 800000 in
/-- Spec stage 6: `norm.r0.a.normal0` -/
private lemma stage_s_6 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Spec stage 7: `align` -/
private lemma stage_s_7 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_apply_align [obl_align_17 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]))) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans ((stage_s_5 H).trans ((stage_s_6 H).trans (stage_s_7 H)))))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ)) % (18446744073709551616 : ℤ))]))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (68 : ℤ)) % (18446744073709551616 : ℤ))])))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softcap" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n2 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n0
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.realCmp (PtxSem.Semantics.Cmp.eq)) n1 n2
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n0
  let n6 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.seqlen_k" (PtxSem.Symbolic.SpecElemTy.nat)) n5
  let n7 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n8 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n9 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.G" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n8 n9
  let n11 : SymTerm := SymTerm.const (68)
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n13 : SymTerm := SymTerm.const (7)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n12 n13
  let n15 : SymTerm := SymTerm.const (8)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n11 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n17 n0
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n7 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n20
  let n22 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.v" (PtxSem.Symbolic.SpecElemTy.real)) n21
  let n23 : SymTerm := SymTerm.const (128)
  let n24 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 1)
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n7 n0
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n24 n26
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n27
  let n29 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.k" (PtxSem.Symbolic.SpecElemTy.real)) n28
  let n30 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n30 n23
  let n32 : SymTerm := SymTerm.const (112)
  let n33 : SymTerm := SymTerm.const (3)
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n12 n33
  let n35 : SymTerm := SymTerm.const (15)
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n34 n35
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n32 n36
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n31 n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n8 n25
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n38 n39
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n40
  let n42 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.q" (PtxSem.Symbolic.SpecElemTy.real)) n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n29 n42
  let n44 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n23 n43
  let n45 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.scale_softmax" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n44 n45
  let n47 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n46
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n22 n47
  let n49 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n6 n48
  let n50 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n6 n47
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n49 n50
  let n52 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n6 n22
  let n53 : SymTerm := SymTerm.const (1)
  let n54 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n53
  let n55 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n6 n54
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n52 n55
  let n57 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n3 n51 n56
  n57

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n0
  let n3 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.seqlen_k" (PtxSem.Symbolic.SpecElemTy.nat)) n2
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n5 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n6 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.G" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n5 n6
  let n8 : SymTerm := SymTerm.const (68)
  let n9 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n10 : SymTerm := SymTerm.const (7)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n9 n10
  let n12 : SymTerm := SymTerm.const (8)
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n11 n12
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n8 n13
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n14 n0
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n7 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n17
  let n19 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.v" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n20 : SymTerm := SymTerm.const (128)
  let n21 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 1)
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n0
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n7 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n21 n23
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.k" (PtxSem.Symbolic.SpecElemTy.real)) n25
  let n27 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n27 n20
  let n29 : SymTerm := SymTerm.const (112)
  let n30 : SymTerm := SymTerm.const (3)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n9 n30
  let n32 : SymTerm := SymTerm.const (15)
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n31 n32
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n29 n33
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n28 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n5 n22
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n35 n36
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n37
  let n39 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.q" (PtxSem.Symbolic.SpecElemTy.real)) n38
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n26 n39
  let n41 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n20 n40
  let n42 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.scale_softmax" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n41 n42
  let n44 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n43
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n19 n44
  let n46 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n3 n45
  let n47 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n3 n44
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n46 n47
  n48

def termNormGuard : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softcap" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n2 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n0
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.realCmp (PtxSem.Semantics.Cmp.eq)) n1 n2
  n3

/-- Guarded `SymTerm.denote` join: when `termNormGuard` evaluates to `1`, `termNormKernel` denotes `termNormSpec`. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp)
    (hguard : termNormGuard.denote I [] = some (.int 1)) :
    termNormKernel.denote I [] = termNormSpec.denote I [] :=
  denote_selp_true I [] hguard

end FA_2.flash_fwd_kernel.sm100_7e0b7a03f1.Functional.Write35_Site1883.E0

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 35 (site 1883): by rewriting` (element 1)
- Outcome: `equalBy`, CTA bits: 7, lifted cells: 0
- Kernel steps: 51, Spec steps: 11, Join steps: 4
- Replay plan: 12 obligations, 14 condRules, 5 kernel stages, 8 spec stages -/

namespace FA_2.flash_fwd_kernel.sm100_7e0b7a03f1.Functional.Write35_Site1883.E1
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidY ctaidZ tid ctaidX p_180 given_input_alibi_slopes p_441 p_176 p_96 p_100 p_104 p_192 p_204 p_196 p_200 p_184 p_224 p_232 p_248 p_240 p_464 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ p_212 : ℤ)
    (e_input_softcap : ℝ)
    (e_sz_seqlen_k : List ℤ → ℤ)
    (e_input_v : List ℤ → ℝ)
    (e_sz_G : ℤ)
    (e_input_k : List ℤ → ℝ)
    (e_input_q : List ℤ → ℝ)
    (e_input_scale_softmax : ℝ)
    (e_input_window_size_left : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_input_window_size_right : ℤ)
    (e_sz_D : ℤ)
    (e_sz_B : ℤ)
    (e_sz_Hk : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ) : Prop where
  h_e_sz_seqlen_k_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_k xs
  h_e_sz_G_nonneg : (0 : ℤ) ≤ e_sz_G
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_Hk_nonneg : (0 : ℤ) ≤ e_sz_Hk
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (128 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_180_lo : (0 : ℤ) ≤ p_180
  h_p_180_hi : p_180 < (4294967296 : ℤ)
  h_p_441_lo : (0 : ℤ) ≤ p_441
  h_p_441_hi : p_441 < (256 : ℤ)
  h_p_176_lo : (0 : ℤ) ≤ p_176
  h_p_176_hi : p_176 < (4294967296 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (4294967296 : ℤ)
  h_p_100_lo : (0 : ℤ) ≤ p_100
  h_p_100_hi : p_100 < (4294967296 : ℤ)
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (4294967296 : ℤ)
  h_p_192_lo : (0 : ℤ) ≤ p_192
  h_p_192_hi : p_192 < (4294967296 : ℤ)
  h_p_204_lo : (0 : ℤ) ≤ p_204
  h_p_204_hi : p_204 < (4294967296 : ℤ)
  h_p_196_lo : (0 : ℤ) ≤ p_196
  h_p_196_hi : p_196 < (4294967296 : ℤ)
  h_p_200_lo : (0 : ℤ) ≤ p_200
  h_p_200_hi : p_200 < (4294967296 : ℤ)
  h_p_184_lo : (0 : ℤ) ≤ p_184
  h_p_184_hi : p_184 < (4294967296 : ℤ)
  h_p_224_lo : (0 : ℤ) ≤ p_224
  h_p_224_hi : p_224 < (18446744073709551616 : ℤ)
  h_p_232_lo : (0 : ℤ) ≤ p_232
  h_p_232_hi : p_232 < (18446744073709551616 : ℤ)
  h_p_248_lo : (0 : ℤ) ≤ p_248
  h_p_248_hi : p_248 < (18446744073709551616 : ℤ)
  h_p_240_lo : (0 : ℤ) ≤ p_240
  h_p_240_hi : p_240 < (18446744073709551616 : ℤ)
  h_p_464_lo : (0 : ℤ) ≤ p_464
  h_p_464_hi : p_464 < (256 : ℤ)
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
  h_p_212_lo : (0 : ℤ) ≤ p_212
  h_p_212_hi : p_212 < (4294967296 : ℤ)
  h_guard_0 : (¬ ((toSigned .w32 (p_180)) ≤ (toSigned .w32 (((ctaidX * (128 : ℤ)) % (4294967296 : ℤ))))))
  h_inView_0 : ((0 : ℤ) ≤ ctaidY)
  h_inView_1 : (ctaidY < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [ctaidY]))
  h_inView_4 : ((0 : ℤ) ≤ ctaidZ)
  h_inView_5 : (ctaidZ < (e_sz_Hk * e_sz_G))
  h_inView_6 : ((0 : ℤ) ≤ (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_pre_0 : ((0 : ℤ) = given_input_alibi_slopes)
  h_pre_1 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))
  h_pre_2 : ((-1 : ℤ) = e_input_window_size_left)
  h_pre_3 : ((-1 : ℤ) = e_input_window_size_right)
  h_pre_4 : (p_441 = (if ((e_input_window_size_left < (0 : ℤ)) ∧ (e_input_window_size_right = (0 : ℤ))) then (1 : ℤ) else 0))
  h_pre_5 : ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) = e_sz_B)
  h_pre_6 : ((toSigned .w32 ((p_96) % (4294967296 : ℤ))) = (e_sz_Hk * e_sz_G))
  h_pre_7 : ((toSigned .w32 ((p_100) % (4294967296 : ℤ))) = e_sz_Hk)
  h_pre_8 : ((toSigned .w32 ((p_104) % (4294967296 : ℤ))) = e_sz_G)
  h_pre_9 : ((toSigned .w32 ((p_192) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_10 : ((toSigned .w32 ((p_204) % (4294967296 : ℤ))) = ((((toSigned .w32 ((p_192) % (4294967296 : ℤ))) + (31 : ℤ)) / (32 : ℤ)) * (32 : ℤ)))
  h_pre_11 : ((toSigned .w32 ((p_196) % (4294967296 : ℤ))) = ((((toSigned .w32 ((p_180) % (4294967296 : ℤ))) + (127 : ℤ)) / (128 : ℤ)) * (128 : ℤ)))
  h_pre_12 : ((toSigned .w32 ((p_200) % (4294967296 : ℤ))) = ((((toSigned .w32 ((p_184) % (4294967296 : ℤ))) + (127 : ℤ)) / (128 : ℤ)) * (128 : ℤ)))
  h_pre_13 : ((¬ (p_224 = (0 : ℤ))) → ((p_224 + (((toSigned .w32 ((p_176) % (4294967296 : ℤ))) + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ)))
  h_pre_14 : ((¬ (p_232 = (0 : ℤ))) → ((p_232 + (((toSigned .w32 ((p_176) % (4294967296 : ℤ))) + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ)))
  h_pre_15 : ((¬ (p_248 = (0 : ℤ))) → ((p_248 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ)))
  h_pre_16 : ((¬ (p_240 = (0 : ℤ))) → ((p_240 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ)))
  h_pre_17 : ((0 : ℤ) < (toSigned .w32 ((p_184) % (4294967296 : ℤ))))
  h_pre_18 : ((0 : ℤ) < (toSigned .w32 ((p_100) % (4294967296 : ℤ))))
  h_pre_19 : (p_464 ≤ (1 : ℤ))
  h_pre_20 : ((¬ (p_464 = (0 : ℤ))) → (¬ (p_224 = (0 : ℤ))))
  h_pre_21 : ((toSigned .w32 ((p_192) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_22 : ((toSigned .w32 ((p_192) % (4294967296 : ℤ))) = (128 : ℤ))
  h_pre_23 : (((toSigned .w32 ((p_192) % (4294967296 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_24 : (p_224 = (0 : ℤ))
  h_pre_25 : (p_232 = (0 : ℤ))
  h_pre_26 : (p_240 = (0 : ℤ))
  h_pre_27 : (p_248 = (0 : ℤ))
  h_pre_28 : (((toSigned .w32 ((p_184) % (4294967296 : ℤ))) % (32 : ℤ)) = (0 : ℤ))
  h_pre_29 : (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) % (128 : ℤ)) = (0 : ℤ))
  h_pre_30 : (nctaidX = ((((toSigned .w32 ((p_180) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ)))
  h_pre_31 : (nctaidY = (toSigned .w32 ((p_176) % (4294967296 : ℤ))))
  h_pre_32 : (nctaidZ = (toSigned .w32 ((p_96) % (4294967296 : ℤ))))
  h_pre_33 : (ntidX = (128 : ℤ))
  h_pre_34 : (ntidY = (1 : ℤ))
  h_pre_35 : (ntidZ = (1 : ℤ))
  h_pre_36 : ((¬ (p_224 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_224 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ)))) ∧ (((p_224 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_37 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((e_sz_seqlen_k [j_0]) ≤ (131072 : ℤ)))
  h_pre_38 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_224 = (0 : ℤ))) then ((¬ ((p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_224 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_q [j_0])))) else ((toSigned .w32 ((p_180) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0]))))
  h_pre_39 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_248 = (0 : ℤ))) then ((¬ ((p_248 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (if (¬ (p_240 = (0 : ℤ))) then ((¬ ((p_240 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_240 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_k [j_0]))) else (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) - (0 : ℤ)) = (e_sz_seqlen_k [j_0])))) else (if (¬ (p_232 = (0 : ℤ))) then ((¬ ((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_232 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (if (¬ (p_240 = (0 : ℤ))) then ((¬ ((p_240 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((((toSigned .w32 (mem_32 ((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((p_240 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_k [j_0]))) else ((((toSigned .w32 (mem_32 ((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ))))))) - (0 : ℤ)) = (e_sz_seqlen_k [j_0]))))) else (if (¬ (p_240 = (0 : ℤ))) then ((¬ ((p_240 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 ((p_184) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_240 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_k [j_0]))) else (((toSigned .w32 ((p_184) % (4294967296 : ℤ))) - (0 : ℤ)) = (e_sz_seqlen_k [j_0]))))))
  h_pre_40 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (let _p0 : Prop := ((p_224 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _r1 : ℝ := ((((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ))))))) : ℤ) : ℝ);
    let _s2 : ℤ := (p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _p3 : Prop := (_s2 < (0 : ℤ));
    let _r4 : ℝ := ((((toSigned .w32 (mem_32 (_s2)))) : ℤ) : ℝ);
    let _s5 : ℤ := ((toSigned .w32 (mem_32 (_s2))) - (toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))));
    ((¬ (p_224 = (0 : ℤ))) → ((¬ _p0) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ))))))) ∧ ((¬ _p0) ∧ ((¬ _p3) ∧ (((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s2)))) ∧ ((¬ _p3) ∧ (((toSigned .w32 (mem_32 (_s2))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ)))) ∧ ((¬ _p3) ∧ ((¬ _p0) ∧ (_s5 ≤ (toSigned .w32 ((p_180) % (4294967296 : ℤ))))))))))))))))
  h_pre_41 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (let _p0 : Prop := ((p_232 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _r1 : ℝ := ((((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ))))))) : ℤ) : ℝ);
    let _s2 : ℤ := (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _p3 : Prop := (_s2 < (0 : ℤ));
    let _s4 : ℤ := ((toSigned .w32 (mem_32 (_s2))) - (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))));
    ((¬ (p_232 = (0 : ℤ))) → ((¬ _p0) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ))))))) ∧ ((¬ _p0) ∧ ((¬ _p3) ∧ (((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s2)))) ∧ ((¬ _p3) ∧ ((¬ _p0) ∧ (_s4 ≤ (toSigned .w32 ((p_184) % (4294967296 : ℤ))))))))))))))
  h_pre_42 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (let _p0 : Prop := ((p_248 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _r1 : ℝ := ((((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ))))))) : ℤ) : ℝ);
    let _s2 : ℤ := (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _p3 : Prop := (_s2 < (0 : ℤ));
    let _p4 : Prop := ((p_232 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _s5 : ℤ := ((toSigned .w32 (mem_32 (_s2))) - (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))));
    ((¬ (p_248 = (0 : ℤ))) → ((¬ _p0) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ))))))) ∧ ((¬ _p0) ∧ (@ite _ ((¬ (p_232 = (0 : ℤ)))) (Classical.propDecidable _) ((@ite _ (_p3) (Classical.propDecidable _) (((¬ _p0) ∧ (@ite _ ((¬ (p_232 = (0 : ℤ)))) (Classical.propDecidable _) (((¬ _p3) ∧ ((¬ _p4) ∧ ((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ _s5)))) (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_184) % (4294967296 : ℤ)))))))) ((@ite _ (_p4) (Classical.propDecidable _) (((¬ _p0) ∧ (@ite _ ((¬ (p_232 = (0 : ℤ)))) (Classical.propDecidable _) (((¬ _p3) ∧ ((¬ _p4) ∧ ((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ _s5)))) (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_184) % (4294967296 : ℤ)))))))) (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ _s5)))))) (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_184) % (4294967296 : ℤ))))))))))))
  h_pre_43 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_240 = (0 : ℤ))) → ((¬ ((p_240 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_240 + (j_0 * (4 : ℤ))))))))))
  h_pre_44 : ((¬ (p_224 = (0 : ℤ))) → ((¬ ((p_224 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_224 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))))
  h_pre_45 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = ((((toSigned .w32 ((p_180) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (toSigned .w32 ((p_176) % (4294967296 : ℤ)))) else (nctaidZ = (toSigned .w32 ((p_96) % (4294967296 : ℤ)))))))
  h_pre_46 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (128 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_47 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_224 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (((p_224 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))
  h_pre_48 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_248 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_248 + (j_0 * (4 : ℤ)))) ∧ (((p_248 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_240 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_240 + (j_0 * (4 : ℤ)))) ∧ (((p_240 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))) else (if (¬ (p_232 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (((p_232 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_240 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_240 + (j_0 * (4 : ℤ)))) ∧ (((p_240 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))) else ((¬ (p_240 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_240 + (j_0 * (4 : ℤ)))) ∧ (((p_240 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_49 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (let _s0 : ℤ := ((p_224 + (j_0 * (4 : ℤ))) + (4 : ℤ));
    let _p1 : Prop := ((p_224 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _r2 : ℝ := ((((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ))))))) : ℤ) : ℝ);
    let _s3 : ℤ := (p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _s4 : ℤ := (_s3 + (4 : ℤ));
    let _s5 : ℤ := (p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _p6 : Prop := (_s5 < (0 : ℤ));
    let _r7 : ℝ := ((((toSigned .w32 (mem_32 (_s5)))) : ℤ) : ℝ);
    let _p8 : Prop := (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ)))));
    let _p9 : Prop := (¬ ((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5)))));
    ((¬ (p_224 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))) ((@ite _ (_p6) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))) ((¬ _p9 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))))))))) ((¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))) ((@ite _ (_p6) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))) ((¬ _p9 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))))))))))))))))))
  h_pre_50 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (let _s0 : ℤ := ((p_232 + (j_0 * (4 : ℤ))) + (4 : ℤ));
    let _p1 : Prop := ((p_232 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _r2 : ℝ := ((((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ))))))) : ℤ) : ℝ);
    let _s3 : ℤ := (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _s4 : ℤ := (_s3 + (4 : ℤ));
    let _s5 : ℤ := (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _p6 : Prop := (_s5 < (0 : ℤ));
    let _p7 : Prop := (¬ ((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5)))));
    ((¬ (p_232 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))) ((@ite _ (_p6) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))) ((¬ _p7 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))))) ((¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))) ((@ite _ (_p6) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))) ((¬ _p7 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))))))))))))))
  h_pre_51 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_248 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_248 + (j_0 * (4 : ℤ)))) ∧ (((p_248 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (if ((p_248 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (¬ ((p_248 + (j_0 * (4 : ℤ))) < (0 : ℤ)) → (¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_248 + (j_0 * (4 : ℤ)))) ∧ (((p_248 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_232 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (((p_232 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))) else (¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_248 + (j_0 * (4 : ℤ)))) ∧ (((p_248 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_232 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (((p_232 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))))))
  h_pre_52 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_240 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_240 + (j_0 * (4 : ℤ)))) ∧ (((p_240 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidY ctaidZ tid ctaidX p_180 given_input_alibi_slopes p_441 p_176 p_96 p_100 p_104 p_192 p_204 p_196 p_200 p_184 p_224 p_232 p_248 p_240 p_464 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ p_212 : ℤ}
  {e_input_softcap : ℝ}
  {e_sz_seqlen_k : List ℤ → ℤ}
  {e_input_v : List ℤ → ℝ}
  {e_sz_G : ℤ}
  {e_input_k : List ℤ → ℝ}
  {e_input_q : List ℤ → ℝ}
  {e_input_scale_softmax : ℝ}
  {e_input_window_size_left : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_input_window_size_right : ℤ}
  {e_sz_D : ℤ}
  {e_sz_B : ℤ}
  {e_sz_Hk : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  (H : CertHyps ctaidY ctaidZ tid ctaidX p_180 given_input_alibi_slopes p_441 p_176 p_96 p_100 p_104 p_192 p_204 p_196 p_200 p_184 p_224 p_232 p_248 p_240 p_464 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ p_212 e_input_softcap e_sz_seqlen_k e_input_v e_sz_G e_input_k e_input_q e_input_scale_softmax e_input_window_size_left e_sz_seqlen_q e_input_window_size_right e_sz_D e_sz_B e_sz_Hk mem_32 memReal_32)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_6 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) :
    ((((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < e_sz_D) :
    ((((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (112 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_9 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_10 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer of the launch the case fixes, its value" [the value the bounds of the parameters give, Int.le_antisymm (lo ≤ x ≤ hi, lo = hi)] -/
private lemma obl_rule_11 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (e_sz_D = (128 : ℤ)) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_12 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (((0 : ℤ) ≤ (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_13 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_14 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : ¬ (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_15 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : ¬ (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ))) := by
  recon_cert_int

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_16 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) :
    (((0 : ℤ) ≤ (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_17 :
    ((((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_stage_normal

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_6 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) :
    ((((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ))) := by
  recon_rule_step [obl_rule_7 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < e_sz_D) :
    ((((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (112 : ℤ))) := by
  recon_rule_step [obl_rule_8 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < e_sz_D) :
    ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (112 : ℤ))), ctaidZ, j_1]) = (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_9 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ))) := by
  recon_rule_step [obl_rule_10 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "an integer of the launch the case fixes, its value" [the value the bounds of the parameters give, Int.le_antisymm (lo ≤ x ≤ hi, lo = hi)] -/
private lemma rule_step_6 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (e_sz_D = (128 : ℤ)) := by
  recon_rule_step [obl_rule_11 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_7 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_12 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_8 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ))) := by
  recon_rule_step [obl_rule_13 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_9 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ))), ctaidZ, j_1]) = (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : ¬ (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_14 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_11 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : ¬ (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ))) := by
  recon_rule_step [obl_rule_15 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_12 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) :
    ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_13 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) :
    ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_16 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

set_option maxHeartbeats 800000 in
/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ)) % (18446744073709551616 : ℤ))]))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ)) % (18446744073709551616 : ℤ))])))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H]

set_option maxHeartbeats 800000 in
/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) := by
  recon_apply_rules [rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H, rule_step_8 H, rule_step_9 H, rule_step_10 H, rule_step_11 H]

set_option maxHeartbeats 800000 in
/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ)) % (18446744073709551616 : ℤ))]))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ)) % (18446744073709551616 : ℤ))])))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans (stage_k_4 H))))

set_option maxHeartbeats 800000 in
/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Spec stage 0: `specPrep` -/
private lemma stage_s_0 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (Real.exp ((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else ((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (Real.exp ((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else ((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))]))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Spec stage 1: `spec.initNorm` -/
private lemma stage_s_1 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (Real.exp ((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else ((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (Real.exp ((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else ((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))]))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_stage_init_norm

set_option maxHeartbeats 800000 in
/-- Spec stage 2: `spec.decide` -/
private lemma stage_s_2 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Spec stage 3: `norm.r0.a.rules_cf` -/
private lemma stage_s_3 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_apply_rules [rule_step_12 H]

set_option maxHeartbeats 800000 in
/-- Spec stage 4: `norm.r0.a.normal_cf` -/
private lemma stage_s_4 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Spec stage 5: `norm.r0.a.rules0` -/
private lemma stage_s_5 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_apply_rules [rule_step_12 H, rule_step_13 H]

set_option maxHeartbeats 800000 in
/-- Spec stage 6: `norm.r0.a.normal0` -/
private lemma stage_s_6 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Spec stage 7: `align` -/
private lemma stage_s_7 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_apply_align [obl_align_17 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((69 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))]))) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans ((stage_s_5 H).trans ((stage_s_6 H).trans (stage_s_7 H)))))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ)) % (18446744073709551616 : ℤ))]))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (69 : ℤ)) % (18446744073709551616 : ℤ))])))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) + (1 : ℤ)) % (18446744073709551616 : ℤ))]))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softcap" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n2 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n0
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.realCmp (PtxSem.Semantics.Cmp.eq)) n1 n2
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n0
  let n6 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.seqlen_k" (PtxSem.Symbolic.SpecElemTy.nat)) n5
  let n7 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n8 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n9 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.G" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n8 n9
  let n11 : SymTerm := SymTerm.const (69)
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n13 : SymTerm := SymTerm.const (7)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n12 n13
  let n15 : SymTerm := SymTerm.const (8)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n11 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n17 n0
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n7 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n20
  let n22 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.v" (PtxSem.Symbolic.SpecElemTy.real)) n21
  let n23 : SymTerm := SymTerm.const (128)
  let n24 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 1)
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n7 n0
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n24 n26
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n27
  let n29 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.k" (PtxSem.Symbolic.SpecElemTy.real)) n28
  let n30 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n30 n23
  let n32 : SymTerm := SymTerm.const (112)
  let n33 : SymTerm := SymTerm.const (3)
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n12 n33
  let n35 : SymTerm := SymTerm.const (15)
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n34 n35
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n32 n36
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n31 n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n8 n25
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n38 n39
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n40
  let n42 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.q" (PtxSem.Symbolic.SpecElemTy.real)) n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n29 n42
  let n44 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n23 n43
  let n45 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.scale_softmax" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n44 n45
  let n47 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n46
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n22 n47
  let n49 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n6 n48
  let n50 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n6 n47
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n49 n50
  let n52 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n6 n22
  let n53 : SymTerm := SymTerm.const (1)
  let n54 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n53
  let n55 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n6 n54
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n52 n55
  let n57 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n3 n51 n56
  n57

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n0
  let n3 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.seqlen_k" (PtxSem.Symbolic.SpecElemTy.nat)) n2
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n5 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n6 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.G" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n5 n6
  let n8 : SymTerm := SymTerm.const (69)
  let n9 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n10 : SymTerm := SymTerm.const (7)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n9 n10
  let n12 : SymTerm := SymTerm.const (8)
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n11 n12
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n8 n13
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n14 n0
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n7 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n17
  let n19 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.v" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n20 : SymTerm := SymTerm.const (128)
  let n21 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 1)
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n0
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n7 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n21 n23
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.k" (PtxSem.Symbolic.SpecElemTy.real)) n25
  let n27 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n27 n20
  let n29 : SymTerm := SymTerm.const (112)
  let n30 : SymTerm := SymTerm.const (3)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n9 n30
  let n32 : SymTerm := SymTerm.const (15)
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n31 n32
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n29 n33
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n28 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n5 n22
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n35 n36
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n37
  let n39 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.q" (PtxSem.Symbolic.SpecElemTy.real)) n38
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n26 n39
  let n41 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n20 n40
  let n42 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.scale_softmax" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n41 n42
  let n44 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n43
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n19 n44
  let n46 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n3 n45
  let n47 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n3 n44
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n46 n47
  n48

def termNormGuard : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softcap" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n2 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n0
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.realCmp (PtxSem.Semantics.Cmp.eq)) n1 n2
  n3

/-- Guarded `SymTerm.denote` join: when `termNormGuard` evaluates to `1`, `termNormKernel` denotes `termNormSpec`. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp)
    (hguard : termNormGuard.denote I [] = some (.int 1)) :
    termNormKernel.denote I [] = termNormSpec.denote I [] :=
  denote_selp_true I [] hguard

end FA_2.flash_fwd_kernel.sm100_7e0b7a03f1.Functional.Write35_Site1883.E1

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 35 (site 1883): by rewriting` (element 2)
- Outcome: `equalBy`, CTA bits: 7, lifted cells: 0
- Kernel steps: 51, Spec steps: 11, Join steps: 4
- Replay plan: 12 obligations, 14 condRules, 5 kernel stages, 8 spec stages -/

namespace FA_2.flash_fwd_kernel.sm100_7e0b7a03f1.Functional.Write35_Site1883.E2
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidY ctaidZ tid ctaidX p_180 given_input_alibi_slopes p_441 p_176 p_96 p_100 p_104 p_192 p_204 p_196 p_200 p_184 p_224 p_232 p_248 p_240 p_464 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ p_212 : ℤ)
    (e_input_softcap : ℝ)
    (e_sz_seqlen_k : List ℤ → ℤ)
    (e_input_v : List ℤ → ℝ)
    (e_sz_G : ℤ)
    (e_input_k : List ℤ → ℝ)
    (e_input_q : List ℤ → ℝ)
    (e_input_scale_softmax : ℝ)
    (e_input_window_size_left : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_input_window_size_right : ℤ)
    (e_sz_D : ℤ)
    (e_sz_B : ℤ)
    (e_sz_Hk : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ) : Prop where
  h_e_sz_seqlen_k_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_k xs
  h_e_sz_G_nonneg : (0 : ℤ) ≤ e_sz_G
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_Hk_nonneg : (0 : ℤ) ≤ e_sz_Hk
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (128 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_180_lo : (0 : ℤ) ≤ p_180
  h_p_180_hi : p_180 < (4294967296 : ℤ)
  h_p_441_lo : (0 : ℤ) ≤ p_441
  h_p_441_hi : p_441 < (256 : ℤ)
  h_p_176_lo : (0 : ℤ) ≤ p_176
  h_p_176_hi : p_176 < (4294967296 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (4294967296 : ℤ)
  h_p_100_lo : (0 : ℤ) ≤ p_100
  h_p_100_hi : p_100 < (4294967296 : ℤ)
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (4294967296 : ℤ)
  h_p_192_lo : (0 : ℤ) ≤ p_192
  h_p_192_hi : p_192 < (4294967296 : ℤ)
  h_p_204_lo : (0 : ℤ) ≤ p_204
  h_p_204_hi : p_204 < (4294967296 : ℤ)
  h_p_196_lo : (0 : ℤ) ≤ p_196
  h_p_196_hi : p_196 < (4294967296 : ℤ)
  h_p_200_lo : (0 : ℤ) ≤ p_200
  h_p_200_hi : p_200 < (4294967296 : ℤ)
  h_p_184_lo : (0 : ℤ) ≤ p_184
  h_p_184_hi : p_184 < (4294967296 : ℤ)
  h_p_224_lo : (0 : ℤ) ≤ p_224
  h_p_224_hi : p_224 < (18446744073709551616 : ℤ)
  h_p_232_lo : (0 : ℤ) ≤ p_232
  h_p_232_hi : p_232 < (18446744073709551616 : ℤ)
  h_p_248_lo : (0 : ℤ) ≤ p_248
  h_p_248_hi : p_248 < (18446744073709551616 : ℤ)
  h_p_240_lo : (0 : ℤ) ≤ p_240
  h_p_240_hi : p_240 < (18446744073709551616 : ℤ)
  h_p_464_lo : (0 : ℤ) ≤ p_464
  h_p_464_hi : p_464 < (256 : ℤ)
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
  h_p_212_lo : (0 : ℤ) ≤ p_212
  h_p_212_hi : p_212 < (4294967296 : ℤ)
  h_guard_0 : (¬ ((toSigned .w32 (p_180)) ≤ (toSigned .w32 (((ctaidX * (128 : ℤ)) % (4294967296 : ℤ))))))
  h_inView_0 : ((0 : ℤ) ≤ ctaidY)
  h_inView_1 : (ctaidY < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [ctaidY]))
  h_inView_4 : ((0 : ℤ) ≤ ctaidZ)
  h_inView_5 : (ctaidZ < (e_sz_Hk * e_sz_G))
  h_inView_6 : ((0 : ℤ) ≤ (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_pre_0 : ((0 : ℤ) = given_input_alibi_slopes)
  h_pre_1 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))
  h_pre_2 : ((-1 : ℤ) = e_input_window_size_left)
  h_pre_3 : ((-1 : ℤ) = e_input_window_size_right)
  h_pre_4 : (p_441 = (if ((e_input_window_size_left < (0 : ℤ)) ∧ (e_input_window_size_right = (0 : ℤ))) then (1 : ℤ) else 0))
  h_pre_5 : ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) = e_sz_B)
  h_pre_6 : ((toSigned .w32 ((p_96) % (4294967296 : ℤ))) = (e_sz_Hk * e_sz_G))
  h_pre_7 : ((toSigned .w32 ((p_100) % (4294967296 : ℤ))) = e_sz_Hk)
  h_pre_8 : ((toSigned .w32 ((p_104) % (4294967296 : ℤ))) = e_sz_G)
  h_pre_9 : ((toSigned .w32 ((p_192) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_10 : ((toSigned .w32 ((p_204) % (4294967296 : ℤ))) = ((((toSigned .w32 ((p_192) % (4294967296 : ℤ))) + (31 : ℤ)) / (32 : ℤ)) * (32 : ℤ)))
  h_pre_11 : ((toSigned .w32 ((p_196) % (4294967296 : ℤ))) = ((((toSigned .w32 ((p_180) % (4294967296 : ℤ))) + (127 : ℤ)) / (128 : ℤ)) * (128 : ℤ)))
  h_pre_12 : ((toSigned .w32 ((p_200) % (4294967296 : ℤ))) = ((((toSigned .w32 ((p_184) % (4294967296 : ℤ))) + (127 : ℤ)) / (128 : ℤ)) * (128 : ℤ)))
  h_pre_13 : ((¬ (p_224 = (0 : ℤ))) → ((p_224 + (((toSigned .w32 ((p_176) % (4294967296 : ℤ))) + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ)))
  h_pre_14 : ((¬ (p_232 = (0 : ℤ))) → ((p_232 + (((toSigned .w32 ((p_176) % (4294967296 : ℤ))) + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ)))
  h_pre_15 : ((¬ (p_248 = (0 : ℤ))) → ((p_248 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ)))
  h_pre_16 : ((¬ (p_240 = (0 : ℤ))) → ((p_240 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ)))
  h_pre_17 : ((0 : ℤ) < (toSigned .w32 ((p_184) % (4294967296 : ℤ))))
  h_pre_18 : ((0 : ℤ) < (toSigned .w32 ((p_100) % (4294967296 : ℤ))))
  h_pre_19 : (p_464 ≤ (1 : ℤ))
  h_pre_20 : ((¬ (p_464 = (0 : ℤ))) → (¬ (p_224 = (0 : ℤ))))
  h_pre_21 : ((toSigned .w32 ((p_192) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_22 : ((toSigned .w32 ((p_192) % (4294967296 : ℤ))) = (128 : ℤ))
  h_pre_23 : (((toSigned .w32 ((p_192) % (4294967296 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_24 : (p_224 = (0 : ℤ))
  h_pre_25 : (p_232 = (0 : ℤ))
  h_pre_26 : (p_240 = (0 : ℤ))
  h_pre_27 : (p_248 = (0 : ℤ))
  h_pre_28 : (((toSigned .w32 ((p_184) % (4294967296 : ℤ))) % (32 : ℤ)) = (0 : ℤ))
  h_pre_29 : (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) % (128 : ℤ)) = (0 : ℤ))
  h_pre_30 : (nctaidX = ((((toSigned .w32 ((p_180) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ)))
  h_pre_31 : (nctaidY = (toSigned .w32 ((p_176) % (4294967296 : ℤ))))
  h_pre_32 : (nctaidZ = (toSigned .w32 ((p_96) % (4294967296 : ℤ))))
  h_pre_33 : (ntidX = (128 : ℤ))
  h_pre_34 : (ntidY = (1 : ℤ))
  h_pre_35 : (ntidZ = (1 : ℤ))
  h_pre_36 : ((¬ (p_224 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_224 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ)))) ∧ (((p_224 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_37 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((e_sz_seqlen_k [j_0]) ≤ (131072 : ℤ)))
  h_pre_38 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_224 = (0 : ℤ))) then ((¬ ((p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_224 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_q [j_0])))) else ((toSigned .w32 ((p_180) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0]))))
  h_pre_39 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_248 = (0 : ℤ))) then ((¬ ((p_248 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (if (¬ (p_240 = (0 : ℤ))) then ((¬ ((p_240 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_240 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_k [j_0]))) else (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) - (0 : ℤ)) = (e_sz_seqlen_k [j_0])))) else (if (¬ (p_232 = (0 : ℤ))) then ((¬ ((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_232 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (if (¬ (p_240 = (0 : ℤ))) then ((¬ ((p_240 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((((toSigned .w32 (mem_32 ((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((p_240 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_k [j_0]))) else ((((toSigned .w32 (mem_32 ((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ))))))) - (0 : ℤ)) = (e_sz_seqlen_k [j_0]))))) else (if (¬ (p_240 = (0 : ℤ))) then ((¬ ((p_240 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 ((p_184) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_240 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_k [j_0]))) else (((toSigned .w32 ((p_184) % (4294967296 : ℤ))) - (0 : ℤ)) = (e_sz_seqlen_k [j_0]))))))
  h_pre_40 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (let _p0 : Prop := ((p_224 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _r1 : ℝ := ((((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ))))))) : ℤ) : ℝ);
    let _s2 : ℤ := (p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _p3 : Prop := (_s2 < (0 : ℤ));
    let _r4 : ℝ := ((((toSigned .w32 (mem_32 (_s2)))) : ℤ) : ℝ);
    let _s5 : ℤ := ((toSigned .w32 (mem_32 (_s2))) - (toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))));
    ((¬ (p_224 = (0 : ℤ))) → ((¬ _p0) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ))))))) ∧ ((¬ _p0) ∧ ((¬ _p3) ∧ (((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s2)))) ∧ ((¬ _p3) ∧ (((toSigned .w32 (mem_32 (_s2))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ)))) ∧ ((¬ _p3) ∧ ((¬ _p0) ∧ (_s5 ≤ (toSigned .w32 ((p_180) % (4294967296 : ℤ))))))))))))))))
  h_pre_41 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (let _p0 : Prop := ((p_232 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _r1 : ℝ := ((((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ))))))) : ℤ) : ℝ);
    let _s2 : ℤ := (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _p3 : Prop := (_s2 < (0 : ℤ));
    let _s4 : ℤ := ((toSigned .w32 (mem_32 (_s2))) - (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))));
    ((¬ (p_232 = (0 : ℤ))) → ((¬ _p0) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ))))))) ∧ ((¬ _p0) ∧ ((¬ _p3) ∧ (((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s2)))) ∧ ((¬ _p3) ∧ ((¬ _p0) ∧ (_s4 ≤ (toSigned .w32 ((p_184) % (4294967296 : ℤ))))))))))))))
  h_pre_42 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (let _p0 : Prop := ((p_248 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _r1 : ℝ := ((((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ))))))) : ℤ) : ℝ);
    let _s2 : ℤ := (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _p3 : Prop := (_s2 < (0 : ℤ));
    let _p4 : Prop := ((p_232 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _s5 : ℤ := ((toSigned .w32 (mem_32 (_s2))) - (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))));
    ((¬ (p_248 = (0 : ℤ))) → ((¬ _p0) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ))))))) ∧ ((¬ _p0) ∧ (@ite _ ((¬ (p_232 = (0 : ℤ)))) (Classical.propDecidable _) ((@ite _ (_p3) (Classical.propDecidable _) (((¬ _p0) ∧ (@ite _ ((¬ (p_232 = (0 : ℤ)))) (Classical.propDecidable _) (((¬ _p3) ∧ ((¬ _p4) ∧ ((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ _s5)))) (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_184) % (4294967296 : ℤ)))))))) ((@ite _ (_p4) (Classical.propDecidable _) (((¬ _p0) ∧ (@ite _ ((¬ (p_232 = (0 : ℤ)))) (Classical.propDecidable _) (((¬ _p3) ∧ ((¬ _p4) ∧ ((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ _s5)))) (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_184) % (4294967296 : ℤ)))))))) (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ _s5)))))) (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_184) % (4294967296 : ℤ))))))))))))
  h_pre_43 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_240 = (0 : ℤ))) → ((¬ ((p_240 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_240 + (j_0 * (4 : ℤ))))))))))
  h_pre_44 : ((¬ (p_224 = (0 : ℤ))) → ((¬ ((p_224 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_224 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))))
  h_pre_45 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = ((((toSigned .w32 ((p_180) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (toSigned .w32 ((p_176) % (4294967296 : ℤ)))) else (nctaidZ = (toSigned .w32 ((p_96) % (4294967296 : ℤ)))))))
  h_pre_46 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (128 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_47 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_224 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (((p_224 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))
  h_pre_48 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_248 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_248 + (j_0 * (4 : ℤ)))) ∧ (((p_248 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_240 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_240 + (j_0 * (4 : ℤ)))) ∧ (((p_240 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))) else (if (¬ (p_232 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (((p_232 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_240 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_240 + (j_0 * (4 : ℤ)))) ∧ (((p_240 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))) else ((¬ (p_240 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_240 + (j_0 * (4 : ℤ)))) ∧ (((p_240 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_49 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (let _s0 : ℤ := ((p_224 + (j_0 * (4 : ℤ))) + (4 : ℤ));
    let _p1 : Prop := ((p_224 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _r2 : ℝ := ((((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ))))))) : ℤ) : ℝ);
    let _s3 : ℤ := (p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _s4 : ℤ := (_s3 + (4 : ℤ));
    let _s5 : ℤ := (p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _p6 : Prop := (_s5 < (0 : ℤ));
    let _r7 : ℝ := ((((toSigned .w32 (mem_32 (_s5)))) : ℤ) : ℝ);
    let _p8 : Prop := (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ)))));
    let _p9 : Prop := (¬ ((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5)))));
    ((¬ (p_224 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))) ((@ite _ (_p6) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))) ((¬ _p9 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))))))))) ((¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))) ((@ite _ (_p6) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))) ((¬ _p9 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))))))))))))))))))
  h_pre_50 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (let _s0 : ℤ := ((p_232 + (j_0 * (4 : ℤ))) + (4 : ℤ));
    let _p1 : Prop := ((p_232 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _r2 : ℝ := ((((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ))))))) : ℤ) : ℝ);
    let _s3 : ℤ := (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _s4 : ℤ := (_s3 + (4 : ℤ));
    let _s5 : ℤ := (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _p6 : Prop := (_s5 < (0 : ℤ));
    let _p7 : Prop := (¬ ((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5)))));
    ((¬ (p_232 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))) ((@ite _ (_p6) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))) ((¬ _p7 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))))) ((¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))) ((@ite _ (_p6) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))) ((¬ _p7 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))))))))))))))
  h_pre_51 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_248 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_248 + (j_0 * (4 : ℤ)))) ∧ (((p_248 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (if ((p_248 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (¬ ((p_248 + (j_0 * (4 : ℤ))) < (0 : ℤ)) → (¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_248 + (j_0 * (4 : ℤ)))) ∧ (((p_248 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_232 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (((p_232 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))) else (¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_248 + (j_0 * (4 : ℤ)))) ∧ (((p_248 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_232 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (((p_232 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))))))
  h_pre_52 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_240 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_240 + (j_0 * (4 : ℤ)))) ∧ (((p_240 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidY ctaidZ tid ctaidX p_180 given_input_alibi_slopes p_441 p_176 p_96 p_100 p_104 p_192 p_204 p_196 p_200 p_184 p_224 p_232 p_248 p_240 p_464 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ p_212 : ℤ}
  {e_input_softcap : ℝ}
  {e_sz_seqlen_k : List ℤ → ℤ}
  {e_input_v : List ℤ → ℝ}
  {e_sz_G : ℤ}
  {e_input_k : List ℤ → ℝ}
  {e_input_q : List ℤ → ℝ}
  {e_input_scale_softmax : ℝ}
  {e_input_window_size_left : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_input_window_size_right : ℤ}
  {e_sz_D : ℤ}
  {e_sz_B : ℤ}
  {e_sz_Hk : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  (H : CertHyps ctaidY ctaidZ tid ctaidX p_180 given_input_alibi_slopes p_441 p_176 p_96 p_100 p_104 p_192 p_204 p_196 p_200 p_184 p_224 p_232 p_248 p_240 p_464 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ p_212 e_input_softcap e_sz_seqlen_k e_input_v e_sz_G e_input_k e_input_q e_input_scale_softmax e_input_window_size_left e_sz_seqlen_q e_input_window_size_right e_sz_D e_sz_B e_sz_Hk mem_32 memReal_32)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_6 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) :
    ((((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < e_sz_D) :
    ((((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (112 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_9 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_10 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer of the launch the case fixes, its value" [the value the bounds of the parameters give, Int.le_antisymm (lo ≤ x ≤ hi, lo = hi)] -/
private lemma obl_rule_11 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (e_sz_D = (128 : ℤ)) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_12 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (((0 : ℤ) ≤ (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_13 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_14 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : ¬ (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_15 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : ¬ (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ))) := by
  recon_cert_int

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_16 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) :
    (((0 : ℤ) ≤ (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_17 :
    ((((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_stage_normal

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_6 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) :
    ((((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ))) := by
  recon_rule_step [obl_rule_7 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < e_sz_D) :
    ((((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (112 : ℤ))) := by
  recon_rule_step [obl_rule_8 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < e_sz_D) :
    ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (112 : ℤ))), ctaidZ, j_1]) = (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_9 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ))) := by
  recon_rule_step [obl_rule_10 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "an integer of the launch the case fixes, its value" [the value the bounds of the parameters give, Int.le_antisymm (lo ≤ x ≤ hi, lo = hi)] -/
private lemma rule_step_6 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (e_sz_D = (128 : ℤ)) := by
  recon_rule_step [obl_rule_11 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_7 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_12 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_8 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ))) := by
  recon_rule_step [obl_rule_13 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_9 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ))), ctaidZ, j_1]) = (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : ¬ (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_14 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_11 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : ¬ (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ))) := by
  recon_rule_step [obl_rule_15 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_12 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) :
    ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_13 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) :
    ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_16 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

set_option maxHeartbeats 800000 in
/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ)) % (18446744073709551616 : ℤ))]))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ)) % (18446744073709551616 : ℤ))])))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H]

set_option maxHeartbeats 800000 in
/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) := by
  recon_apply_rules [rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H, rule_step_8 H, rule_step_9 H, rule_step_10 H, rule_step_11 H]

set_option maxHeartbeats 800000 in
/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ)) % (18446744073709551616 : ℤ))]))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ)) % (18446744073709551616 : ℤ))])))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans (stage_k_4 H))))

set_option maxHeartbeats 800000 in
/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Spec stage 0: `specPrep` -/
private lemma stage_s_0 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) + (2 : ℤ)) % (18446744073709551616 : ℤ))]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (Real.exp ((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else ((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (Real.exp ((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else ((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) + (2 : ℤ)) % (18446744073709551616 : ℤ))]))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Spec stage 1: `spec.initNorm` -/
private lemma stage_s_1 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (Real.exp ((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else ((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (Real.exp ((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else ((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) + (2 : ℤ)) % (18446744073709551616 : ℤ))]))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_stage_init_norm

set_option maxHeartbeats 800000 in
/-- Spec stage 2: `spec.decide` -/
private lemma stage_s_2 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Spec stage 3: `norm.r0.a.rules_cf` -/
private lemma stage_s_3 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_apply_rules [rule_step_12 H]

set_option maxHeartbeats 800000 in
/-- Spec stage 4: `norm.r0.a.normal_cf` -/
private lemma stage_s_4 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Spec stage 5: `norm.r0.a.rules0` -/
private lemma stage_s_5 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_apply_rules [rule_step_12 H, rule_step_13 H]

set_option maxHeartbeats 800000 in
/-- Spec stage 6: `norm.r0.a.normal0` -/
private lemma stage_s_6 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Spec stage 7: `align` -/
private lemma stage_s_7 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_apply_align [obl_align_17 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((70 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) + (2 : ℤ)) % (18446744073709551616 : ℤ))]))) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans ((stage_s_5 H).trans ((stage_s_6 H).trans (stage_s_7 H)))))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ)) % (18446744073709551616 : ℤ))]))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (70 : ℤ)) % (18446744073709551616 : ℤ))])))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) + (2 : ℤ)) % (18446744073709551616 : ℤ))]))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softcap" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n2 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n0
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.realCmp (PtxSem.Semantics.Cmp.eq)) n1 n2
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n0
  let n6 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.seqlen_k" (PtxSem.Symbolic.SpecElemTy.nat)) n5
  let n7 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n8 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n9 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.G" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n8 n9
  let n11 : SymTerm := SymTerm.const (70)
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n13 : SymTerm := SymTerm.const (7)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n12 n13
  let n15 : SymTerm := SymTerm.const (8)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n11 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n17 n0
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n7 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n20
  let n22 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.v" (PtxSem.Symbolic.SpecElemTy.real)) n21
  let n23 : SymTerm := SymTerm.const (128)
  let n24 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 1)
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n7 n0
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n24 n26
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n27
  let n29 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.k" (PtxSem.Symbolic.SpecElemTy.real)) n28
  let n30 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n30 n23
  let n32 : SymTerm := SymTerm.const (112)
  let n33 : SymTerm := SymTerm.const (3)
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n12 n33
  let n35 : SymTerm := SymTerm.const (15)
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n34 n35
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n32 n36
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n31 n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n8 n25
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n38 n39
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n40
  let n42 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.q" (PtxSem.Symbolic.SpecElemTy.real)) n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n29 n42
  let n44 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n23 n43
  let n45 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.scale_softmax" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n44 n45
  let n47 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n46
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n22 n47
  let n49 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n6 n48
  let n50 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n6 n47
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n49 n50
  let n52 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n6 n22
  let n53 : SymTerm := SymTerm.const (1)
  let n54 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n53
  let n55 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n6 n54
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n52 n55
  let n57 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n3 n51 n56
  n57

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n0
  let n3 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.seqlen_k" (PtxSem.Symbolic.SpecElemTy.nat)) n2
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n5 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n6 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.G" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n5 n6
  let n8 : SymTerm := SymTerm.const (70)
  let n9 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n10 : SymTerm := SymTerm.const (7)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n9 n10
  let n12 : SymTerm := SymTerm.const (8)
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n11 n12
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n8 n13
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n14 n0
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n7 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n17
  let n19 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.v" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n20 : SymTerm := SymTerm.const (128)
  let n21 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 1)
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n0
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n7 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n21 n23
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.k" (PtxSem.Symbolic.SpecElemTy.real)) n25
  let n27 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n27 n20
  let n29 : SymTerm := SymTerm.const (112)
  let n30 : SymTerm := SymTerm.const (3)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n9 n30
  let n32 : SymTerm := SymTerm.const (15)
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n31 n32
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n29 n33
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n28 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n5 n22
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n35 n36
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n37
  let n39 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.q" (PtxSem.Symbolic.SpecElemTy.real)) n38
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n26 n39
  let n41 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n20 n40
  let n42 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.scale_softmax" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n41 n42
  let n44 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n43
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n19 n44
  let n46 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n3 n45
  let n47 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n3 n44
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n46 n47
  n48

def termNormGuard : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softcap" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n2 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n0
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.realCmp (PtxSem.Semantics.Cmp.eq)) n1 n2
  n3

/-- Guarded `SymTerm.denote` join: when `termNormGuard` evaluates to `1`, `termNormKernel` denotes `termNormSpec`. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp)
    (hguard : termNormGuard.denote I [] = some (.int 1)) :
    termNormKernel.denote I [] = termNormSpec.denote I [] :=
  denote_selp_true I [] hguard

end FA_2.flash_fwd_kernel.sm100_7e0b7a03f1.Functional.Write35_Site1883.E2

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 35 (site 1883): by rewriting` (element 3)
- Outcome: `equalBy`, CTA bits: 7, lifted cells: 0
- Kernel steps: 51, Spec steps: 11, Join steps: 4
- Replay plan: 12 obligations, 14 condRules, 5 kernel stages, 8 spec stages -/

namespace FA_2.flash_fwd_kernel.sm100_7e0b7a03f1.Functional.Write35_Site1883.E3
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidY ctaidZ tid ctaidX p_180 given_input_alibi_slopes p_441 p_176 p_96 p_100 p_104 p_192 p_204 p_196 p_200 p_184 p_224 p_232 p_248 p_240 p_464 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ p_212 : ℤ)
    (e_input_softcap : ℝ)
    (e_sz_seqlen_k : List ℤ → ℤ)
    (e_input_v : List ℤ → ℝ)
    (e_sz_G : ℤ)
    (e_input_k : List ℤ → ℝ)
    (e_input_q : List ℤ → ℝ)
    (e_input_scale_softmax : ℝ)
    (e_input_window_size_left : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ)
    (e_input_window_size_right : ℤ)
    (e_sz_D : ℤ)
    (e_sz_B : ℤ)
    (e_sz_Hk : ℤ)
    (mem_32 : ℤ → ℤ) (memReal_32 : ℤ → ℝ) : Prop where
  h_e_sz_seqlen_k_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_k xs
  h_e_sz_G_nonneg : (0 : ℤ) ≤ e_sz_G
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  h_e_sz_D_nonneg : (0 : ℤ) ≤ e_sz_D
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_Hk_nonneg : (0 : ℤ) ≤ e_sz_Hk
  h_mem_32_range : ∀ a, (0 : ℤ) ≤ mem_32 a ∧ mem_32 a < (4294967296 : ℤ)
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (128 : ℤ)
  htid_lt_ntidX : tid < ntidX
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_p_180_lo : (0 : ℤ) ≤ p_180
  h_p_180_hi : p_180 < (4294967296 : ℤ)
  h_p_441_lo : (0 : ℤ) ≤ p_441
  h_p_441_hi : p_441 < (256 : ℤ)
  h_p_176_lo : (0 : ℤ) ≤ p_176
  h_p_176_hi : p_176 < (4294967296 : ℤ)
  h_p_96_lo : (0 : ℤ) ≤ p_96
  h_p_96_hi : p_96 < (4294967296 : ℤ)
  h_p_100_lo : (0 : ℤ) ≤ p_100
  h_p_100_hi : p_100 < (4294967296 : ℤ)
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (4294967296 : ℤ)
  h_p_192_lo : (0 : ℤ) ≤ p_192
  h_p_192_hi : p_192 < (4294967296 : ℤ)
  h_p_204_lo : (0 : ℤ) ≤ p_204
  h_p_204_hi : p_204 < (4294967296 : ℤ)
  h_p_196_lo : (0 : ℤ) ≤ p_196
  h_p_196_hi : p_196 < (4294967296 : ℤ)
  h_p_200_lo : (0 : ℤ) ≤ p_200
  h_p_200_hi : p_200 < (4294967296 : ℤ)
  h_p_184_lo : (0 : ℤ) ≤ p_184
  h_p_184_hi : p_184 < (4294967296 : ℤ)
  h_p_224_lo : (0 : ℤ) ≤ p_224
  h_p_224_hi : p_224 < (18446744073709551616 : ℤ)
  h_p_232_lo : (0 : ℤ) ≤ p_232
  h_p_232_hi : p_232 < (18446744073709551616 : ℤ)
  h_p_248_lo : (0 : ℤ) ≤ p_248
  h_p_248_hi : p_248 < (18446744073709551616 : ℤ)
  h_p_240_lo : (0 : ℤ) ≤ p_240
  h_p_240_hi : p_240 < (18446744073709551616 : ℤ)
  h_p_464_lo : (0 : ℤ) ≤ p_464
  h_p_464_hi : p_464 < (256 : ℤ)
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
  h_p_212_lo : (0 : ℤ) ≤ p_212
  h_p_212_hi : p_212 < (4294967296 : ℤ)
  h_guard_0 : (¬ ((toSigned .w32 (p_180)) ≤ (toSigned .w32 (((ctaidX * (128 : ℤ)) % (4294967296 : ℤ))))))
  h_inView_0 : ((0 : ℤ) ≤ ctaidY)
  h_inView_1 : (ctaidY < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [ctaidY]))
  h_inView_4 : ((0 : ℤ) ≤ ctaidZ)
  h_inView_5 : (ctaidZ < (e_sz_Hk * e_sz_G))
  h_inView_6 : ((0 : ℤ) ≤ (((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_7 : ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_D)
  h_pre_0 : ((0 : ℤ) = given_input_alibi_slopes)
  h_pre_1 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))
  h_pre_2 : ((-1 : ℤ) = e_input_window_size_left)
  h_pre_3 : ((-1 : ℤ) = e_input_window_size_right)
  h_pre_4 : (p_441 = (if ((e_input_window_size_left < (0 : ℤ)) ∧ (e_input_window_size_right = (0 : ℤ))) then (1 : ℤ) else 0))
  h_pre_5 : ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) = e_sz_B)
  h_pre_6 : ((toSigned .w32 ((p_96) % (4294967296 : ℤ))) = (e_sz_Hk * e_sz_G))
  h_pre_7 : ((toSigned .w32 ((p_100) % (4294967296 : ℤ))) = e_sz_Hk)
  h_pre_8 : ((toSigned .w32 ((p_104) % (4294967296 : ℤ))) = e_sz_G)
  h_pre_9 : ((toSigned .w32 ((p_192) % (4294967296 : ℤ))) = e_sz_D)
  h_pre_10 : ((toSigned .w32 ((p_204) % (4294967296 : ℤ))) = ((((toSigned .w32 ((p_192) % (4294967296 : ℤ))) + (31 : ℤ)) / (32 : ℤ)) * (32 : ℤ)))
  h_pre_11 : ((toSigned .w32 ((p_196) % (4294967296 : ℤ))) = ((((toSigned .w32 ((p_180) % (4294967296 : ℤ))) + (127 : ℤ)) / (128 : ℤ)) * (128 : ℤ)))
  h_pre_12 : ((toSigned .w32 ((p_200) % (4294967296 : ℤ))) = ((((toSigned .w32 ((p_184) % (4294967296 : ℤ))) + (127 : ℤ)) / (128 : ℤ)) * (128 : ℤ)))
  h_pre_13 : ((¬ (p_224 = (0 : ℤ))) → ((p_224 + (((toSigned .w32 ((p_176) % (4294967296 : ℤ))) + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ)))
  h_pre_14 : ((¬ (p_232 = (0 : ℤ))) → ((p_232 + (((toSigned .w32 ((p_176) % (4294967296 : ℤ))) + (1 : ℤ)) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ)))
  h_pre_15 : ((¬ (p_248 = (0 : ℤ))) → ((p_248 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ)))
  h_pre_16 : ((¬ (p_240 = (0 : ℤ))) → ((p_240 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ))) ≤ (18446744073709551616 : ℤ)))
  h_pre_17 : ((0 : ℤ) < (toSigned .w32 ((p_184) % (4294967296 : ℤ))))
  h_pre_18 : ((0 : ℤ) < (toSigned .w32 ((p_100) % (4294967296 : ℤ))))
  h_pre_19 : (p_464 ≤ (1 : ℤ))
  h_pre_20 : ((¬ (p_464 = (0 : ℤ))) → (¬ (p_224 = (0 : ℤ))))
  h_pre_21 : ((toSigned .w32 ((p_192) % (4294967296 : ℤ))) ≤ (128 : ℤ))
  h_pre_22 : ((toSigned .w32 ((p_192) % (4294967296 : ℤ))) = (128 : ℤ))
  h_pre_23 : (((toSigned .w32 ((p_192) % (4294967296 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_24 : (p_224 = (0 : ℤ))
  h_pre_25 : (p_232 = (0 : ℤ))
  h_pre_26 : (p_240 = (0 : ℤ))
  h_pre_27 : (p_248 = (0 : ℤ))
  h_pre_28 : (((toSigned .w32 ((p_184) % (4294967296 : ℤ))) % (32 : ℤ)) = (0 : ℤ))
  h_pre_29 : (((toSigned .w32 ((p_180) % (4294967296 : ℤ))) % (128 : ℤ)) = (0 : ℤ))
  h_pre_30 : (nctaidX = ((((toSigned .w32 ((p_180) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ)))
  h_pre_31 : (nctaidY = (toSigned .w32 ((p_176) % (4294967296 : ℤ))))
  h_pre_32 : (nctaidZ = (toSigned .w32 ((p_96) % (4294967296 : ℤ))))
  h_pre_33 : (ntidX = (128 : ℤ))
  h_pre_34 : (ntidY = (1 : ℤ))
  h_pre_35 : (ntidZ = (1 : ℤ))
  h_pre_36 : ((¬ (p_224 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_224 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ)))) ∧ (((p_224 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))
  h_pre_37 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((e_sz_seqlen_k [j_0]) ≤ (131072 : ℤ)))
  h_pre_38 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_224 = (0 : ℤ))) then ((¬ ((p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_224 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_q [j_0])))) else ((toSigned .w32 ((p_180) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0]))))
  h_pre_39 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_248 = (0 : ℤ))) then ((¬ ((p_248 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (if (¬ (p_240 = (0 : ℤ))) then ((¬ ((p_240 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_240 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_k [j_0]))) else (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) - (0 : ℤ)) = (e_sz_seqlen_k [j_0])))) else (if (¬ (p_232 = (0 : ℤ))) then ((¬ ((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) < (0 : ℤ))) ∧ ((¬ ((p_232 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (if (¬ (p_240 = (0 : ℤ))) then ((¬ ((p_240 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((((toSigned .w32 (mem_32 ((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ))))))) - (toSigned .w32 (mem_32 ((p_240 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_k [j_0]))) else ((((toSigned .w32 (mem_32 ((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))))) - (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ))))))) - (0 : ℤ)) = (e_sz_seqlen_k [j_0]))))) else (if (¬ (p_240 = (0 : ℤ))) then ((¬ ((p_240 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ (((toSigned .w32 ((p_184) % (4294967296 : ℤ))) - (toSigned .w32 (mem_32 ((p_240 + (j_0 * (4 : ℤ))))))) = (e_sz_seqlen_k [j_0]))) else (((toSigned .w32 ((p_184) % (4294967296 : ℤ))) - (0 : ℤ)) = (e_sz_seqlen_k [j_0]))))))
  h_pre_40 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (let _p0 : Prop := ((p_224 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _r1 : ℝ := ((((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ))))))) : ℤ) : ℝ);
    let _s2 : ℤ := (p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _p3 : Prop := (_s2 < (0 : ℤ));
    let _r4 : ℝ := ((((toSigned .w32 (mem_32 (_s2)))) : ℤ) : ℝ);
    let _s5 : ℤ := ((toSigned .w32 (mem_32 (_s2))) - (toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))));
    ((¬ (p_224 = (0 : ℤ))) → ((¬ _p0) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ))))))) ∧ ((¬ _p0) ∧ ((¬ _p3) ∧ (((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s2)))) ∧ ((¬ _p3) ∧ (((toSigned .w32 (mem_32 (_s2))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ)))) ∧ ((¬ _p3) ∧ ((¬ _p0) ∧ (_s5 ≤ (toSigned .w32 ((p_180) % (4294967296 : ℤ))))))))))))))))
  h_pre_41 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (let _p0 : Prop := ((p_232 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _r1 : ℝ := ((((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ))))))) : ℤ) : ℝ);
    let _s2 : ℤ := (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _p3 : Prop := (_s2 < (0 : ℤ));
    let _s4 : ℤ := ((toSigned .w32 (mem_32 (_s2))) - (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))));
    ((¬ (p_232 = (0 : ℤ))) → ((¬ _p0) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ))))))) ∧ ((¬ _p0) ∧ ((¬ _p3) ∧ (((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s2)))) ∧ ((¬ _p3) ∧ ((¬ _p0) ∧ (_s4 ≤ (toSigned .w32 ((p_184) % (4294967296 : ℤ))))))))))))))
  h_pre_42 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (let _p0 : Prop := ((p_248 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _r1 : ℝ := ((((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ))))))) : ℤ) : ℝ);
    let _s2 : ℤ := (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _p3 : Prop := (_s2 < (0 : ℤ));
    let _p4 : Prop := ((p_232 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _s5 : ℤ := ((toSigned .w32 (mem_32 (_s2))) - (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))));
    ((¬ (p_248 = (0 : ℤ))) → ((¬ _p0) ∧ (((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ))))))) ∧ ((¬ _p0) ∧ (@ite _ ((¬ (p_232 = (0 : ℤ)))) (Classical.propDecidable _) ((@ite _ (_p3) (Classical.propDecidable _) (((¬ _p0) ∧ (@ite _ ((¬ (p_232 = (0 : ℤ)))) (Classical.propDecidable _) (((¬ _p3) ∧ ((¬ _p4) ∧ ((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ _s5)))) (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_184) % (4294967296 : ℤ)))))))) ((@ite _ (_p4) (Classical.propDecidable _) (((¬ _p0) ∧ (@ite _ ((¬ (p_232 = (0 : ℤ)))) (Classical.propDecidable _) (((¬ _p3) ∧ ((¬ _p4) ∧ ((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ _s5)))) (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_184) % (4294967296 : ℤ)))))))) (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ _s5)))))) (((toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_184) % (4294967296 : ℤ))))))))))))
  h_pre_43 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_240 = (0 : ℤ))) → ((¬ ((p_240 + (j_0 * (4 : ℤ))) < (0 : ℤ))) ∧ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_240 + (j_0 * (4 : ℤ))))))))))
  h_pre_44 : ((¬ (p_224 = (0 : ℤ))) → ((¬ ((p_224 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ))) < (0 : ℤ))) ∧ ((toSigned .w32 (mem_32 ((p_224 + ((toSigned .w32 ((p_176) % (4294967296 : ℤ))) * (4 : ℤ)))))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))))
  h_pre_45 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = ((((toSigned .w32 ((p_180) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (toSigned .w32 ((p_176) % (4294967296 : ℤ)))) else (nctaidZ = (toSigned .w32 ((p_96) % (4294967296 : ℤ)))))))
  h_pre_46 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (128 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_47 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_224 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (((p_224 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))))
  h_pre_48 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (if (¬ (p_248 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_248 + (j_0 * (4 : ℤ)))) ∧ (((p_248 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_240 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_240 + (j_0 * (4 : ℤ)))) ∧ (((p_240 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))))) else (if (¬ (p_232 = (0 : ℤ))) then ((((0 : ℤ) ≤ (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (((p_232 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_240 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_240 + (j_0 * (4 : ℤ)))) ∧ (((p_240 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))) else ((¬ (p_240 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_240 + (j_0 * (4 : ℤ)))) ∧ (((p_240 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))
  h_pre_49 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (let _s0 : ℤ := ((p_224 + (j_0 * (4 : ℤ))) + (4 : ℤ));
    let _p1 : Prop := ((p_224 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _r2 : ℝ := ((((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ))))))) : ℤ) : ℝ);
    let _s3 : ℤ := (p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _s4 : ℤ := (_s3 + (4 : ℤ));
    let _s5 : ℤ := (p_224 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _p6 : Prop := (_s5 < (0 : ℤ));
    let _r7 : ℝ := ((((toSigned .w32 (mem_32 (_s5)))) : ℤ) : ℝ);
    let _p8 : Prop := (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ)))));
    let _p9 : Prop := (¬ ((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5)))));
    ((¬ (p_224 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))) ((@ite _ (_p6) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))) ((¬ _p9 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))))))))) ((¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))) ((@ite _ (_p6) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_224 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))) ((¬ _p9 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p6) (Classical.propDecidable _) ((¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 (_s5))) ≤ (toSigned .w32 ((p_212) % (4294967296 : ℤ))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))) ((¬ _p8 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_224 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))))))))))))))))))
  h_pre_50 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), (let _s0 : ℤ := ((p_232 + (j_0 * (4 : ℤ))) + (4 : ℤ));
    let _p1 : Prop := ((p_232 + (j_0 * (4 : ℤ))) < (0 : ℤ));
    let _r2 : ℝ := ((((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ))))))) : ℤ) : ℝ);
    let _s3 : ℤ := (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _s4 : ℤ := (_s3 + (4 : ℤ));
    let _s5 : ℤ := (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)));
    let _p6 : Prop := (_s5 < (0 : ℤ));
    let _p7 : Prop := (¬ ((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5)))));
    ((¬ (p_232 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))) ((@ite _ (_p6) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))) ((¬ _p7 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))))))))) ((¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))) ∧ ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (@ite _ (_p1) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))) ((@ite _ (_p6) (Classical.propDecidable _) ((¬ _p1 → (¬ _p6 → (¬ (¬ ((toSigned .w32 (mem_32 ((p_232 + (j_0 * (4 : ℤ)))))) ≤ (toSigned .w32 (mem_32 (_s5))))) → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ)))))))) ((¬ _p7 → ((((0 : ℤ) ≤ _s3) ∧ (_s4 ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (_s0 ≤ (18446744073709551616 : ℤ))))))))))))))))))
  h_pre_51 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_248 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_248 + (j_0 * (4 : ℤ)))) ∧ (((p_248 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (if ((p_248 + (j_0 * (4 : ℤ))) < (0 : ℤ)) then (¬ ((p_248 + (j_0 * (4 : ℤ))) < (0 : ℤ)) → (¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_248 + (j_0 * (4 : ℤ)))) ∧ (((p_248 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_232 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (((p_232 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))) else (¬ (¬ ((0 : ℤ) ≤ (toSigned .w32 (mem_32 ((p_248 + (j_0 * (4 : ℤ)))))))) → ((((0 : ℤ) ≤ (p_248 + (j_0 * (4 : ℤ)))) ∧ (((p_248 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ ((¬ (p_232 = (0 : ℤ))) → ((((0 : ℤ) ≤ (p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ)))) ∧ (((p_232 + ((j_0 + (1 : ℤ)) * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ))) ∧ (((0 : ℤ) ≤ (p_232 + (j_0 * (4 : ℤ)))) ∧ (((p_232 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))))))))
  h_pre_52 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((¬ (p_240 = (0 : ℤ))) → (((0 : ℤ) ≤ (p_240 + (j_0 * (4 : ℤ)))) ∧ (((p_240 + (j_0 * (4 : ℤ))) + (4 : ℤ)) ≤ (18446744073709551616 : ℤ)))))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidY ctaidZ tid ctaidX p_180 given_input_alibi_slopes p_441 p_176 p_96 p_100 p_104 p_192 p_204 p_196 p_200 p_184 p_224 p_232 p_248 p_240 p_464 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ p_212 : ℤ}
  {e_input_softcap : ℝ}
  {e_sz_seqlen_k : List ℤ → ℤ}
  {e_input_v : List ℤ → ℝ}
  {e_sz_G : ℤ}
  {e_input_k : List ℤ → ℝ}
  {e_input_q : List ℤ → ℝ}
  {e_input_scale_softmax : ℝ}
  {e_input_window_size_left : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  {e_input_window_size_right : ℤ}
  {e_sz_D : ℤ}
  {e_sz_B : ℤ}
  {e_sz_Hk : ℤ}
  {mem_32 : ℤ → ℤ} {memReal_32 : ℤ → ℝ}
  (H : CertHyps ctaidY ctaidZ tid ctaidX p_180 given_input_alibi_slopes p_441 p_176 p_96 p_100 p_104 p_192 p_204 p_196 p_200 p_184 p_224 p_232 p_248 p_240 p_464 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ p_212 e_input_softcap e_sz_seqlen_k e_input_v e_sz_G e_input_k e_input_q e_input_scale_softmax e_input_window_size_left e_sz_seqlen_q e_input_window_size_right e_sz_D e_sz_B e_sz_Hk mem_32 memReal_32)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_6 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) :
    ((((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < e_sz_D) :
    ((((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (112 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_9 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_10 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer of the launch the case fixes, its value" [the value the bounds of the parameters give, Int.le_antisymm (lo ≤ x ≤ hi, lo = hi)] -/
private lemma obl_rule_11 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (e_sz_D = (128 : ℤ)) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_12 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (((0 : ℤ) ≤ (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_13 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_14 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : ¬ (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_15 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : ¬ (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ))) := by
  recon_cert_int

/-- Rule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_16 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) :
    (((0 : ℤ) ≤ (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_17 :
    ((((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_stage_normal

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_6 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) :
    ((((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ))) := by
  recon_rule_step [obl_rule_7 H j_0 h_j_0_lo h_j_0_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_2 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < e_sz_D) :
    ((((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (112 : ℤ))) := by
  recon_rule_step [obl_rule_8 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < e_sz_D) :
    ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (112 : ℤ))), ctaidZ, j_1]) = (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_9 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ))) := by
  recon_rule_step [obl_rule_10 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "an integer of the launch the case fixes, its value" [the value the bounds of the parameters give, Int.le_antisymm (lo ≤ x ≤ hi, lo = hi)] -/
private lemma rule_step_6 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (e_sz_D = (128 : ℤ)) := by
  recon_rule_step [obl_rule_11 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_7 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_12 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_8 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ))) := by
  recon_rule_step [obl_rule_13 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi hg_0]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_9 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) (hg_0 : (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + ((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ))), ctaidZ, j_1]) = (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_10 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : ¬ (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    (((((tid) % (8 : ℤ)) * (8 : ℤ)) % (18446744073709551616 : ℤ)) = (((tid) % (8 : ℤ)) * (8 : ℤ))) := by
  recon_rule_step [obl_rule_14 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_11 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (hg_0 : ¬ (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ))) :
    ((((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ)) = ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ))) := by
  recon_rule_step [obl_rule_15 H j_0 h_j_0_lo h_j_0_hi hg_0]

/-- CondRule (spec): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_12 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) :
    ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) = (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ))])) := by
  recon_rule_step

/-- CondRule (spec): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_13 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (e_sz_seqlen_k [ctaidY])) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < (128 : ℤ)) :
    ((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_16 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

set_option maxHeartbeats 800000 in
/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ)) % (18446744073709551616 : ℤ))]))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ)) % (18446744073709551616 : ℤ))])))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H]

set_option maxHeartbeats 800000 in
/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) := by
  recon_apply_rules [rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H, rule_step_8 H, rule_step_9 H, rule_step_10 H, rule_step_11 H]

set_option maxHeartbeats 800000 in
/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ)) % (18446744073709551616 : ℤ))]))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ)) % (18446744073709551616 : ℤ))])))) =
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans (stage_k_4 H))))

set_option maxHeartbeats 800000 in
/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) else ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))])) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((((1 : ℤ)) : ℤ) : ℝ)))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Spec stage 0: `specPrep` -/
private lemma stage_s_0 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ))]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (Real.exp ((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else ((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (Real.exp ((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else ((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ))]))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Spec stage 1: `spec.initNorm` -/
private lemma stage_s_1 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (Real.exp ((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else ((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (Real.exp ((if ((SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else ((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ))]))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_stage_init_norm

set_option maxHeartbeats 800000 in
/-- Spec stage 2: `spec.decide` -/
private lemma stage_s_2 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Spec stage 3: `norm.r0.a.rules_cf` -/
private lemma stage_s_3 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_apply_rules [rule_step_12 H]

set_option maxHeartbeats 800000 in
/-- Spec stage 4: `norm.r0.a.normal_cf` -/
private lemma stage_s_4 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Spec stage 5: `norm.r0.a.rules0` -/
private lemma stage_s_5 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_apply_rules [rule_step_12 H, rule_step_13 H]

set_option maxHeartbeats 800000 in
/-- Spec stage 6: `norm.r0.a.normal0` -/
private lemma stage_s_6 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_stage_normal

set_option maxHeartbeats 800000 in
/-- Spec stage 7: `align` -/
private lemma stage_s_7 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) := by
  recon_apply_align [obl_align_17 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), ((e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((71 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) % (18446744073709551616 : ℤ))]) * (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) / (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1]) * (e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidZ, j_1]))) * e_input_scale_softmax))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ))]))) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans ((stage_s_5 H).trans ((stage_s_6 H).trans (stage_s_7 H)))))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (if (e_input_softcap = ((((0 : ℤ)) : ℤ) : ℝ)) then (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((ctaidX * (128 : ℤ)) + (((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ))), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ)) % (18446744073709551616 : ℤ))]))) else (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (Real.exp ((((((0 : ℤ)) : ℤ) : ℝ) - ((((0 : ℤ)) : ℤ) : ℝ)))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), (((((tid) % (8 : ℤ)) * (8 : ℤ)) + (71 : ℤ)) % (18446744073709551616 : ℤ))])))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_0)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_0 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_1]) * (e_input_k [ctaidY, j_0, (ctaidZ / e_sz_G), j_1])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))) / (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((e_sz_seqlen_k [ctaidY])), (if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then ((((0 : ℤ)) : ℤ) : ℝ) else (extExp ((if ((if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))) = (⊥ : ExtReal ℝ)) then (SymValue.ofReal (((((0 : ℤ)) : ℤ) : ℝ))) else (if (¬ (((e_input_window_size_left < (0 : ℤ)) ∨ ((((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) - e_input_window_size_left) ≤ j_1)) ∧ ((e_input_window_size_right < (0 : ℤ)) ∨ (j_1 ≤ (((((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)) + (e_sz_seqlen_k [ctaidY])) - (e_sz_seqlen_q [ctaidY])) + e_input_window_size_right))))) then (⊥ : ExtReal ℝ) else (SymValue.ofReal (((e_input_scale_softmax * (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) (e_sz_D), ((e_input_q [ctaidY, ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((((tid) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) + (112 : ℤ)) % (18446744073709551616 : ℤ)), ctaidZ, j_2]) * (e_input_k [ctaidY, j_1, (ctaidZ / e_sz_G), j_2])))) - ((((0 : ℤ)) : ℤ) : ℝ))))))))))) * (e_input_v [ctaidY, j_0, (ctaidZ / e_sz_G), ((((68 : ℤ) + (((tid) % (8 : ℤ)) * (8 : ℤ))) + (3 : ℤ)) % (18446744073709551616 : ℤ))]))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softcap" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n2 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n0
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.realCmp (PtxSem.Semantics.Cmp.eq)) n1 n2
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n0
  let n6 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.seqlen_k" (PtxSem.Symbolic.SpecElemTy.nat)) n5
  let n7 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n8 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n9 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.G" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n8 n9
  let n11 : SymTerm := SymTerm.const (71)
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n13 : SymTerm := SymTerm.const (7)
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n12 n13
  let n15 : SymTerm := SymTerm.const (8)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n11 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n17 n0
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n7 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n20
  let n22 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.v" (PtxSem.Symbolic.SpecElemTy.real)) n21
  let n23 : SymTerm := SymTerm.const (128)
  let n24 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 1)
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n7 n0
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n10 n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n24 n26
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n27
  let n29 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.k" (PtxSem.Symbolic.SpecElemTy.real)) n28
  let n30 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n30 n23
  let n32 : SymTerm := SymTerm.const (112)
  let n33 : SymTerm := SymTerm.const (3)
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n12 n33
  let n35 : SymTerm := SymTerm.const (15)
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n34 n35
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n32 n36
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n31 n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n8 n25
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n38 n39
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n40
  let n42 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.q" (PtxSem.Symbolic.SpecElemTy.real)) n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n29 n42
  let n44 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n23 n43
  let n45 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.scale_softmax" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n44 n45
  let n47 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n46
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n22 n47
  let n49 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n6 n48
  let n50 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n6 n47
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n49 n50
  let n52 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n6 n22
  let n53 : SymTerm := SymTerm.const (1)
  let n54 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n53
  let n55 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n6 n54
  let n56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n52 n55
  let n57 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) n3 n51 n56
  n57

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n0
  let n3 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.seqlen_k" (PtxSem.Symbolic.SpecElemTy.nat)) n2
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n5 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n6 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.G" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.nat)) n5 n6
  let n8 : SymTerm := SymTerm.const (71)
  let n9 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n10 : SymTerm := SymTerm.const (7)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n9 n10
  let n12 : SymTerm := SymTerm.const (8)
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n11 n12
  let n14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n8 n13
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n14 n0
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n7 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n17
  let n19 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.v" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n20 : SymTerm := SymTerm.const (128)
  let n21 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 1)
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n0
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n7 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n21 n23
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.k" (PtxSem.Symbolic.SpecElemTy.real)) n25
  let n27 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n27 n20
  let n29 : SymTerm := SymTerm.const (112)
  let n30 : SymTerm := SymTerm.const (3)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n9 n30
  let n32 : SymTerm := SymTerm.const (15)
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n31 n32
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n29 n33
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n28 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n5 n22
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n35 n36
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n1 n37
  let n39 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.q" (PtxSem.Symbolic.SpecElemTy.real)) n38
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n26 n39
  let n41 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n20 n40
  let n42 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.scale_softmax" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n41 n42
  let n44 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.exp)) n43
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n19 n44
  let n46 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n3 n45
  let n47 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n3 n44
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.div)) n46 n47
  n48

def termNormGuard : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.softcap" (PtxSem.Symbolic.SpecElemTy.real)) n0
  let n2 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.real (PtxSem.Symbolic.RUn.ofInt)) n0
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.realCmp (PtxSem.Semantics.Cmp.eq)) n1 n2
  n3

/-- Guarded `SymTerm.denote` join: when `termNormGuard` evaluates to `1`, `termNormKernel` denotes `termNormSpec`. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp)
    (hguard : termNormGuard.denote I [] = some (.int 1)) :
    termNormKernel.denote I [] = termNormSpec.denote I [] :=
  denote_selp_true I [] hguard

end FA_2.flash_fwd_kernel.sm100_7e0b7a03f1.Functional.Write35_Site1883.E3
