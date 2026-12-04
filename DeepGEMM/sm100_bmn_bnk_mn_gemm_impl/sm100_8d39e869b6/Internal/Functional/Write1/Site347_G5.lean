import Reconstruct.CertTactic

import DeepGEMM.sm100_bmn_bnk_mn_gemm_impl.sm100_8d39e869b6.Internal.Functional.Common

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 1 staging 4 writes of site 347 group 5 (site 347): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 7, lifted cells: 1
- Kernel steps: 82, Spec steps: 23, Join steps: 5
- Replay plan: 23 obligations, 36 condRules, 11 kernel stages, 0 spec stages -/

namespace DeepGEMM.sm100_bmn_bnk_mn_gemm_impl.sm100_8d39e869b6.Functional.Write1.Site347_G5
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical
open DeepGEMM.sm100_bmn_bnk_mn_gemm_impl.sm100_8d39e869b6.Functional.Common

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (p_0 ctaidZ ctaidX ctaidY copy_700000_0 tid tmapStride_320_1 tmapBase_320 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
    (e_input_b : List ℤ → ℝ)
    (e_input_a : List ℤ → ℝ)
    (e_state : List ℤ → ℝ)
    (e_sz_S : ℤ)
    (e_sz_K : ℤ)
    (e_sz_M : ℤ)
    (e_sz_N : ℤ)
    (cut_66 : ℤ → ℤ → ℤ)
    (cut_68 : ℤ → ℤ → ℤ)
    (cut_65 : ℤ → ℤ → ℤ) : Prop where
  h_e_sz_S_nonneg : (0 : ℤ) ≤ e_sz_S
  h_e_sz_K_nonneg : (0 : ℤ) ≤ e_sz_K
  h_e_sz_M_nonneg : (0 : ℤ) ≤ e_sz_M
  h_e_sz_N_nonneg : (0 : ℤ) ≤ e_sz_N
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (128 : ℤ)
  htid_lt_ntidX : tid < ntidX
  htid_guard : (tid / (32 : ℤ)) % (4 : ℤ) = (3 : ℤ)
  h_copy_700000_0_lo : (0 : ℤ) ≤ copy_700000_0
  h_copy_700000_0_hi : copy_700000_0 < 4
  h_p_0_lo : (0 : ℤ) ≤ p_0
  h_p_0_hi : p_0 < (4294967296 : ℤ)
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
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
  h_guard_0 : (¬ ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) = (2 : ℤ)))
  h_guard_1 : (¬ ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) = (1 : ℤ)))
  h_guard_2 : ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) ≠ (0 : ℤ))
  h_guard_3 : (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ)) < (4096 : ℤ))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((((cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((128 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((((cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((128 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_M)
  h_inView_2 : ((0 : ℤ) ≤ ((toSigned .w32 (((((cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (32 : ℤ)) + ((Int.tmod (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((toSigned .w32 (((((cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (32 : ℤ)) + ((Int.tmod (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_N)
  h_assert_0 : ((0 : ℤ) ≤ (cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))))
  h_assert_1 : ((cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) < (4294967296 : ℤ))
  h_assert_2 : ((if ((2147483648 : ℤ) ≤ (cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then ((cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) - (4294967296 : ℤ)) else (cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) = ((ctaidX / (4 : ℤ)) % (4 : ℤ)))
  h_assert_3 : ((0 : ℤ) ≤ (if ((2147483648 : ℤ) ≤ (cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then ((cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) - (4294967296 : ℤ)) else (cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ)))))
  h_assert_4 : ((if ((2147483648 : ℤ) ≤ (cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then ((cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) - (4294967296 : ℤ)) else (cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) < (4 : ℤ))
  h_assert_5 : ((0 : ℤ) ≤ (if ((2147483648 : ℤ) ≤ (cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then ((cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) - (4294967296 : ℤ)) else (cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ)))))
  h_assert_6 : ((if ((2147483648 : ℤ) ≤ (cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then ((cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) - (4294967296 : ℤ)) else (cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) < (4 : ℤ))
  h_assert_7 : ((0 : ℤ) ≤ (if ((2147483648 : ℤ) ≤ (cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then ((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) - (4294967296 : ℤ)) else (cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ)))))
  h_assert_8 : ((if ((2147483648 : ℤ) ≤ (cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then ((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) - (4294967296 : ℤ)) else (cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) < p_0)
  h_assert_9 : ((0 : ℤ) ≤ (cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))))
  h_assert_10 : ((cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) < (4294967296 : ℤ))
  h_assert_11 : ((if ((2147483648 : ℤ) ≤ (cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then ((cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) - (4294967296 : ℤ)) else (cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) = (ctaidX % (4 : ℤ)))
  h_assert_12 : ((0 : ℤ) ≤ (cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))))
  h_assert_13 : ((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) < (4294967296 : ℤ))
  h_assert_14 : ((if ((2147483648 : ℤ) ≤ (cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then ((cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) - (4294967296 : ℤ)) else (cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) = (ctaidX / (16 : ℤ)))
  h_assert_15 : ((0 : ℤ) ≤ (cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))))
  h_assert_16 : ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) < (4294967296 : ℤ))
  h_assert_17 : ((if ((2147483648 : ℤ) ≤ (cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) - (4294967296 : ℤ)) else (cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) = ((ctaidX / (4 : ℤ)) % (4 : ℤ)))
  h_assert_18 : ((0 : ℤ) ≤ (cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))))
  h_assert_19 : ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) < (4294967296 : ℤ))
  h_assert_20 : ((if ((2147483648 : ℤ) ≤ (cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) - (4294967296 : ℤ)) else (cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) = (ctaidX % (4 : ℤ)))
  h_assert_21 : ((0 : ℤ) ≤ (cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))))
  h_assert_22 : ((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) < (4294967296 : ℤ))
  h_assert_23 : ((if ((2147483648 : ℤ) ≤ (cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then ((cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) - (4294967296 : ℤ)) else (cut_65 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) = (ctaidX / (16 : ℤ)))
  h_assert_24 : ((((if ((2147483648 : ℤ) ≤ (cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then (0 : ℤ) else (4294967296 : ℤ)) + (cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) - (4294967296 : ℤ)) = (ctaidX / (16 : ℤ)))
  h_assert_25 : ((0 : ℤ) ≤ (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) + (if ((2147483648 : ℤ) ≤ (cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then (0 : ℤ) else (4294967296 : ℤ))) - (4294967296 : ℤ)))
  h_assert_26 : ((((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) + (if ((2147483648 : ℤ) ≤ (cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then (0 : ℤ) else (4294967296 : ℤ))) - (4294967296 : ℤ)) < (4 : ℤ))
  h_assert_27 : ((0 : ℤ) ≤ (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) + (if ((2147483648 : ℤ) ≤ (cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then (0 : ℤ) else (4294967296 : ℤ))) - (4294967296 : ℤ)))
  h_assert_28 : ((((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) + (if ((2147483648 : ℤ) ≤ (cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then (0 : ℤ) else (4294967296 : ℤ))) - (4294967296 : ℤ)) < (4 : ℤ))
  h_assert_29 : ((0 : ℤ) ≤ (((if ((2147483648 : ℤ) ≤ (cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then (0 : ℤ) else (4294967296 : ℤ)) + (cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) - (4294967296 : ℤ)))
  h_assert_30 : ((((if ((2147483648 : ℤ) ≤ (cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then (0 : ℤ) else (4294967296 : ℤ)) + (cut_65 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) - (4294967296 : ℤ)) < p_0)
  h_assert_31 : ((((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) + (if ((2147483648 : ℤ) ≤ (cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then (0 : ℤ) else (4294967296 : ℤ))) - (4294967296 : ℤ)) = ((ctaidX / (4 : ℤ)) % (4 : ℤ)))
  h_assert_32 : ((((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) + (if ((2147483648 : ℤ) ≤ (cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) then (0 : ℤ) else (4294967296 : ℤ))) - (4294967296 : ℤ)) = ((ctaidX) % (4 : ℤ)))
  h_pre_0 : ((e_sz_M % (64 : ℤ)) = (0 : ℤ))
  h_pre_1 : ((e_sz_N % (64 : ℤ)) = (0 : ℤ))
  h_pre_2 : (p_0 = e_sz_S)
  h_pre_3 : ((512 : ℤ) = e_sz_M)
  h_pre_4 : ((512 : ℤ) = e_sz_N)
  h_pre_5 : ((512 : ℤ) = e_sz_K)
  h_pre_6 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = ((16 : ℤ) * ((((p_0 * (8 : ℤ)) + (8 : ℤ)) - (1 : ℤ)) / (8 : ℤ)))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (1 : ℤ)) else (nctaidZ = (1 : ℤ)))))
  h_pre_7 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (ntidX = (128 : ℤ)) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (ntidY = (1 : ℤ)) else (ntidZ = (1 : ℤ)))))
  h_pre_8 : (ntidX = (128 : ℤ))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {p_0 ctaidZ ctaidX ctaidY copy_700000_0 tid tmapStride_320_1 tmapBase_320 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
  {e_input_b : List ℤ → ℝ}
  {e_input_a : List ℤ → ℝ}
  {e_state : List ℤ → ℝ}
  {e_sz_S : ℤ}
  {e_sz_K : ℤ}
  {e_sz_M : ℤ}
  {e_sz_N : ℤ}
  {cut_66 : ℤ → ℤ → ℤ}
  {cut_68 : ℤ → ℤ → ℤ}
  {cut_65 : ℤ → ℤ → ℤ}
  (H : CertHyps p_0 ctaidZ ctaidX ctaidY copy_700000_0 tid tmapStride_320_1 tmapBase_320 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_input_b e_input_a e_state e_sz_S e_sz_K e_sz_M e_sz_N cut_66 cut_68 cut_65)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- LiftedCell #0: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_0 :
    (((((((toSigned .w32 (((((tid) % (32 : ℤ)) + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))) + (96 : ℤ)) % (4294967296 : ℤ))) * (tmapStride_320_1 / (4 : ℤ))) * (4 : ℤ)) + ((toSigned .w32 (((copy_700000_0 + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))) + (36 : ℤ)) % (4294967296 : ℤ))) * (4 : ℤ))) + tmapBase_320)) % (18446744073709551616 : ℤ)) = (((((((copy_700000_0 * (4 : ℤ)) + ((toSigned .w32 (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) * (512 : ℤ))) + tmapBase_320) + ((((((toSigned .w32 (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) * (128 : ℤ)) + ((tid) % (32 : ℤ))) + (96 : ℤ)) * ((Int.tdiv (tmapStride_320_1) ((4 : ℤ))) % (18446744073709551616 : ℤ))) * (4 : ℤ))) + (144 : ℤ))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_1 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((j_1 % (64 : ℤ)) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = ((j_1 % (64 : ℤ)) * (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_2 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) % (4294967296 : ℤ)) = ((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_3 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) % (4294967296 : ℤ)) = ((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_4 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    (((copy_700000_0 * (16 : ℤ)) % (18446744073709551616 : ℤ)) = (copy_700000_0 * (16 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_5 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((64 : ℤ) + (copy_700000_0 * (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_6 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (128 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 :
    (((toSigned .w32 (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = (cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_8 :
    (((0 : ℤ) ≤ tid) ∧ (tid < (128 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_9 :
    (((toSigned .w32 (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = (cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_10 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((36 : ℤ) + copy_700000_0) % (18446744073709551616 : ℤ)) = (copy_700000_0 + (36 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_11 :
    ((((36 : ℤ) + copy_700000_0) % (18446744073709551616 : ℤ)) = (copy_700000_0 + (36 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_12 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_13 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    (((((j_1) % (16 : ℤ)) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ)) = (((j_1) % (16 : ℤ)) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_14 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    (((copy_700000_0 * (128 : ℤ)) % (18446744073709551616 : ℤ)) = (copy_700000_0 * (128 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_15 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    (((((j_1) % (64 : ℤ)) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = (((j_1) % (64 : ℤ)) * (2 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_16 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((102912 : ℤ) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ)) = ((((j_1) % (64 : ℤ)) * (2 : ℤ)) + (102912 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_17 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_18 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    (((((((j_1) % (64 : ℤ)) * (2 : ℤ)) + (102912 : ℤ)) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) % (18446744073709551616 : ℤ)) = (((((j_1) % (64 : ℤ)) * (2 : ℤ)) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_19 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((copy_700000_0 * (128 : ℤ)) + (((((j_1) % (64 : ℤ)) * (2 : ℤ)) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (18446744073709551616 : ℤ)) = ((((copy_700000_0 * (128 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_20 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ)) = (((tid) % (32 : ℤ)) + (96 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_21 :
    ((((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ)) = (((tid) % (32 : ℤ)) + (96 : ℤ))) := by
  recon_cert_int

/-- equalBy intEq () -/
private lemma obl_join_24 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ)) + ((j_1) % (16 : ℤ))) + ((((((((BitVec.ofNat 32 (((((((((copy_700000_0) % (4 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (1 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((BitVec.ofNat 32 (((((((((copy_700000_0) % (4 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) = j_1) := by
  have _hj1_512 : j_1 < 512 := lt_of_lt_of_le h_j_1_hi (bmk_k_bound_le_512 p_0 j_0)
  clear h_j_1_hi
  rw [bmk_bv_b_div_256 copy_700000_0 j_1 _ H.h_copy_700000_0_lo H.h_copy_700000_0_hi h_j_1_lo _hj1_512 (by decide) (by decide) (by decide),
      bmk_bv_b_div_512 copy_700000_0 j_1 _ H.h_copy_700000_0_lo H.h_copy_700000_0_hi h_j_1_lo _hj1_512 (by decide) (by decide) (by decide)]
  have _hc0 := H.h_copy_700000_0_lo
  have _hc1 := H.h_copy_700000_0_hi
  simp (config := { zeta := false }) (discharger := omega) only [Int.emod_eq_of_lt]
  omega

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_0 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((j_1 % (64 : ℤ)) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = ((j_1 % (64 : ℤ)) * (2 : ℤ))) := by
  recon_rule_step [obl_rule_1 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_1 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) % (4294967296 : ℤ)) = ((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ))) := by
  recon_rule_step [obl_rule_2 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_2 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    (((copy_700000_0) % (4 : ℤ)) = copy_700000_0) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_3 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) % (4294967296 : ℤ)) = ((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ))) := by
  recon_rule_step [obl_rule_3 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    (((copy_700000_0 * (16 : ℤ)) % (18446744073709551616 : ℤ)) = (copy_700000_0 * (16 : ℤ))) := by
  recon_rule_step [obl_rule_4 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_5 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((64 : ℤ) + (copy_700000_0 * (16 : ℤ))) % (18446744073709551616 : ℤ)) = ((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) := by
  recon_rule_step [obl_rule_5 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_6 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((j_1 / (32 : ℤ)) % (2 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = ((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + (j_1 / (32 : ℤ))) + (1 : ℤ)) % (2 : ℤ))) := by
  have h1 : ∀ x : ℤ,
      ((x + ((((j_1 / (32 : ℤ)) % (2 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) =
      (((x + (j_1 / (32 : ℤ))) + (1 : ℤ)) % (2 : ℤ)) := fun x => by omega
  exact h1 _

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_7 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_8 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    (((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) % (4 : ℤ)) + ((((j_1 / (16 : ℤ)) % (4 : ℤ)) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = ((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (j_1 / (16 : ℤ))) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) := by
  have hcopy_lo := H.h_copy_700000_0_lo
  have hcopy_hi := H.h_copy_700000_0_hi
  have h1 : ∀ x : ℤ,
      (((x % (4 : ℤ)) + ((((j_1 / (16 : ℤ)) % (4 : ℤ)) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ))) % (2 : ℤ)) =
      (((x + (j_1 / (16 : ℤ))) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) := fun x => by omega
  exact h1 _

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_9 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((e_input_b [j_0, (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (128 : ℤ)) % (128 : ℤ))), (((((j_1 / (64 : ℤ)) * (64 : ℤ)) + (((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + (j_1 / (32 : ℤ))) + (1 : ℤ)) % (2 : ℤ)) * (32 : ℤ))) + (j_1 % (16 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (j_1 / (16 : ℤ))) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))]) = (e_input_b [j_0, ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((j_1 % (16 : ℤ)) + ((((j_1 / (64 : ℤ)) * (64 : ℤ)) + (((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + (j_1 / (32 : ℤ))) + (1 : ℤ)) % (2 : ℤ)) * (32 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (j_1 / (16 : ℤ))) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))))])) := by
  have _hc0 := H.h_copy_700000_0_lo
  have _hc1 := H.h_copy_700000_0_hi
  simp (config := { zeta := false }) (discharger := omega) only [bv32_xor_emod_ediv_128, bv32_xor_emod_ediv_256, bv32_xor_emod_ediv_512]
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_10 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    (((tid) % (128 : ℤ)) = tid) := by
  recon_rule_step [obl_rule_6 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_11 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + tid), j_1]) = (e_input_a [j_0, (tid + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_12 :
    (((toSigned .w32 (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = (cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) := by
  recon_rule_step [obl_rule_7 H]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_13 :
    (((tid) % (128 : ℤ)) = tid) := by
  recon_rule_step [obl_rule_8 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_14 :
    (((toSigned .w32 (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = (cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) := by
  recon_rule_step [obl_rule_9 H]

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_15 :
    (((copy_700000_0) % (4 : ℤ)) = copy_700000_0) := by
  recon_rule_step

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_16 :
    ((e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + tid), ((((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + copy_700000_0) + (36 : ℤ))]) = (e_state [(tid + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_17 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((36 : ℤ) + copy_700000_0) % (18446744073709551616 : ℤ)) = (copy_700000_0 + (36 : ℤ))) := by
  recon_rule_step [obl_rule_10 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_18 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((e_input_b [j_0, (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (copy_700000_0 + (36 : ℤ))), ((((((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (j_1 / (16 : ℤ))) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((j_1 / (64 : ℤ)) * (64 : ℤ))) + (j_1 % (16 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + (j_1 / (32 : ℤ))) + (1 : ℤ)) % (2 : ℤ)) * (32 : ℤ)))]) = (e_input_b [j_0, ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((j_1 % (16 : ℤ)) + (((((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (j_1 / (16 : ℤ))) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((j_1 / (64 : ℤ)) * (64 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + (j_1 / (32 : ℤ))) + (1 : ℤ)) % (2 : ℤ)) * (32 : ℤ))))])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_19 :
    ((((36 : ℤ) + copy_700000_0) % (18446744073709551616 : ℤ)) = (copy_700000_0 + (36 : ℤ))) := by
  recon_rule_step [obl_rule_11 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_20 :
    ((e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + tid), (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (copy_700000_0 + (36 : ℤ)))]) = (e_state [(tid + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_21 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ))) := by
  recon_rule_step [obl_rule_12 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_22 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    (((((j_1) % (16 : ℤ)) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ)) = (((j_1) % (16 : ℤ)) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ)))) := by
  recon_rule_step [obl_rule_13 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_23 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    (((copy_700000_0 * (128 : ℤ)) % (18446744073709551616 : ℤ)) = (copy_700000_0 * (128 : ℤ))) := by
  recon_rule_step [obl_rule_14 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_24 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    (((((j_1) % (64 : ℤ)) * (2 : ℤ)) % (18446744073709551616 : ℤ)) = (((j_1) % (64 : ℤ)) * (2 : ℤ))) := by
  recon_rule_step [obl_rule_15 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_25 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((102912 : ℤ) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ)) = ((((j_1) % (64 : ℤ)) * (2 : ℤ)) + (102912 : ℤ))) := by
  recon_rule_step [obl_rule_16 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_26 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ)) % (18446744073709551616 : ℤ)) = ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) := by
  recon_rule_step [obl_rule_17 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_27 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    (((((((j_1) % (64 : ℤ)) * (2 : ℤ)) + (102912 : ℤ)) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) % (18446744073709551616 : ℤ)) = (((((j_1) % (64 : ℤ)) * (2 : ℤ)) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) := by
  recon_rule_step [obl_rule_18 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_28 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((copy_700000_0 * (128 : ℤ)) + (((((j_1) % (64 : ℤ)) * (2 : ℤ)) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (18446744073709551616 : ℤ)) = ((((copy_700000_0 * (128 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) := by
  recon_rule_step [obl_rule_19 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_29 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((e_input_b [j_0, ((copy_700000_0 + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))) + (36 : ℤ)), (((((j_1) % (16 : ℤ)) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((copy_700000_0 * (128 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) + (((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + ((((((((BitVec.ofNat 32 ((((((copy_700000_0 * (128 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (1 : ℤ))) % (2 : ℤ)) * (32 : ℤ)))]) = (e_input_b [j_0, ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), (((((j_1) % (16 : ℤ)) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((copy_700000_0 * (128 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) + (((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + ((((((((BitVec.ofNat 32 ((((((copy_700000_0 * (128 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (1 : ℤ))) % (2 : ℤ)) * (32 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_30 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ)) = (((tid) % (32 : ℤ)) + (96 : ℤ))) := by
  recon_rule_step [obl_rule_20 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_31 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((tid) % (32 : ℤ)) + (96 : ℤ))), j_1]) = (e_input_a [j_0, ((((tid) % (32 : ℤ)) + (96 : ℤ)) + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_32 :
    ((((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ)) = (((tid) % (32 : ℤ)) + (96 : ℤ))) := by
  recon_rule_step [obl_rule_21 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_33 :
    ((e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((tid) % (32 : ℤ)) + (96 : ℤ))), ((copy_700000_0 + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))) + (36 : ℤ))]) = (e_state [((((tid) % (32 : ℤ)) + (96 : ℤ)) + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_34 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((e_input_b [j_0, (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (copy_700000_0 + (36 : ℤ))), (((((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ)) + ((j_1) % (16 : ℤ))) + ((((((((BitVec.ofNat 32 ((((((copy_700000_0 * (128 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (1 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((copy_700000_0 * (128 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) + (((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))]) = (e_input_b [j_0, ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), (((((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ)) + ((j_1) % (16 : ℤ))) + ((((((((BitVec.ofNat 32 ((((((copy_700000_0 * (128 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (1 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((copy_700000_0 * (128 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) + (((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_35 :
    ((e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((tid) % (32 : ℤ)) + (96 : ℤ))), (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (copy_700000_0 + (36 : ℤ)))]) = (e_state [((((tid) % (32 : ℤ)) + (96 : ℤ)) + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    ((e_state [((((toSigned .w32 (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + tid), (((((toSigned .w32 (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (36 : ℤ))]) + (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ))), (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((64 : ℤ)), ((e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + tid), ((j_2 + (j_1 * (64 : ℤ))) % (18446744073709551616 : ℤ))]) * (e_input_b [j_0, (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((((((BitVec.ofNat 32 (((((j_2 * (2 : ℤ)) + (((((((j_1) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) % (4294967296 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (2 : ℤ)) % (8192 : ℤ)) / (64 : ℤ))), ((((j_1 * (64 : ℤ)) + ((((((((((BitVec.ofNat 32 (((((j_2 * (2 : ℤ)) + (((((((j_1) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) % (4294967296 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (128 : ℤ)) % (8 : ℤ)) / (4 : ℤ)) + (((((j_2) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((((((BitVec.ofNat 32 (((((j_2 * (2 : ℤ)) + (((((((j_1) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) % (4294967296 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (128 : ℤ)) % (8 : ℤ)) / (2 : ℤ)) + ((((((j_2) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + ((j_2) % (16 : ℤ)))])))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + ((((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + ((copy_700000_0) % (4 : ℤ))) + (804 : ℤ)) % (4294967296 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (128 : ℤ)) % (128 : ℤ))), (((((j_1 / (64 : ℤ)) * (64 : ℤ)) + ((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + ((((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + ((copy_700000_0) % (4 : ℤ))) + (804 : ℤ)) % (4294967296 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((j_1 / (32 : ℤ)) % (2 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (j_1 % (16 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + ((((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + ((copy_700000_0) % (4 : ℤ))) + (804 : ℤ)) % (4294967296 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) % (4 : ℤ)) + ((((j_1 / (16 : ℤ)) % (4 : ℤ)) + (((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((tid) % (128 : ℤ))), j_1])))) + (e_state [((((toSigned .w32 (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + ((tid) % (128 : ℤ))), (((((toSigned .w32 (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + ((copy_700000_0) % (4 : ℤ))) + (36 : ℤ))])) := by
  rw [add_comm]
  have _hc0 := H.h_copy_700000_0_lo
  have _hc1 := H.h_copy_700000_0_hi
  have _ht0 := H.htid_lo
  have _ht1 := H.htid_hi
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j_0 hj0 => ?_) ?_
  · rw [finset_sum_Ico_chunk_flatten (by decide) (Int.emod_nonneg _ (by decide : (4294967296 : ℤ) ≠ 0))]
    refine Finset.sum_congr (congrArg (Finset.Ico 0) (bmk_k_bound_toSigned p_0 j_0)) fun j_1 hj1 => ?_
    have ⟨_hj1_lo, _hj1_hi⟩ := Finset.mem_Ico.mp hj1
    have _hj1_512 : j_1 < 512 := lt_of_lt_of_le _hj1_hi (bmk_k_bound_le_512 p_0 j_0)
    clear _hj1_hi hj1 hj0
    apply bmk_mul_a_b_comm_congr
    · rfl
    · omega
    · omega
    · rfl
    · bmk_close_b_idx
    · bmk_close_b_idx
  · apply bmk_state_congr <;> omega

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + ((((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + ((copy_700000_0) % (4 : ℤ))) + (804 : ℤ)) % (4294967296 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (128 : ℤ)) % (128 : ℤ))), (((((j_1 / (64 : ℤ)) * (64 : ℤ)) + ((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + ((((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + ((copy_700000_0) % (4 : ℤ))) + (804 : ℤ)) % (4294967296 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((j_1 / (32 : ℤ)) % (2 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (j_1 % (16 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + ((((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + ((copy_700000_0) % (4 : ℤ))) + (804 : ℤ)) % (4294967296 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) % (4 : ℤ)) + ((((j_1 / (16 : ℤ)) % (4 : ℤ)) + (((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((tid) % (128 : ℤ))), j_1])))) + (e_state [((((toSigned .w32 (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + ((tid) % (128 : ℤ))), (((((toSigned .w32 (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + ((copy_700000_0) % (4 : ℤ))) + (36 : ℤ))])) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((j_1 % (16 : ℤ)) + ((((j_1 / (64 : ℤ)) * (64 : ℤ)) + (((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + (j_1 / (32 : ℤ))) + (1 : ℤ)) % (2 : ℤ)) * (32 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (j_1 / (16 : ℤ))) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))))]) * (e_input_a [j_0, (tid + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1])))) + (e_state [(tid + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) := by
  have _hc0 := H.h_copy_700000_0_lo
  have _hc1 := H.h_copy_700000_0_hi
  have _ht0 := H.htid_lo
  have _ht1 := H.htid_hi
  have _htg := H.htid_guard
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j_0 hj0 => Finset.sum_congr rfl fun j_1 hj1 => ?_) ?_
  · have ⟨_hj1_lo, _hj1_hi⟩ := Finset.mem_Ico.mp hj1
    have _hj1_512 : j_1 < 512 := lt_of_lt_of_le _hj1_hi (bmk_k_bound_le_512 p_0 j_0)
    clear _hj1_hi hj1 hj0
    apply bmk_mul_b_a_congr
    · rfl
    · bmk_close_b_idx
    · bmk_close_b_idx
    · rfl
    · omega
    · rfl
  · recon_stage_normal

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((j_1 % (16 : ℤ)) + ((((j_1 / (64 : ℤ)) * (64 : ℤ)) + (((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + (j_1 / (32 : ℤ))) + (1 : ℤ)) % (2 : ℤ)) * (32 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (j_1 / (16 : ℤ))) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ))))]) * (e_input_a [j_0, (tid + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1])))) + (e_state [(tid + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ))), ((((((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + ((copy_700000_0) % (4 : ℤ))) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (j_1 / (16 : ℤ))) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((j_1 / (64 : ℤ)) * (64 : ℤ))) + (j_1 % (16 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + ((copy_700000_0) % (4 : ℤ))) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + (j_1 / (32 : ℤ))) + (1 : ℤ)) % (2 : ℤ)) * (32 : ℤ)))]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((tid) % (128 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((tid) % (128 : ℤ))), (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)))])) := by
  have _hc0 := H.h_copy_700000_0_lo
  have _hc1 := H.h_copy_700000_0_hi
  have _ht0 := H.htid_lo
  have _ht1 := H.htid_hi
  have _htg := H.htid_guard
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j_0 hj0 => Finset.sum_congr rfl fun j_1 hj1 => ?_) ?_
  · have ⟨_hj1_lo, _hj1_hi⟩ := Finset.mem_Ico.mp hj1
    have _hj1_512 : j_1 < 512 := lt_of_lt_of_le _hj1_hi (bmk_k_bound_le_512 p_0 j_0)
    clear _hj1_hi hj1 hj0
    apply bmk_mul_b_a_congr
    · rfl
    · bmk_close_b_idx
    · bmk_close_b_idx
    · rfl
    · omega
    · rfl
  · apply bmk_state_congr <;> omega

/-- Kernel stage 3: `norm.r0.a.rules0` -/
private lemma stage_k_3 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ))), ((((((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + ((copy_700000_0) % (4 : ℤ))) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (j_1 / (16 : ℤ))) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((j_1 / (64 : ℤ)) * (64 : ℤ))) + (j_1 % (16 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + ((copy_700000_0) % (4 : ℤ))) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + (j_1 / (32 : ℤ))) + (1 : ℤ)) % (2 : ℤ)) * (32 : ℤ)))]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((tid) % (128 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((tid) % (128 : ℤ))), (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)))])) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((j_1 % (16 : ℤ)) + (((((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (j_1 / (16 : ℤ))) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((j_1 / (64 : ℤ)) * (64 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + (j_1 / (32 : ℤ))) + (1 : ℤ)) % (2 : ℤ)) * (32 : ℤ))))]) * (e_input_a [j_0, (tid + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1])))) + (e_state [(tid + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) := by
  have _hc0 := H.h_copy_700000_0_lo
  have _hc1 := H.h_copy_700000_0_hi
  have _ht0 := H.htid_lo
  have _ht1 := H.htid_hi
  have _htg := H.htid_guard
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j_0 hj0 => Finset.sum_congr rfl fun j_1 hj1 => ?_) ?_
  · have ⟨_hj1_lo, _hj1_hi⟩ := Finset.mem_Ico.mp hj1
    have _hj1_512 : j_1 < 512 := lt_of_lt_of_le _hj1_hi (bmk_k_bound_le_512 p_0 j_0)
    clear _hj1_hi hj1 hj0
    apply bmk_mul_b_a_congr
    · rfl
    · bmk_close_b_idx
    · bmk_close_b_idx
    · rfl
    · omega
    · rfl
  · apply bmk_state_congr <;> omega

/-- Kernel stage 4: `norm.r0.a.normal0` -/
private lemma stage_k_4 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((j_1 % (16 : ℤ)) + (((((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (j_1 / (16 : ℤ))) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((j_1 / (64 : ℤ)) * (64 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + (j_1 / (32 : ℤ))) + (1 : ℤ)) % (2 : ℤ)) * (32 : ℤ))))]) * (e_input_a [j_0, (tid + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1])))) + (e_state [(tid + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ))), ((((((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + ((copy_700000_0) % (4 : ℤ))) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (j_1 / (16 : ℤ))) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((j_1 / (64 : ℤ)) * (64 : ℤ))) + (j_1 % (16 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + ((copy_700000_0) % (4 : ℤ))) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + (j_1 / (32 : ℤ))) + (1 : ℤ)) % (2 : ℤ)) * (32 : ℤ)))]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((tid) % (128 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((tid) % (128 : ℤ))), (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)))])) := by
  have _hc0 := H.h_copy_700000_0_lo
  have _hc1 := H.h_copy_700000_0_hi
  have _ht0 := H.htid_lo
  have _ht1 := H.htid_hi
  have _htg := H.htid_guard
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j_0 hj0 => Finset.sum_congr rfl fun j_1 hj1 => ?_) ?_
  · have ⟨_hj1_lo, _hj1_hi⟩ := Finset.mem_Ico.mp hj1
    have _hj1_512 : j_1 < 512 := lt_of_lt_of_le _hj1_hi (bmk_k_bound_le_512 p_0 j_0)
    clear _hj1_hi hj1 hj0
    apply bmk_mul_b_a_congr
    · rfl
    · bmk_close_b_idx
    · bmk_close_b_idx
    · rfl
    · omega
    · rfl
  · apply bmk_state_congr <;> omega

/-- Kernel stage 5: `decideInCase.normal` -/
private lemma stage_k_5 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ))), ((((((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + ((copy_700000_0) % (4 : ℤ))) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (j_1 / (16 : ℤ))) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (16 : ℤ)) + ((j_1 / (64 : ℤ)) * (64 : ℤ))) + (j_1 % (16 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((j_1 % (64 : ℤ)) * (2 : ℤ)) + (((((((j_1 / (64 : ℤ))) % (4 : ℤ)) * (128 : ℤ)) + ((copy_700000_0) % (4 : ℤ))) + (804 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + (j_1 / (32 : ℤ))) + (1 : ℤ)) % (2 : ℤ)) * (32 : ℤ)))]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((tid) % (128 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((tid) % (128 : ℤ))), (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)))])) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + copy_700000_0) + (36 : ℤ)), ((((((((((BitVec.ofNat 32 (((((copy_700000_0 * (128 : ℤ)) + (((102912 : ℤ) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ)))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (1 : ℤ))) % (2 : ℤ)) * (32 : ℤ)) + (((((((((BitVec.ofNat 32 (((((copy_700000_0 * (128 : ℤ)) + (((102912 : ℤ) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ)))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) + (((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + ((((j_1) % (16 : ℤ)) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ)))]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), ((((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + copy_700000_0) + (36 : ℤ))])) := by
  have _hc0 := H.h_copy_700000_0_lo
  have _hc1 := H.h_copy_700000_0_hi
  have _ht0 := H.htid_lo
  have _ht1 := H.htid_hi
  have _htg := H.htid_guard
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j_0 hj0 => Finset.sum_congr rfl fun j_1 hj1 => ?_) ?_
  · have ⟨_hj1_lo, _hj1_hi⟩ := Finset.mem_Ico.mp hj1
    have _hj1_512 : j_1 < 512 := lt_of_lt_of_le _hj1_hi (bmk_k_bound_le_512 p_0 j_0)
    clear _hj1_hi hj1 hj0
    apply bmk_mul_b_a_congr
    · rfl
    · bmk_close_b_idx
    · bmk_close_b_idx
    · rfl
    · omega
    · rfl
  · apply bmk_state_congr <;> omega

/-- Kernel stage 6: `norm.r0.init` -/
private lemma stage_k_6 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + copy_700000_0) + (36 : ℤ)), ((((((((((BitVec.ofNat 32 (((((copy_700000_0 * (128 : ℤ)) + (((102912 : ℤ) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ)))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (1 : ℤ))) % (2 : ℤ)) * (32 : ℤ)) + (((((((((BitVec.ofNat 32 (((((copy_700000_0 * (128 : ℤ)) + (((102912 : ℤ) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ)))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) + (((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + ((((j_1) % (16 : ℤ)) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ)))]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), ((((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + copy_700000_0) + (36 : ℤ))])) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((((copy_700000_0) % (4 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))) + (36 : ℤ)), ((((((j_1) % (16 : ℤ)) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ)) + (((((((((BitVec.ofNat 32 (((((((copy_700000_0) % (4 : ℤ)) * (128 : ℤ)) + (((102912 : ℤ) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ)))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + ((((((((BitVec.ofNat 32 (((((((copy_700000_0) % (4 : ℤ)) * (128 : ℤ)) + (((102912 : ℤ) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ)))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (1 : ℤ))) % (2 : ℤ)) * (32 : ℤ)))]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), ((((copy_700000_0) % (4 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))) + (36 : ℤ))])) := by
  have _hc0 := H.h_copy_700000_0_lo
  have _hc1 := H.h_copy_700000_0_hi
  have _ht0 := H.htid_lo
  have _ht1 := H.htid_hi
  have _htg := H.htid_guard
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j_0 hj0 => Finset.sum_congr rfl fun j_1 hj1 => ?_) ?_
  · have ⟨_hj1_lo, _hj1_hi⟩ := Finset.mem_Ico.mp hj1
    have _hj1_512 : j_1 < 512 := lt_of_lt_of_le _hj1_hi (bmk_k_bound_le_512 p_0 j_0)
    clear _hj1_hi hj1 hj0
    apply bmk_mul_b_a_congr
    · rfl
    · bmk_close_b_idx
    · bmk_close_b_idx
    · rfl
    · omega
    · rfl
  · apply bmk_state_congr <;> omega

/-- Kernel stage 7: `norm.r0.a.rules_cf` -/
private lemma stage_k_7 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((((copy_700000_0) % (4 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))) + (36 : ℤ)), ((((((j_1) % (16 : ℤ)) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ))) % (18446744073709551616 : ℤ)) + (((((((((BitVec.ofNat 32 (((((((copy_700000_0) % (4 : ℤ)) * (128 : ℤ)) + (((102912 : ℤ) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ)))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + ((((((((BitVec.ofNat 32 (((((((copy_700000_0) % (4 : ℤ)) * (128 : ℤ)) + (((102912 : ℤ) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ)))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (1 : ℤ))) % (2 : ℤ)) * (32 : ℤ)))]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), ((((copy_700000_0) % (4 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))) + (36 : ℤ))])) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), (((((j_1) % (16 : ℤ)) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((copy_700000_0 * (128 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) + (((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + ((((((((BitVec.ofNat 32 ((((((copy_700000_0 * (128 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (1 : ℤ))) % (2 : ℤ)) * (32 : ℤ)))]) * (e_input_a [j_0, ((((tid) % (32 : ℤ)) + (96 : ℤ)) + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1])))) + (e_state [((((tid) % (32 : ℤ)) + (96 : ℤ)) + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) := by
  have _hc0 := H.h_copy_700000_0_lo
  have _hc1 := H.h_copy_700000_0_hi
  have _ht0 := H.htid_lo
  have _ht1 := H.htid_hi
  have _htg := H.htid_guard
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j_0 hj0 => Finset.sum_congr rfl fun j_1 hj1 => ?_) ?_
  · have ⟨_hj1_lo, _hj1_hi⟩ := Finset.mem_Ico.mp hj1
    have _hj1_512 : j_1 < 512 := lt_of_lt_of_le _hj1_hi (bmk_k_bound_le_512 p_0 j_0)
    clear _hj1_hi hj1 hj0
    apply bmk_mul_b_a_congr
    · rfl
    · bmk_close_b_idx
    · bmk_close_b_idx
    · rfl
    · omega
    · rfl
  · apply bmk_state_congr <;> omega

/-- Kernel stage 8: `norm.r0.a.normal_cf` -/
private lemma stage_k_8 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), (((((j_1) % (16 : ℤ)) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((copy_700000_0 * (128 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) + (((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + ((((((((BitVec.ofNat 32 ((((((copy_700000_0 * (128 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (1 : ℤ))) % (2 : ℤ)) * (32 : ℤ)))]) * (e_input_a [j_0, ((((tid) % (32 : ℤ)) + (96 : ℤ)) + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1])))) + (e_state [((((tid) % (32 : ℤ)) + (96 : ℤ)) + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ))), (((((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ)) + ((j_1) % (16 : ℤ))) + ((((((((BitVec.ofNat 32 (((((((((copy_700000_0) % (4 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (1 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((BitVec.ofNat 32 (((((((((copy_700000_0) % (4 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)))])) := by
  have _hc0 := H.h_copy_700000_0_lo
  have _hc1 := H.h_copy_700000_0_hi
  have _ht0 := H.htid_lo
  have _ht1 := H.htid_hi
  have _htg := H.htid_guard
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j_0 hj0 => Finset.sum_congr rfl fun j_1 hj1 => ?_) ?_
  · have ⟨_hj1_lo, _hj1_hi⟩ := Finset.mem_Ico.mp hj1
    have _hj1_512 : j_1 < 512 := lt_of_lt_of_le _hj1_hi (bmk_k_bound_le_512 p_0 j_0)
    clear _hj1_hi hj1 hj0
    apply bmk_mul_b_a_congr
    · rfl
    · bmk_close_b_idx
    · bmk_close_b_idx
    · rfl
    · omega
    · rfl
  · apply bmk_state_congr <;> omega

/-- Kernel stage 9: `norm.r0.a.rules0` -/
private lemma stage_k_9 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ))), (((((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ)) + ((j_1) % (16 : ℤ))) + ((((((((BitVec.ofNat 32 (((((((((copy_700000_0) % (4 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (1 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((BitVec.ofNat 32 (((((((((copy_700000_0) % (4 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)))])) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), (((((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ)) + ((j_1) % (16 : ℤ))) + ((((((((BitVec.ofNat 32 ((((((copy_700000_0 * (128 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (1 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((copy_700000_0 * (128 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) + (((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))]) * (e_input_a [j_0, ((((tid) % (32 : ℤ)) + (96 : ℤ)) + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1])))) + (e_state [((((tid) % (32 : ℤ)) + (96 : ℤ)) + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) := by
  have _hc0 := H.h_copy_700000_0_lo
  have _hc1 := H.h_copy_700000_0_hi
  have _ht0 := H.htid_lo
  have _ht1 := H.htid_hi
  have _htg := H.htid_guard
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j_0 hj0 => Finset.sum_congr rfl fun j_1 hj1 => ?_) ?_
  · have ⟨_hj1_lo, _hj1_hi⟩ := Finset.mem_Ico.mp hj1
    have _hj1_512 : j_1 < 512 := lt_of_lt_of_le _hj1_hi (bmk_k_bound_le_512 p_0 j_0)
    clear _hj1_hi hj1 hj0
    apply bmk_mul_b_a_congr
    · rfl
    · bmk_close_b_idx
    · bmk_close_b_idx
    · rfl
    · omega
    · rfl
  · apply bmk_state_congr <;> omega

/-- Kernel stage 10: `norm.r0.a.normal0` -/
private lemma stage_k_10 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), (((((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ)) + ((j_1) % (16 : ℤ))) + ((((((((BitVec.ofNat 32 ((((((copy_700000_0 * (128 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (1 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((BitVec.ofNat 32 ((((((copy_700000_0 * (128 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 ((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) + (((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))]) * (e_input_a [j_0, ((((tid) % (32 : ℤ)) + (96 : ℤ)) + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1])))) + (e_state [((((tid) % (32 : ℤ)) + (96 : ℤ)) + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((copy_700000_0 + (36 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ))), (((((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ)) + ((j_1) % (16 : ℤ))) + ((((((((BitVec.ofNat 32 (((((((((copy_700000_0) % (4 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (1 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((BitVec.ofNat 32 (((((((((copy_700000_0) % (4 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)))])) := by
  have _hc0 := H.h_copy_700000_0_lo
  have _hc1 := H.h_copy_700000_0_hi
  have _ht0 := H.htid_lo
  have _ht1 := H.htid_hi
  have _htg := H.htid_guard
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j_0 hj0 => Finset.sum_congr rfl fun j_1 hj1 => ?_) ?_
  · have ⟨_hj1_lo, _hj1_hi⟩ := Finset.mem_Ico.mp hj1
    have _hj1_512 : j_1 < 512 := lt_of_lt_of_le _hj1_hi (bmk_k_bound_le_512 p_0 j_0)
    clear _hj1_hi hj1 hj0
    apply bmk_mul_b_a_congr
    · rfl
    · bmk_close_b_idx
    · bmk_close_b_idx
    · rfl
    · omega
    · rfl
  · apply bmk_state_congr <;> omega

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    ((e_state [((((toSigned .w32 (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + tid), (((((toSigned .w32 (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (36 : ℤ))]) + (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ))), (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((64 : ℤ)), ((e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + tid), ((j_2 + (j_1 * (64 : ℤ))) % (18446744073709551616 : ℤ))]) * (e_input_b [j_0, (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((((((BitVec.ofNat 32 (((((j_2 * (2 : ℤ)) + (((((((j_1) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) % (4294967296 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (2 : ℤ)) % (8192 : ℤ)) / (64 : ℤ))), ((((j_1 * (64 : ℤ)) + ((((((((((BitVec.ofNat 32 (((((j_2 * (2 : ℤ)) + (((((((j_1) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) % (4294967296 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (128 : ℤ)) % (8 : ℤ)) / (4 : ℤ)) + (((((j_2) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((((((BitVec.ofNat 32 (((((j_2 * (2 : ℤ)) + (((((((j_1) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) % (4294967296 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (128 : ℤ)) % (8 : ℤ)) / (2 : ℤ)) + ((((((j_2) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + ((j_2) % (16 : ℤ)))])))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ))), (((((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ)) + ((j_1) % (16 : ℤ))) + ((((((((BitVec.ofNat 32 (((((((((copy_700000_0) % (4 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (1 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((BitVec.ofNat 32 (((((((((copy_700000_0) % (4 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)))])) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans ((stage_k_6 H).trans ((stage_k_7 H).trans ((stage_k_8 H).trans ((stage_k_9 H).trans (stage_k_10 H))))))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ))), (((((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) * (64 : ℤ)) + ((j_1) % (16 : ℤ))) + ((((((((BitVec.ofNat 32 (((((((((copy_700000_0) % (4 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (512 : ℤ)) + ((((((j_1) / (32 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) + (1 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (((((((((BitVec.ofNat 32 (((((((((copy_700000_0) % (4 : ℤ)) * (128 : ℤ)) % (18446744073709551616 : ℤ)) + (((j_1) % (64 : ℤ)) * (2 : ℤ))) + ((((((j_1) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4 : ℤ)) * (16384 : ℤ))) + (102912 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((64 : ℤ) + (((copy_700000_0) % (4 : ℤ)) * (16 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (256 : ℤ)) + (((((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) + (((((j_1) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (32 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)))])) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_S), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((512 : ℤ)), ((e_input_b [j_0, (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ))), j_1]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)))])) := by
  have _hnx : nctaidX = 16 * (((p_0 * 8 + 8) - 1) / 8) := by
    have _h := H.h_pre_6 0 (by decide); simpa using _h
  refine congrArg (· + _) (Finset.sum_congr (congrArg (Finset.Ico 0) H.h_pre_2) fun j_0 hj0 => ?_)
  have ⟨hj0_lo, hj0_hi⟩ := Finset.mem_Ico.mp hj0
  have hj0_hi' : j_0 < p_0 := H.h_pre_2 ▸ hj0_hi
  have _h512 := bmk_k_bound_eq_512 H.h_p_0_lo hj0_lo hj0_hi' _hnx H.h_nctaidX_hi
  refine Finset.sum_congr (congrArg (Finset.Ico 0) _h512) fun j_1 hj1 => ?_
  have ⟨hj1_lo, hj1_hi⟩ := Finset.mem_Ico.mp hj1
  have hj1_hi' := _h512.symm ▸ hj1_hi
  rw [obl_join_24 H j_0 hj0_lo hj0_hi' j_1 hj1_lo hj1_hi']

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`). -/
theorem milestone_normS_eq_rawS :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_S), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((512 : ℤ)), ((e_input_b [j_0, (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ))), j_1]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((96 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((36 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)))])) =
    ((e_state [((toSigned .w32 ((((cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((128 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (32 : ℤ)) + ((Int.tmod (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) + (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_S), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_K), ((e_input_a [j_0, ((toSigned .w32 ((((cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((128 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1]) * (e_input_b [j_0, ((toSigned .w32 (((((cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (32 : ℤ)) + ((Int.tmod (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1]))))) := by
  rw [bmk_tma_unswizzle_buf1_grp tid copy_700000_0 1 16 H.htid_lo H.htid_hi H.h_copy_700000_0_lo H.h_copy_700000_0_hi (by decide) (by decide) (by decide)]
  recon_stage_normal

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    ((e_state [((((toSigned .w32 (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + tid), (((((toSigned .w32 (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (36 : ℤ))]) + (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ))), (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((64 : ℤ)), ((e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + tid), ((j_2 + (j_1 * (64 : ℤ))) % (18446744073709551616 : ℤ))]) * (e_input_b [j_0, (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((((((BitVec.ofNat 32 (((((j_2 * (2 : ℤ)) + (((((((j_1) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) % (4294967296 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (2 : ℤ)) % (8192 : ℤ)) / (64 : ℤ))), ((((j_1 * (64 : ℤ)) + ((((((((((BitVec.ofNat 32 (((((j_2 * (2 : ℤ)) + (((((((j_1) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) % (4294967296 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (128 : ℤ)) % (8 : ℤ)) / (4 : ℤ)) + (((((j_2) / (32 : ℤ)) % (18446744073709551616 : ℤ)) + (1 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((((((((BitVec.ofNat 32 (((((j_2 * (2 : ℤ)) + (((((((j_1) % (4 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (804 : ℤ)) % (4294967296 : ℤ)) * (128 : ℤ))) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((copy_700000_0 * (16 : ℤ)) + (64 : ℤ)) % (18446744073709551616 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) / (128 : ℤ)) % (8 : ℤ)) / (2 : ℤ)) + ((((((j_2) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (((copy_700000_0) / (2 : ℤ)) % (18446744073709551616 : ℤ)))) % (2 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + ((j_2) % (16 : ℤ)))])))))) =
    ((e_state [((toSigned .w32 ((((cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((128 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (32 : ℤ)) + ((Int.tmod (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) + (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_S), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_K), ((e_input_a [j_0, ((toSigned .w32 ((((cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((128 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1]) * (e_input_b [j_0, ((toSigned .w32 (((((cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (32 : ℤ)) + ((Int.tmod (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((16 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1]))))) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.param 0 (PtxSem.Semantics.Width.w32))
  let n2 : SymTerm := SymTerm.const (3)
  let n3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n1 n2
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n4 n2
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n3 n5
  let n7 : SymTerm := SymTerm.const (8)
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.min)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n6 n7
  let n9 : SymTerm := SymTerm.const (1)
  let n10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.max)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n8 n9
  let n11 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  true
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) n10
  let n12 : SymTerm := SymTerm.const (64)
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n11 n12
  let n14 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 1)
  let n15 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n16 : SymTerm := SymTerm.const (47)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n15 n16
  let n18 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n17 n18
  let n20 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n21 : SymTerm := SymTerm.const (31)
  let n22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n20 n21
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n19 n22
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 66 (PtxSem.Semantics.Width.w32)) n23 n0
  let n25 : SymTerm := SymTerm.const (128)
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n24 n25
  let n27 : SymTerm := SymTerm.const (36)
  let n28 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.copyIndex 700000 0)
  let n29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n28 n2
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n27 n29
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n26 n30
  let n32 : SymTerm := SymTerm.const (6)
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n4 n32
  let n34 : SymTerm := SymTerm.const (7)
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n33 n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n35 n12
  let n37 : SymTerm := SymTerm.const (15)
  let n38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n4 n37
  let n39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n36 n38
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n29 n25
  let n41 : SymTerm := SymTerm.const (63)
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n4 n41
  let n43 : SymTerm := SymTerm.const (2)
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n42 n43
  let n45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n40 n44
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n33 n2
  let n47 : SymTerm := SymTerm.const (16384)
  let n48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n46 n47
  let n49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n45 n48
  let n50 : SymTerm := SymTerm.const (102912)
  let n51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n49 n50
  let n52 : SymTerm := SymTerm.const (16)
  let n53 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n29 n52
  let n54 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n12 n53
  let n55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.xor)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) n51 n54
  let n56 : SymTerm := SymTerm.const (512)
  let n57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n55 n56
  let n58 : SymTerm := SymTerm.const (5)
  let n59 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n4 n58
  let n60 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n59 n37
  let n61 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n60 n9
  let n62 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n57 n61
  let n63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n62 n43
  let n64 : SymTerm := SymTerm.const (32)
  let n65 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n63 n64
  let n66 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n39 n65
  let n67 : SymTerm := SymTerm.const (256)
  let n68 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) n55 n67
  let n69 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n28 n9
  let n70 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n69 n9
  let n71 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n68 n70
  let n72 : SymTerm := SymTerm.const (4)
  let n73 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n4 n72
  let n74 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n73 n21
  let n75 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n71 n74
  let n76 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) n75 n43
  let n77 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n76 n52
  let n78 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n66 n77
  let n79 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n78 n0
  let n80 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n31 n79
  let n81 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n14 n80
  let n82 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.b" (PtxSem.Symbolic.SpecElemTy.real)) n81
  let n83 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 68 (PtxSem.Semantics.Width.w32)) n23 n0
  let n84 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n83 n25
  let n85 : SymTerm := SymTerm.const (96)
  let n86 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n87 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n86 n21
  let n88 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n85 n87
  let n89 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n84 n88
  let n90 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n0
  let n91 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n89 n90
  let n92 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n14 n91
  let n93 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.a" (PtxSem.Symbolic.SpecElemTy.real)) n92
  let n94 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n82 n93
  let n95 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n13 n94
  let n96 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n1 n95
  let n97 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n31 n0
  let n98 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n89 n97
  let n99 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "state" (PtxSem.Symbolic.SpecElemTy.real)) n98
  let n100 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.add)) n96 n99
  n100

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.S" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n2 : SymTerm := SymTerm.const (512)
  let n3 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 1)
  let n4 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n5 : SymTerm := SymTerm.const (47)
  let n6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n4 n5
  let n7 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n6 n7
  let n9 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n10 : SymTerm := SymTerm.const (31)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n9 n10
  let n12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n8 n11
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 66 (PtxSem.Semantics.Width.w32)) n12 n0
  let n14 : SymTerm := SymTerm.const (128)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n13 n14
  let n16 : SymTerm := SymTerm.const (36)
  let n17 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.copyIndex 700000 0)
  let n18 : SymTerm := SymTerm.const (3)
  let n19 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n17 n18
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n16 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n15 n20
  let n22 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n22 n0
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n21 n23
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n3 n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.b" (PtxSem.Symbolic.SpecElemTy.real)) n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 68 (PtxSem.Semantics.Width.w32)) n12 n0
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n27 n14
  let n29 : SymTerm := SymTerm.const (96)
  let n30 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n30 n10
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n29 n31
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n28 n32
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n33 n23
  let n35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n3 n34
  let n36 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.a" (PtxSem.Symbolic.SpecElemTy.real)) n35
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n26 n36
  let n38 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n2 n37
  let n39 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n1 n38
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n21 n0
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n33 n40
  let n42 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "state" (PtxSem.Symbolic.SpecElemTy.real)) n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.add)) n39 n42
  n43

/- Note: join holds under `CertHyps` (see `milestone_normK_eq_normS` and `milestone_kl_eq_rawS` above). -/

end DeepGEMM.sm100_bmn_bnk_mn_gemm_impl.sm100_8d39e869b6.Functional.Write1.Site347_G5
