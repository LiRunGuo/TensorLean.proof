import Reconstruct.CertTactic

import DeepGEMM.sm100_bmn_bnk_mn_gemm_impl.sm100_8d39e869b6.Internal.Functional.Common

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 3 staging 4 writes of site 492 group 3 (site 492): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 7, lifted cells: 1
- Kernel steps: 53, Spec steps: 23, Join steps: 3
- Replay plan: 7 obligations, 13 condRules, 7 kernel stages, 0 spec stages -/

namespace DeepGEMM.sm100_bmn_bnk_mn_gemm_impl.sm100_8d39e869b6.Functional.Write3.Site492_G3
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical
open DeepGEMM.sm100_bmn_bnk_mn_gemm_impl.sm100_8d39e869b6.Functional.Common

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (p_0 copy_700000_0 ctaidZ ctaidX ctaidY tid tmapStride_320_1 tmapBase_320 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ)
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
  htid_guard : (tid / (32 : ℤ)) % (4 : ℤ) = (1 : ℤ)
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
  h_guard_1 : ((toSigned .w32 ((((tid) / (32 : ℤ)) % (4294967296 : ℤ)))) = (1 : ℤ))
  h_guard_2 : ((toSigned .w32 ((if (((tid) % (32 : ℤ)) = (0 : ℤ)) then (1 : ℤ) else (0 : ℤ)))) = (0 : ℤ))
  h_guard_3 : (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ)) < (4096 : ℤ))
  h_inView_0 : ((0 : ℤ) ≤ ((toSigned .w32 ((((cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((128 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_1 : (((toSigned .w32 ((((cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((128 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_M)
  h_inView_2 : ((0 : ℤ) ≤ ((toSigned .w32 (((((cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (96 : ℤ)) + ((Int.tmod (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)))
  h_inView_3 : (((toSigned .w32 (((((cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (96 : ℤ)) + ((Int.tmod (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_N)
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
  {p_0 copy_700000_0 ctaidZ ctaidX ctaidY tid tmapStride_320_1 tmapBase_320 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ : ℤ}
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
  (H : CertHyps p_0 copy_700000_0 ctaidZ ctaidX ctaidY tid tmapStride_320_1 tmapBase_320 nctaidX nctaidY nctaidZ ntidX ntidY ntidZ e_input_b e_input_a e_state e_sz_S e_sz_K e_sz_M e_sz_N cut_66 cut_68 cut_65)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- LiftedCell #0: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_0 :
    (((((((toSigned .w32 (((((tid) % (32 : ℤ)) + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))) + (32 : ℤ)) % (4294967296 : ℤ))) * (tmapStride_320_1 / (4 : ℤ))) * (4 : ℤ)) + ((toSigned .w32 (((copy_700000_0 + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))) + (112 : ℤ)) % (4294967296 : ℤ))) * (4 : ℤ))) + tmapBase_320)) % (18446744073709551616 : ℤ)) = (((((((copy_700000_0 * (4 : ℤ)) + ((toSigned .w32 (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) * (512 : ℤ))) + tmapBase_320) + ((((((toSigned .w32 (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) * (128 : ℤ)) + ((tid) % (32 : ℤ))) + (32 : ℤ)) * ((Int.tdiv (tmapStride_320_1) ((4 : ℤ))) % (18446744073709551616 : ℤ))) * (4 : ℤ))) + (448 : ℤ))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_1 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    (((0 : ℤ) ≤ tid) ∧ (tid < (128 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_2 :
    (((toSigned .w32 (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = (cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_3 :
    (((0 : ℤ) ≤ tid) ∧ (tid < (128 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_4 :
    (((toSigned .w32 (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = (cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_7 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ)) = (((tid) % (32 : ℤ)) + (32 : ℤ))) := by
  recon_cert_int

/-- Rule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma obl_rule_8 :
    ((((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ)) = (((tid) % (32 : ℤ)) + (32 : ℤ))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_0 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    (((copy_700000_0) % (4 : ℤ)) = copy_700000_0) := by
  recon_rule_step

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_1 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((e_input_b [j_0, ((copy_700000_0 + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))) + (112 : ℤ)), j_1]) = (e_input_b [j_0, ((copy_700000_0 + (112 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_2 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    (((tid) % (128 : ℤ)) = tid) := by
  recon_rule_step [obl_rule_1 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_3 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + tid), j_1]) = (e_input_a [j_0, (tid + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_4 :
    (((toSigned .w32 (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = (cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) := by
  recon_rule_step [obl_rule_2 H]

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_5 :
    (((tid) % (128 : ℤ)) = tid) := by
  recon_rule_step [obl_rule_3 H]

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_6 :
    (((toSigned .w32 (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) = (cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) := by
  recon_rule_step [obl_rule_4 H]

/-- CondRule (kernel): "a quotient and a remainder by a constant by the ranges at its place" [(d q + r) / d = q + ⌊r / d⌋, (d q + r) % d = r mod d, r's range in one [k d, (k+1) d) (Int.add_mul_e] -/
private lemma rule_step_7 :
    (((copy_700000_0) % (4 : ℤ)) = copy_700000_0) := by
  recon_rule_step

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_8 :
    ((e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + tid), ((((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + copy_700000_0) + (112 : ℤ))]) = (e_state [(tid + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((copy_700000_0 + (112 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_12 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ)) = (((tid) % (32 : ℤ)) + (32 : ℤ))) := by
  recon_rule_step [obl_rule_7 H j_0 h_j_0_lo h_j_0_hi j_1 h_j_1_lo h_j_1_hi]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_13 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < p_0) (j_1 : ℤ) (h_j_1_lo : (0 : ℤ) ≤ j_1) (h_j_1_hi : j_1 < ((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))) :
    ((e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((tid) % (32 : ℤ)) + (32 : ℤ))), j_1]) = (e_input_a [j_0, ((((tid) % (32 : ℤ)) + (32 : ℤ)) + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1])) := by
  recon_rule_step

/-- CondRule (kernel): "a w-bit operation the exact integer's where they agree" [Int.emod_eq_of_lt: 0 ≤ t → t < 2^w → t % 2^w = t; a w-bit affine form's coefficients modulo 2^w] -/
private lemma rule_step_14 :
    ((((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ)) = (((tid) % (32 : ℤ)) + (32 : ℤ))) := by
  recon_rule_step [obl_rule_8 H]

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_15 :
    ((e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((tid) % (32 : ℤ)) + (32 : ℤ))), ((copy_700000_0 + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))) + (112 : ℤ))]) = (e_state [((((tid) % (32 : ℤ)) + (32 : ℤ)) + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((copy_700000_0 + (112 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) := by
  recon_rule_step

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    ((e_state [((((toSigned .w32 (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + tid), (((((toSigned .w32 (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (112 : ℤ))]) + (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ))), (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((64 : ℤ)), ((e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + tid), ((j_1 * (64 : ℤ)) + j_2)]) * (e_input_b [j_0, ((((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + copy_700000_0) + (112 : ℤ)), ((j_1 * (64 : ℤ)) + j_2)])))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((((copy_700000_0) % (4 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))) + (112 : ℤ)), j_1]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((tid) % (128 : ℤ))), j_1])))) + (e_state [((((toSigned .w32 (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + ((tid) % (128 : ℤ))), (((((toSigned .w32 (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + ((copy_700000_0) % (4 : ℤ))) + (112 : ℤ))])) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((((copy_700000_0) % (4 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))) + (112 : ℤ)), j_1]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((tid) % (128 : ℤ))), j_1])))) + (e_state [((((toSigned .w32 (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + ((tid) % (128 : ℤ))), (((((toSigned .w32 (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + ((copy_700000_0) % (4 : ℤ))) + (112 : ℤ))])) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((copy_700000_0 + (112 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1]) * (e_input_a [j_0, (tid + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1])))) + (e_state [(tid + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((copy_700000_0 + (112 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_2 H, rule_step_3 H, rule_step_4 H, rule_step_5 H, rule_step_6 H, rule_step_7 H, rule_step_8 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((copy_700000_0 + (112 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1]) * (e_input_a [j_0, (tid + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1])))) + (e_state [(tid + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((copy_700000_0 + (112 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((((112 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((tid) % (128 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((tid) % (128 : ℤ))), ((((112 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) := by
  recon_stage_normal

/-- Kernel stage 3: `decideInCase.normal` -/
private lemma stage_k_3 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((((112 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((tid) % (128 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((tid) % (128 : ℤ))), ((((112 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + copy_700000_0) + (112 : ℤ)), j_1]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), ((((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + copy_700000_0) + (112 : ℤ))])) := by
  recon_stage_normal

/-- Kernel stage 4: `norm.r0.init` -/
private lemma stage_k_4 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + copy_700000_0) + (112 : ℤ)), j_1]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), ((((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + copy_700000_0) + (112 : ℤ))])) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((((copy_700000_0) % (4 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))) + (112 : ℤ)), j_1]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), ((((copy_700000_0) % (4 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))) + (112 : ℤ))])) := by
  recon_stage_normal

/-- Kernel stage 5: `norm.r0.a.rules_cf` -/
private lemma stage_k_5 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((((copy_700000_0) % (4 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))) + (112 : ℤ)), j_1]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), ((((copy_700000_0) % (4 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))) + (112 : ℤ))])) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((copy_700000_0 + (112 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1]) * (e_input_a [j_0, ((((tid) % (32 : ℤ)) + (32 : ℤ)) + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1])))) + (e_state [((((tid) % (32 : ℤ)) + (32 : ℤ)) + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((copy_700000_0 + (112 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H, rule_step_12 H, rule_step_13 H, rule_step_14 H, rule_step_7 H, rule_step_15 H]

/-- Kernel stage 6: `norm.r0.a.normal_cf` -/
private lemma stage_k_6 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((copy_700000_0 + (112 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1]) * (e_input_a [j_0, ((((tid) % (32 : ℤ)) + (32 : ℤ)) + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1])))) + (e_state [((((tid) % (32 : ℤ)) + (32 : ℤ)) + ((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), ((copy_700000_0 + (112 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((((112 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), ((((112 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    ((e_state [((((toSigned .w32 (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + tid), (((((toSigned .w32 (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (112 : ℤ))]) + (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ))), (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((64 : ℤ)), ((e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + tid), ((j_1 * (64 : ℤ)) + j_2)]) * (e_input_b [j_0, ((((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + copy_700000_0) + (112 : ℤ)), ((j_1 * (64 : ℤ)) + j_2)])))))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((((112 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), ((((112 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans ((stage_k_2 H).trans ((stage_k_3 H).trans ((stage_k_4 H).trans ((stage_k_5 H).trans (stage_k_6 H))))))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((toSigned .w64 (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ)))) * (64 : ℤ))), ((e_input_b [j_0, ((((112 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), ((((112 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_S), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((512 : ℤ)), ((e_input_b [j_0, ((((112 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), ((((112 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) := by
  recon_stage_normal

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`). -/
theorem milestone_normS_eq_rawS :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_S), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) ((512 : ℤ)), ((e_input_b [j_0, ((((112 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ))), j_1]) * (e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), j_1])))) + (e_state [(((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (((32 : ℤ) + ((tid) % (32 : ℤ))) % (18446744073709551616 : ℤ))), ((((112 : ℤ) + ((copy_700000_0) % (4 : ℤ))) % (18446744073709551616 : ℤ)) + ((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)))])) =
    ((e_state [((toSigned .w32 ((((cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((128 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (96 : ℤ)) + ((Int.tmod (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) + (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_S), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_K), ((e_input_a [j_0, ((toSigned .w32 ((((cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((128 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1]) * (e_input_b [j_0, ((toSigned .w32 (((((cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (96 : ℤ)) + ((Int.tmod (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1]))))) := by
  rw [bmk_tma_unswizzle_buf1_grp tid copy_700000_0 4 64 H.htid_lo H.htid_hi H.h_copy_700000_0_lo H.h_copy_700000_0_hi (by decide) (by decide) (by decide)]
  recon_stage_normal

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    ((e_state [((((toSigned .w32 (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + tid), (((((toSigned .w32 (((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ)))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) * (128 : ℤ)) + copy_700000_0) + (112 : ℤ))]) + (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (p_0), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (((max (((min ((((p_0 * (8 : ℤ)) - (j_0 * (8 : ℤ))) % (4294967296 : ℤ))) ((8 : ℤ))) % (4294967296 : ℤ))) ((1 : ℤ))) % (4294967296 : ℤ))), (∑ j_2 ∈ Finset.Ico ((0 : ℤ)) ((64 : ℤ)), ((e_input_a [j_0, (((cut_68 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + tid), ((j_1 * (64 : ℤ)) + j_2)]) * (e_input_b [j_0, ((((cut_66 (((((ctaidZ * (140737488355328 : ℤ)) + ctaidX) + (ctaidY * (2147483648 : ℤ))) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + copy_700000_0) + (112 : ℤ)), ((j_1 * (64 : ℤ)) + j_2)])))))) =
    ((e_state [((toSigned .w32 ((((cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((128 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), ((toSigned .w32 (((((cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (96 : ℤ)) + ((Int.tmod (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ))]) + (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_S), (∑ j_1 ∈ Finset.Ico ((0 : ℤ)) (e_sz_K), ((e_input_a [j_0, ((toSigned .w32 ((((cut_68 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((128 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1]) * (e_input_b [j_0, ((toSigned .w32 (((((cut_66 ((((ctaidZ * (140737488355328 : ℤ)) + ((ctaidY * (2147483648 : ℤ)) + ctaidX)) % (18446744073709551616 : ℤ))) ((0 : ℤ))) * (128 : ℤ)) + (96 : ℤ)) + ((Int.tmod (((Int.tdiv (((((((BitVec.ofNat 32 (((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (4096 : ℤ)) + (((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ))) + ((((BitVec.ofNat 32 ((((((BitVec.ofNat 32 ((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 112)).toNat : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((64 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) + (16384 : ℤ)) + ((((((copy_700000_0) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy_700000_0) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ)) + (-16384 : ℤ)) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)), j_1]))))) :=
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
  let n15 : SymTerm := SymTerm.const (112)
  let n16 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.copyIndex 700000 0)
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n16 n2
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n15 n17
  let n19 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n20 : SymTerm := SymTerm.const (47)
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n19 n20
  let n22 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n21 n22
  let n24 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n25 : SymTerm := SymTerm.const (31)
  let n26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n24 n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n23 n26
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 66 (PtxSem.Semantics.Width.w32)) n27 n0
  let n29 : SymTerm := SymTerm.const (128)
  let n30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n28 n29
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n18 n30
  let n32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n4 n0
  let n33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n31 n32
  let n34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n14 n33
  let n35 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.b" (PtxSem.Symbolic.SpecElemTy.real)) n34
  let n36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 68 (PtxSem.Semantics.Width.w32)) n27 n0
  let n37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n36 n29
  let n38 : SymTerm := SymTerm.const (32)
  let n39 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n39 n25
  let n41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n38 n40
  let n42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n37 n41
  let n43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n42 n32
  let n44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n14 n43
  let n45 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.a" (PtxSem.Symbolic.SpecElemTy.real)) n44
  let n46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n35 n45
  let n47 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n13 n46
  let n48 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n1 n47
  let n49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n31 n0
  let n50 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n42 n49
  let n51 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "state" (PtxSem.Symbolic.SpecElemTy.real)) n50
  let n52 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.add)) n48 n51
  n52

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "sz.S" (PtxSem.Symbolic.SpecElemTy.nat)) n0
  let n2 : SymTerm := SymTerm.const (512)
  let n3 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 1)
  let n4 : SymTerm := SymTerm.const (112)
  let n5 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.copyIndex 700000 0)
  let n6 : SymTerm := SymTerm.const (3)
  let n7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n5 n6
  let n8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n4 n7
  let n9 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n10 : SymTerm := SymTerm.const (47)
  let n11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n9 n10
  let n12 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n11 n12
  let n14 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n15 : SymTerm := SymTerm.const (31)
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n14 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w64 }) n13 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 66 (PtxSem.Semantics.Width.w32)) n17 n0
  let n19 : SymTerm := SymTerm.const (128)
  let n20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n18 n19
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) n8 n20
  let n22 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n22 n0
  let n24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n21 n23
  let n25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n3 n24
  let n26 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.b" (PtxSem.Symbolic.SpecElemTy.real)) n25
  let n27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.cutValue 68 (PtxSem.Semantics.Width.w32)) n17 n0
  let n28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n27 n19
  let n29 : SymTerm := SymTerm.const (32)
  let n30 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.tid)
  let n31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) n30 n15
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

end DeepGEMM.sm100_bmn_bnk_mn_gemm_impl.sm100_8d39e869b6.Functional.Write3.Site492_G3
