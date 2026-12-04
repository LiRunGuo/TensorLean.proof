import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! Auto-generated Layer-1 proof reconstruction from `Check.Cert.RewriteCert`.
- Goal: `final_values 0 write 7 (site 396): by rewriting` (element 0)
- Outcome: `equalBy`, CTA bits: 8, lifted cells: 16
- Kernel steps: 23, Spec steps: 7, Join steps: 0
- Replay plan: 18 obligations, 3 condRules, 3 kernel stages, 6 spec stages -/

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_pr.sm100_8244a92ccb.Functional.Write7_Site396_E0
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Goal Environment & Context Hypotheses -/

/-- Bundled certificate context hypotheses (elaborated once, unpacked in O(1) via `cases H`). -/
structure CertHyps
    (ctaidZ ctaidX tid ctaidY p_24 p_40 p_32 p_0 p_48 p_72 p_88 p_80 p_8 p_20 p_16 p_12 nctaidX nctaidY nctaidZ p_104 p_224 ntidX : ℤ)
    (e_input_mdO : List ℤ → ℝ)
    (e_input_mO : List ℤ → ℝ)
    (e_sz_Dv : ℤ)
    (e_sz_B : ℤ)
    (e_sz_H : ℤ)
    (e_sz_seqlen_q : List ℤ → ℤ) : Prop where
  h_e_sz_Dv_nonneg : (0 : ℤ) ≤ e_sz_Dv
  h_e_sz_B_nonneg : (0 : ℤ) ≤ e_sz_B
  h_e_sz_H_nonneg : (0 : ℤ) ≤ e_sz_H
  h_e_sz_seqlen_q_nonneg : ∀ xs, (0 : ℤ) ≤ e_sz_seqlen_q xs
  htid_lo : (0 : ℤ) ≤ tid
  htid_hi : tid < (256 : ℤ)
  htid_lt_ntidX : tid < ntidX
  htid_guard : tid % (16 : ℤ) = (0 : ℤ)
  h_ctaidZ_lo : (0 : ℤ) ≤ ctaidZ
  h_ctaidZ_hi : ctaidZ < (65536 : ℤ)
  h_ctaidZ_lt_nctaidZ : ctaidZ < nctaidZ
  h_ctaidX_lo : (0 : ℤ) ≤ ctaidX
  h_ctaidX_hi : ctaidX < (2147483648 : ℤ)
  h_ctaidX_lt_nctaidX : ctaidX < nctaidX
  h_ctaidY_lo : (0 : ℤ) ≤ ctaidY
  h_ctaidY_hi : ctaidY < (65536 : ℤ)
  h_ctaidY_lt_nctaidY : ctaidY < nctaidY
  h_p_24_lo : (0 : ℤ) ≤ p_24
  h_p_24_hi : p_24 < (18446744073709551616 : ℤ)
  h_p_40_lo : (0 : ℤ) ≤ p_40
  h_p_40_hi : p_40 < (18446744073709551616 : ℤ)
  h_p_32_lo : (0 : ℤ) ≤ p_32
  h_p_32_hi : p_32 < (18446744073709551616 : ℤ)
  h_p_0_lo : (0 : ℤ) ≤ p_0
  h_p_0_hi : p_0 < (18446744073709551616 : ℤ)
  h_p_48_lo : (0 : ℤ) ≤ p_48
  h_p_48_hi : p_48 < (18446744073709551616 : ℤ)
  h_p_72_lo : (0 : ℤ) ≤ p_72
  h_p_72_hi : p_72 < (18446744073709551616 : ℤ)
  h_p_88_lo : (0 : ℤ) ≤ p_88
  h_p_88_hi : p_88 < (18446744073709551616 : ℤ)
  h_p_80_lo : (0 : ℤ) ≤ p_80
  h_p_80_hi : p_80 < (18446744073709551616 : ℤ)
  h_p_8_lo : (0 : ℤ) ≤ p_8
  h_p_8_hi : p_8 < (4294967296 : ℤ)
  h_p_20_lo : (0 : ℤ) ≤ p_20
  h_p_20_hi : p_20 < (4294967296 : ℤ)
  h_p_16_lo : (0 : ℤ) ≤ p_16
  h_p_16_hi : p_16 < (4294967296 : ℤ)
  h_p_12_lo : (0 : ℤ) ≤ p_12
  h_p_12_hi : p_12 < (4294967296 : ℤ)
  h_nctaidX_lo : (1 : ℤ) ≤ nctaidX
  h_nctaidX_hi : nctaidX < (2147483648 : ℤ)
  h_nctaidY_lo : (1 : ℤ) ≤ nctaidY
  h_nctaidY_hi : nctaidY < (65536 : ℤ)
  h_nctaidZ_lo : (1 : ℤ) ≤ nctaidZ
  h_nctaidZ_hi : nctaidZ < (65536 : ℤ)
  h_p_104_lo : (0 : ℤ) ≤ p_104
  h_p_104_hi : p_104 < (4294967296 : ℤ)
  h_p_224_lo : (0 : ℤ) ≤ p_224
  h_p_224_hi : p_224 < (4294967296 : ℤ)
  h_ntidX_lo : (1 : ℤ) ≤ ntidX
  h_ntidX_hi : ntidX < (2147483648 : ℤ)
  h_guard_0 : (¬ (((((BitVec.ofNat 32 ((((tid * (8 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) &&& (BitVec.ofNat 32 120)).toNat : ℤ)) ≠ (0 : ℤ)))
  h_inView_0 : ((0 : ℤ) ≤ ctaidZ)
  h_inView_1 : (ctaidZ < e_sz_B)
  h_inView_2 : ((0 : ℤ) ≤ ctaidY)
  h_inView_3 : (ctaidY < e_sz_H)
  h_inView_4 : ((0 : ℤ) ≤ (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)))
  h_inView_5 : ((((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) < (e_sz_seqlen_q [ctaidZ]))
  h_pre_0 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_B), ((toSigned .w32 ((p_8) % (4294967296 : ℤ))) = (e_sz_seqlen_q [j_0])))
  h_pre_1 : ((toSigned .w32 ((p_20) % (4294967296 : ℤ))) = e_sz_B)
  h_pre_2 : ((toSigned .w32 ((p_16) % (4294967296 : ℤ))) = e_sz_H)
  h_pre_3 : ((toSigned .w32 ((p_12) % (4294967296 : ℤ))) = e_sz_Dv)
  h_pre_4 : (∀ j_0 ∈ Finset.Ico ((0 : ℤ)) ((3 : ℤ)), (if (j_0 = (0 : ℤ)) then (nctaidX = ((((toSigned .w32 ((p_8) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ))) else (if ((¬ (j_0 = (0 : ℤ))) ∧ (j_0 = (1 : ℤ))) then (nctaidY = (toSigned .w32 ((p_16) % (4294967296 : ℤ)))) else (nctaidZ = (toSigned .w32 ((p_20) % (4294967296 : ℤ)))))))
  h_pre_5 : (e_sz_Dv ≤ (128 : ℤ))
  h_pre_6 : (e_sz_Dv = (128 : ℤ))
  h_pre_7 : ((p_0 % (16 : ℤ)) = (0 : ℤ))
  h_pre_8 : ((p_48 % (16 : ℤ)) = (0 : ℤ))
  h_pre_9 : (((toSigned .w64 ((p_24) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_10 : (((toSigned .w64 ((p_32) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_11 : (((toSigned .w64 ((p_72) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_12 : (((toSigned .w64 ((p_80) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_13 : (((toSigned .w64 ((p_40) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_14 : (((toSigned .w64 ((p_88) % (18446744073709551616 : ℤ))) % (8 : ℤ)) = (0 : ℤ))
  h_pre_15 : ((toSigned .w32 ((p_104) % (4294967296 : ℤ))) = (((((toSigned .w32 ((p_8) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ)) * (128 : ℤ)))
  h_pre_16 : ((toSigned .w32 ((p_224) % (4294967296 : ℤ))) = ((((((toSigned .w32 ((p_8) % (4294967296 : ℤ))) + (128 : ℤ)) - (1 : ℤ)) / (128 : ℤ)) * (128 : ℤ)) * (128 : ℤ)))
  h_pre_17 : (ntidX = (256 : ℤ))

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable
  {ctaidZ ctaidX tid ctaidY p_24 p_40 p_32 p_0 p_48 p_72 p_88 p_80 p_8 p_20 p_16 p_12 nctaidX nctaidY nctaidZ p_104 p_224 ntidX : ℤ}
  {e_input_mdO : List ℤ → ℝ}
  {e_input_mO : List ℤ → ℝ}
  {e_sz_Dv : ℤ}
  {e_sz_B : ℤ}
  {e_sz_H : ℤ}
  {e_sz_seqlen_q : List ℤ → ℤ}
  (H : CertHyps ctaidZ ctaidX tid ctaidY p_24 p_40 p_32 p_0 p_48 p_72 p_88 p_80 p_8 p_20 p_16 p_12 nctaidX nctaidY nctaidZ p_104 p_224 ntidX e_input_mdO e_input_mO e_sz_Dv e_sz_B e_sz_H e_sz_seqlen_q)
include H

/-! ## 2. Deduplicated Side-Condition Lemmas -/

/-- LiftedCell #0: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_0 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) :
    (((((((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_24) + ((p_40 * ((ctaidZ) % (4294967296 : ℤ))) + ((p_32 * ((ctaidY) % (4294967296 : ℤ))) + (j_0 * (8 : ℤ))))) * (2 : ℤ)) + p_0) + (14 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((p_0 + ((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_24) * (2 : ℤ))) + (j_0 * (16 : ℤ))) + ((ctaidY * p_32) * (2 : ℤ))) + ((ctaidZ * p_40) * (2 : ℤ))) + (14 : ℤ))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- LiftedCell #1: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_1 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) :
    ((((p_48 + (((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_72) + (((p_88 * ((ctaidZ) % (4294967296 : ℤ))) + (p_80 * ((ctaidY) % (4294967296 : ℤ)))) + (j_0 * (8 : ℤ)))) * (2 : ℤ))) + (14 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((p_48 + ((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_72) * (2 : ℤ))) + (j_0 * (16 : ℤ))) + ((ctaidY * p_80) * (2 : ℤ))) + ((ctaidZ * p_88) * (2 : ℤ))) + (14 : ℤ))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- LiftedCell #2: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_2 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) :
    (((((((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_24) + ((p_40 * ((ctaidZ) % (4294967296 : ℤ))) + ((p_32 * ((ctaidY) % (4294967296 : ℤ))) + (j_0 * (8 : ℤ))))) * (2 : ℤ)) + p_0) + (12 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((p_0 + ((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_24) * (2 : ℤ))) + (j_0 * (16 : ℤ))) + ((ctaidY * p_32) * (2 : ℤ))) + ((ctaidZ * p_40) * (2 : ℤ))) + (12 : ℤ))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- LiftedCell #3: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_3 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) :
    ((((p_48 + (((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_72) + (((p_88 * ((ctaidZ) % (4294967296 : ℤ))) + (p_80 * ((ctaidY) % (4294967296 : ℤ)))) + (j_0 * (8 : ℤ)))) * (2 : ℤ))) + (12 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((p_48 + ((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_72) * (2 : ℤ))) + (j_0 * (16 : ℤ))) + ((ctaidY * p_80) * (2 : ℤ))) + ((ctaidZ * p_88) * (2 : ℤ))) + (12 : ℤ))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- LiftedCell #4: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_4 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) :
    (((((((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_24) + ((p_40 * ((ctaidZ) % (4294967296 : ℤ))) + ((p_32 * ((ctaidY) % (4294967296 : ℤ))) + (j_0 * (8 : ℤ))))) * (2 : ℤ)) + p_0) + (10 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((p_0 + ((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_24) * (2 : ℤ))) + (j_0 * (16 : ℤ))) + ((ctaidY * p_32) * (2 : ℤ))) + ((ctaidZ * p_40) * (2 : ℤ))) + (10 : ℤ))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- LiftedCell #5: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_5 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) :
    ((((p_48 + (((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_72) + (((p_88 * ((ctaidZ) % (4294967296 : ℤ))) + (p_80 * ((ctaidY) % (4294967296 : ℤ)))) + (j_0 * (8 : ℤ)))) * (2 : ℤ))) + (10 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((p_48 + ((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_72) * (2 : ℤ))) + (j_0 * (16 : ℤ))) + ((ctaidY * p_80) * (2 : ℤ))) + ((ctaidZ * p_88) * (2 : ℤ))) + (10 : ℤ))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- LiftedCell #6: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_6 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) :
    (((((((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_24) + ((p_40 * ((ctaidZ) % (4294967296 : ℤ))) + ((p_32 * ((ctaidY) % (4294967296 : ℤ))) + (j_0 * (8 : ℤ))))) * (2 : ℤ)) + p_0) + (8 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((p_0 + ((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_24) * (2 : ℤ))) + (j_0 * (16 : ℤ))) + ((ctaidY * p_32) * (2 : ℤ))) + ((ctaidZ * p_40) * (2 : ℤ))) + (8 : ℤ))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- LiftedCell #7: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_7 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) :
    ((((p_48 + (((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_72) + (((p_88 * ((ctaidZ) % (4294967296 : ℤ))) + (p_80 * ((ctaidY) % (4294967296 : ℤ)))) + (j_0 * (8 : ℤ)))) * (2 : ℤ))) + (8 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((p_48 + ((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_72) * (2 : ℤ))) + (j_0 * (16 : ℤ))) + ((ctaidY * p_80) * (2 : ℤ))) + ((ctaidZ * p_88) * (2 : ℤ))) + (8 : ℤ))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- LiftedCell #8: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_8 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) :
    (((((((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_24) + ((p_40 * ((ctaidZ) % (4294967296 : ℤ))) + ((p_32 * ((ctaidY) % (4294967296 : ℤ))) + (j_0 * (8 : ℤ))))) * (2 : ℤ)) + p_0) + (6 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((p_0 + ((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_24) * (2 : ℤ))) + (j_0 * (16 : ℤ))) + ((ctaidY * p_32) * (2 : ℤ))) + ((ctaidZ * p_40) * (2 : ℤ))) + (6 : ℤ))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- LiftedCell #9: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_9 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) :
    ((((p_48 + (((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_72) + (((p_88 * ((ctaidZ) % (4294967296 : ℤ))) + (p_80 * ((ctaidY) % (4294967296 : ℤ)))) + (j_0 * (8 : ℤ)))) * (2 : ℤ))) + (6 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((p_48 + ((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_72) * (2 : ℤ))) + (j_0 * (16 : ℤ))) + ((ctaidY * p_80) * (2 : ℤ))) + ((ctaidZ * p_88) * (2 : ℤ))) + (6 : ℤ))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- LiftedCell #10: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_10 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) :
    (((((((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_24) + ((p_40 * ((ctaidZ) % (4294967296 : ℤ))) + ((p_32 * ((ctaidY) % (4294967296 : ℤ))) + (j_0 * (8 : ℤ))))) * (2 : ℤ)) + p_0) + (4 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((p_0 + ((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_24) * (2 : ℤ))) + (j_0 * (16 : ℤ))) + ((ctaidY * p_32) * (2 : ℤ))) + ((ctaidZ * p_40) * (2 : ℤ))) + (4 : ℤ))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- LiftedCell #11: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_11 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) :
    ((((p_48 + (((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_72) + (((p_88 * ((ctaidZ) % (4294967296 : ℤ))) + (p_80 * ((ctaidY) % (4294967296 : ℤ)))) + (j_0 * (8 : ℤ)))) * (2 : ℤ))) + (4 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((p_48 + ((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_72) * (2 : ℤ))) + (j_0 * (16 : ℤ))) + ((ctaidY * p_80) * (2 : ℤ))) + ((ctaidZ * p_88) * (2 : ℤ))) + (4 : ℤ))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- LiftedCell #12: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_12 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) :
    (((((((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_24) + ((p_40 * ((ctaidZ) % (4294967296 : ℤ))) + ((p_32 * ((ctaidY) % (4294967296 : ℤ))) + (j_0 * (8 : ℤ))))) * (2 : ℤ)) + p_0) + (2 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((p_0 + ((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_24) * (2 : ℤ))) + (j_0 * (16 : ℤ))) + ((ctaidY * p_32) * (2 : ℤ))) + ((ctaidZ * p_40) * (2 : ℤ))) + (2 : ℤ))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- LiftedCell #13: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_13 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) :
    ((((p_48 + (((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_72) + (((p_88 * ((ctaidZ) % (4294967296 : ℤ))) + (p_80 * ((ctaidY) % (4294967296 : ℤ)))) + (j_0 * (8 : ℤ)))) * (2 : ℤ))) + (2 : ℤ))) % (18446744073709551616 : ℤ)) = (((((((p_48 + ((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_72) * (2 : ℤ))) + (j_0 * (16 : ℤ))) + ((ctaidY * p_80) * (2 : ℤ))) + ((ctaidZ * p_88) * (2 : ℤ))) + (2 : ℤ))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- LiftedCell #14: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_14 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) :
    ((((((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_24) + ((p_40 * ((ctaidZ) % (4294967296 : ℤ))) + ((p_32 * ((ctaidY) % (4294967296 : ℤ))) + (j_0 * (8 : ℤ))))) * (2 : ℤ)) + p_0)) % (18446744073709551616 : ℤ)) = ((((((p_0 + ((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_24) * (2 : ℤ))) + (j_0 * (16 : ℤ))) + ((ctaidY * p_32) * (2 : ℤ))) + ((ctaidZ * p_40) * (2 : ℤ)))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- LiftedCell #15: kernel cell address = spec layout address (mod 2^64) -/
private lemma obl_cell_15 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (16 : ℤ)) :
    (((p_48 + (((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_72) + (((p_88 * ((ctaidZ) % (4294967296 : ℤ))) + (p_80 * ((ctaidY) % (4294967296 : ℤ)))) + (j_0 * (8 : ℤ)))) * (2 : ℤ)))) % (18446744073709551616 : ℤ)) = ((((((p_48 + ((((((BitVec.ofNat 64 ((((((BitVec.ofNat 64 ((((ctaidX * (128 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ))) % (18446744073709551616 : ℤ)).toNat) ||| (BitVec.ofNat 64 (((112 : ℤ)) % (18446744073709551616 : ℤ)).toNat)).toNat : ℤ)) * p_72) * (2 : ℤ))) + (j_0 * (16 : ℤ))) + ((ctaidY * p_80) * (2 : ℤ))) + ((ctaidZ * p_88) * (2 : ℤ)))) % (18446744073709551616 : ℤ)) := by
  recon_cert_int

/-- Rule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma obl_rule_18 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (128 : ℤ)) :
    (((0 : ℤ) ≤ (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) ∧ ((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) < (16 : ℤ))) := by
  recon_cert_int

/-- Spec-to-kernel spelling alignment -/
private lemma obl_align_20 :
    ((((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)) = ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ)))) := by
  recon_cert_int

/-! ## 2b. Per-Rule Local Rewrite Lemmas (`condRule` replay) -/

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_0 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (128 : ℤ)) :
    ((e_input_mdO [ctaidZ, (((ctaidX * (128 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)), ctaidY, j_0]) = (e_input_mdO [ctaidZ, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidY, j_0])) := by
  recon_rule_step

/-- CondRule (kernel): "an element's index of the reductions' bits, its bits read exactly" [Nat.eq_of_testBit_eq: a number its bits', each bit a polynomial over GF(2) of the variables' bits (c] -/
private lemma rule_step_1 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (128 : ℤ)) :
    ((e_input_mO [ctaidZ, (((ctaidX * (128 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)), ctaidY, j_0]) = (e_input_mO [ctaidZ, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidY, j_0])) := by
  recon_rule_step

/-- CondRule (kernel): "an integer's low bits where it is below them, the integer" [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt: x < 2^n → x &&& (2^n - 1) = x = Σ_{i < n} 2^i x.te] -/
private lemma rule_step_2 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (128 : ℤ)) :
    ((((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)) = (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) := by
  recon_rule_step [obl_rule_18 H j_0 h_j_0_lo h_j_0_hi]

/-! ## 3. Per-Stage Replay & Milestone Equivalences -/

/-- Kernel stage 0: `norm.r0.init` -/
private lemma stage_k_0 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mO [ctaidZ, (((ctaidX * (128 : ℤ)) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + (112 : ℤ)), ctaidY, j_0]) * (e_input_mdO [ctaidZ, (((ctaidX * (128 : ℤ)) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + (112 : ℤ)), ctaidY, j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mdO [ctaidZ, (((ctaidX * (128 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)), ctaidY, j_0]) * (e_input_mO [ctaidZ, (((ctaidX * (128 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)), ctaidY, j_0]))) := by
  recon_stage_normal

/-- Kernel stage 1: `norm.r0.a.rules_cf` -/
private lemma stage_k_1 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mdO [ctaidZ, (((ctaidX * (128 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)), ctaidY, j_0]) * (e_input_mO [ctaidZ, (((ctaidX * (128 : ℤ)) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) + (112 : ℤ)), ctaidY, j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mdO [ctaidZ, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidY, j_0]) * (e_input_mO [ctaidZ, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidY, j_0]))) := by
  recon_apply_rules [rule_step_0 H, rule_step_1 H]

/-- Kernel stage 2: `norm.r0.a.normal_cf` -/
private lemma stage_k_2 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mdO [ctaidZ, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidY, j_0]) * (e_input_mO [ctaidZ, (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)) + (112 : ℤ)) + (ctaidX * (128 : ℤ))), ctaidY, j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mdO [ctaidZ, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidY, j_0]) * (e_input_mO [ctaidZ, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidY, j_0]))) := by
  recon_stage_normal

/-- Milestone: rolled kernel (`kl`) equals normalized kernel (`normKernel`) by per-stage replay. -/
theorem milestone_kl_eq_normK :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mO [ctaidZ, (((ctaidX * (128 : ℤ)) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + (112 : ℤ)), ctaidY, j_0]) * (e_input_mdO [ctaidZ, (((ctaidX * (128 : ℤ)) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + (112 : ℤ)), ctaidY, j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mdO [ctaidZ, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidY, j_0]) * (e_input_mO [ctaidZ, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidY, j_0]))) :=
  (stage_k_0 H).trans ((stage_k_1 H).trans (stage_k_2 H))

/-- Milestone: normalized kernel (`normKernel`) equals normalized spec (`normSpec`). -/
theorem milestone_normK_eq_normS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mdO [ctaidZ, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidY, j_0]) * (e_input_mO [ctaidZ, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidY, j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mdO [ctaidZ, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidY, j_0]) * (e_input_mO [ctaidZ, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidY, j_0]))) := by
  rfl

/-- Spec stage 0: `spec.pre` -/
private lemma stage_s_0 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_mdO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]) * (e_input_mO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]))) - (((0 : ℤ)) : ℝ)) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_mdO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((((((tid) % (4294967296 : ℤ))) / (16 : ℤ)) * (16 : ℤ))) / (16 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]) * (e_input_mO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((((((tid) % (4294967296 : ℤ))) / (16 : ℤ)) * (16 : ℤ))) / (16 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]))) - (((0 : ℤ)) : ℝ)) := by
  recon_stage_normal

/-- Spec stage 1: `specPrep` -/
private lemma stage_s_1 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_mdO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((((((tid) % (4294967296 : ℤ))) / (16 : ℤ)) * (16 : ℤ))) / (16 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]) * (e_input_mO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((((((tid) % (4294967296 : ℤ))) / (16 : ℤ)) * (16 : ℤ))) / (16 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]))) - (((0 : ℤ)) : ℝ)) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mdO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((((((tid) % (4294967296 : ℤ))) / (16 : ℤ)) * (16 : ℤ))) / (16 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]) * (e_input_mO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((((((tid) % (4294967296 : ℤ))) / (16 : ℤ)) * (16 : ℤ))) / (16 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]))) - (((0 : ℤ)) : ℝ)) := by
  recon_stage_normal

/-- Spec stage 2: `spec.initNorm` -/
private lemma stage_s_2 :
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mdO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((((((tid) % (4294967296 : ℤ))) / (16 : ℤ)) * (16 : ℤ))) / (16 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]) * (e_input_mO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((((((tid) % (4294967296 : ℤ))) / (16 : ℤ)) * (16 : ℤ))) / (16 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]))) - (((0 : ℤ)) : ℝ)) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mdO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]) * (e_input_mO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]))) := by
  recon_stage_normal

/-- Spec stage 3: `norm.r0.a.rules0` -/
private lemma stage_s_3 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mdO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]) * (e_input_mO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mdO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]) * (e_input_mO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]))) := by
  recon_apply_rules [rule_step_2 H]

/-- Spec stage 4: `norm.r0.a.normal0` -/
private lemma stage_s_4 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mdO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]) * (e_input_mO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mdO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]) * (e_input_mO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]))) := by
  recon_stage_normal

/-- Spec stage 5: `align` -/
private lemma stage_s_5 :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mdO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]) * (e_input_mO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mdO [ctaidZ, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidY, j_0]) * (e_input_mO [ctaidZ, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidY, j_0]))) := by
  recon_apply_align [obl_align_20 H]

/-- Milestone: normalized spec (`normSpec`) equals raw spec (`rawSpec`) by per-stage replay. -/
theorem milestone_normS_eq_rawS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mdO [ctaidZ, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidY, j_0]) * (e_input_mO [ctaidZ, ((ctaidX * (128 : ℤ)) + (((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ))) % (18446744073709551616 : ℤ))), ctaidY, j_0]))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_mdO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]) * (e_input_mO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]))) - (((0 : ℤ)) : ℝ)) :=
  ((stage_s_0 H).trans ((stage_s_1 H).trans ((stage_s_2 H).trans ((stage_s_3 H).trans ((stage_s_4 H).trans (stage_s_5 H)))))).symm

/-- End-to-end pure-math equivalence from rolled kernel (`kl`) to raw spec (`rawSpec`). -/
theorem milestone_kl_eq_rawS :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((128 : ℤ)), ((e_input_mO [ctaidZ, (((ctaidX * (128 : ℤ)) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + (112 : ℤ)), ctaidY, j_0]) * (e_input_mdO [ctaidZ, (((ctaidX * (128 : ℤ)) + (((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) + (112 : ℤ)), ctaidY, j_0]))) =
    ((∑ j_0 ∈ Finset.Ico ((0 : ℤ)) (e_sz_Dv), ((e_input_mdO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]) * (e_input_mO [ctaidZ, (((ctaidX * (128 : ℤ)) + ((112 : ℤ) + (((((tid) / (16 : ℤ)) % (18446744073709551616 : ℤ))) % (16 : ℤ)))) % (18446744073709551616 : ℤ)), ctaidY, j_0]))) - (((0 : ℤ)) : ℝ)) :=
  (milestone_kl_eq_normK H).trans ((milestone_normK_eq_normS H).trans (milestone_normS_eq_rawS H))

end CertProof

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.const (128)
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n3 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n3 n1
  let n5 : SymTerm := SymTerm.const (112)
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
  let n13 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n14 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n14 n0
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n13 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n2 n17
  let n19 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.mdO" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n20 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.mO" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n19 n20
  let n22 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n1 n21
  n22

def termNormSpec : SymTerm :=
  let n0 : SymTerm := SymTerm.const (0)
  let n1 : SymTerm := SymTerm.const (128)
  let n2 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidZ))
  let n3 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))
  let n4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) n3 n1
  let n5 : SymTerm := SymTerm.const (112)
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
  let n13 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidY))
  let n14 : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.bound 0)
  let n15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n14 n0
  let n16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n13 n15
  let n17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n12 n16
  let n18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.idxCons) n2 n17
  let n19 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.mdO" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n20 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.specElem "input.mO" (PtxSem.Symbolic.SpecElemTy.real)) n18
  let n21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.real (PtxSem.Symbolic.RBin.mul)) n19 n20
  let n22 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.reduce (PtxSem.Symbolic.RedOp.radd) 0) n0 n1 n21
  n22

/-- Exact structural identity on `SymTerm.denote` between normalized kernel and spec. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp) :
    termNormKernel.denote I [] = termNormSpec.denote I [] := rfl

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_pr.sm100_8244a92ccb.Functional.Write7_Site396_E0
