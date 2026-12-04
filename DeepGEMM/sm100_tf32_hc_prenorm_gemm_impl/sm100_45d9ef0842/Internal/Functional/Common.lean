import Reconstruct.CertTactic

set_option maxHeartbeats 800000

/-! # Shared Mathematical Lemmas for `sm100_tf32_hc_prenorm_gemm`

Pure mathematical identities shared across the 50 reconstructed `final_values` certificates of
DeepGEMM's SM100 TF32 Hyper-Connections pre-norm GEMM kernel (`sm100_tf32_hc_prenorm_gemm_impl`):

1. **Symbolic SM100 128B TMA Swizzle-Unswizzle Algebra** (proved symbolically via
   `nat_xor_disjoint_field` with zero case splits):
   - `hc_tma_unswizzle_0` (site 669, group offset 0)
   - `hc_tma_unswizzle_grp` (sites 682–747, group offset `c = 16 * grp`, `1 ≤ grp ≤ 6`)
   - `hc_tma_unswizzle_7` (site 760, group offset `112`, bitwise-complement sum)
2. **6-Stage SM100 Tensor-Core Pipeline `j_0 ∈ [0, 4096)` Algebra** (proved once via a single
   32-case quotient reduction `q = j_0 / 128 ∈ [0, 32)`):
   - Stage-slot table affine identity (`16384 * _s0`),
   - Pipeline selector affine identities (`2 * _s0 + 1` and `(j_0 / 64) % 2`),
   - 6-stage `K = 4096` index permutation identities (`obl_rule_75` / `obl_rule_105` and
     pre-rewrite `Int.tdiv`/`Int.tmod` stage bodies).
-/

namespace DeepGEMM.sm100_tf32_hc_prenorm_gemm_impl.sm100_45d9ef0842.Functional.Common
open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open scoped Classical

/-! ## 1. Symbolic SM100 128B TMA Swizzle-Unswizzle Algebra -/

private theorem nat_xor_shift4_lt {s g : Nat} (hs : s < 8) (hg : g < 8) :
    (s * 16) ^^^ (g * 16) = (s ^^^ g) * 16 ∧ (s ^^^ g) < 8 := by
  have h1 : (s * 16) ^^^ (g * 16) = (s ^^^ g) * 16 := by
    have := nat_xor_disjoint_field (k := 4) (m := 3) (a := 0) (s := s) (t := g) (c := 0)
      (by decide) hs hg
    simpa [Nat.mul_comm] using this
  have h2 : s ^^^ g < 8 := Nat.xor_lt_two_pow (n := 3) hs hg
  exact ⟨h1, h2⟩

private theorem nat_xor_complement_7 {s : Nat} (hs : s < 8) :
    (s ^^^ 7) + s = 7 := by
  have h : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem bitvec32_xor_toNat_int {x y : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x < 4294967296) (hy0 : 0 ≤ y) (hy1 : y < 4294967296) :
    ((BitVec.ofNat 32 x.toNat ^^^ BitVec.ofNat 32 y.toNat).toNat : ℤ) =
      ((x.toNat ^^^ y.toNat : Nat) : ℤ) := by
  have hxn : x.toNat < 4294967296 := by omega
  have hyn : y.toNat < 4294967296 := by omega
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat]
  rw [show (2 ^ 32 : Nat) = 4294967296 by decide, Nat.mod_eq_of_lt hxn, Nat.mod_eq_of_lt hyn]

private theorem copy_pack_eq {copy : ℤ} (hc0 : 0 ≤ copy) (hc1 : copy < 4) :
    ((((copy % 4) % 2) * 4) + ((((copy % 4) / 2) % 2) * 8)) = 4 * copy := by
  omega

/-- Symbolic unswizzle for site 669 (`grp = 0`, no inner XOR). -/
theorem hc_tma_unswizzle_0 (tid copy : ℤ)
    (ht0 : 0 ≤ tid) (ht1 : tid < 256) (hc0 : 0 ≤ copy) (hc1 : copy < 4) :
    (((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + (((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + (((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ) =
    128 * (16 * (tid / 32) + tid % 32) + 4 * copy := by
  have htmod : Int.tmod tid 32 = tid % 32 := int_tmod_eq_emod_of_nonneg ht0 (by decide)
  rw [htmod, copy_pack_eq hc0 hc1]; clear htmod
  have h1 : (tid / 32) % 4294967296 = tid / 32 := Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : (tid % 32) % 4294967296 = tid % 32 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1, h2]; clear h1 h2
  set base : ℤ := (tid / 32) * 2048 + (tid % 32 * 128 + (tid % 32) % 8 * 16) + 4 * copy
  have hb0 : 0 ≤ base := by omega
  have hb1 : base < 4294967296 := by omega
  have hbmod : base % 4294967296 = base := Int.emod_eq_of_lt hb0 hb1
  have hdiv : base / 128 = 16 * (tid / 32) + tid % 32 := by omega
  have hrow : (base / 128) % 8 * 16 = (tid % 32) % 8 * 16 := by rw [hdiv]; omega
  have hs0 : 0 ≤ (tid % 32) % 8 * 16 := by omega
  have hs1 : (tid % 32) % 8 * 16 < 4294967296 := by omega
  have hsmod : ((tid % 32) % 8 * 16) % 4294967296 = (tid % 32) % 8 * 16 := Int.emod_eq_of_lt hs0 hs1
  rw [hbmod, hbmod, hrow, hsmod, hsmod, bitvec32_xor_toNat_int hb0 hb1 hs0 hs1]
  have hbaseN : base.toNat =
      2 ^ (4 + 3) * (16 * (tid / 32) + tid % 32).toNat + 2 ^ 4 * ((tid % 32) % 8).toNat + (4 * copy).toNat := by
    omega
  have hsN : ((tid % 32) % 8 * 16).toNat = 2 ^ 4 * ((tid % 32) % 8).toNat := by omega
  rw [hbaseN, hsN]
  have hxor := nat_xor_disjoint_field (k := 4) (m := 3)
    (a := (16 * (tid / 32) + tid % 32).toNat)
    (s := ((tid % 32) % 8).toNat)
    (t := ((tid % 32) % 8).toNat)
    (c := (4 * copy).toNat) (by omega) (by omega) (by omega)
  rw [hxor, Nat.xor_self]
  omega

/-- Symbolic unswizzle for sites 682–747 (`1 ≤ grp ≤ 6`, inner XOR `c = 16 * grp`, outer XOR). -/
theorem hc_tma_unswizzle_grp (tid copy grp c : ℤ)
    (ht0 : 0 ≤ tid) (ht1 : tid < 256) (hc0 : 0 ≤ copy) (hc1 : copy < 4)
    (hg0 : 0 ≤ grp) (hg1 : grp < 8) (hceq : c = 16 * grp) :
    (((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((c)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((c)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ) =
    128 * (16 * (tid / 32) + tid % 32) + 16 * grp + 4 * copy := by
  subst hceq
  have htmod : Int.tmod tid 32 = tid % 32 := int_tmod_eq_emod_of_nonneg ht0 (by decide)
  rw [htmod, copy_pack_eq hc0 hc1]; clear htmod
  have h1 : (tid / 32) % 4294967296 = tid / 32 := Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : (tid % 32) % 4294967296 = tid % 32 := Int.emod_eq_of_lt (by omega) (by omega)
  have hs0 : 0 ≤ (tid % 32) % 8 * 16 := by omega
  have hs1 : (tid % 32) % 8 * 16 < 4294967296 := by omega
  have hsmod : ((tid % 32) % 8 * 16) % 4294967296 = (tid % 32) % 8 * 16 := Int.emod_eq_of_lt hs0 hs1
  have hg0' : 0 ≤ 16 * grp := by omega
  have hg1' : 16 * grp < 4294967296 := by omega
  have hgmod : (16 * grp) % 4294967296 = 16 * grp := Int.emod_eq_of_lt hg0' hg1'
  rw [h1, h2, hsmod, hsmod, hgmod, bitvec32_xor_toNat_int hs0 hs1 hg0' hg1']; clear h1 h2 hgmod
  have hsN : ((tid % 32) % 8 * 16).toNat = ((tid % 32) % 8).toNat * 16 := by omega
  have hgN : (16 * grp).toNat = grp.toNat * 16 := by omega
  rw [hsN, hgN]
  have ⟨hinner, hinnerLt⟩ := nat_xor_shift4_lt (s := ((tid % 32) % 8).toNat) (g := grp.toNat) (by omega) (by omega)
  rw [hinner]
  set u : Nat := ((tid % 32) % 8).toNat ^^^ grp.toNat
  set base : ℤ := (tid / 32) * 2048 + (tid % 32 * 128 + ((u * 16 : Nat) : ℤ)) + 4 * copy
  have hb0 : 0 ≤ base := by omega
  have hb1 : base < 4294967296 := by omega
  have hbmod : base % 4294967296 = base := Int.emod_eq_of_lt hb0 hb1
  have hdiv : base / 128 = 16 * (tid / 32) + tid % 32 := by omega
  have hrow : (base / 128) % 8 * 16 = (tid % 32) % 8 * 16 := by rw [hdiv]; omega
  rw [hbmod, hbmod, hrow, hsmod, hsmod, bitvec32_xor_toNat_int hb0 hb1 hs0 hs1]
  have hbaseN : base.toNat =
      2 ^ (4 + 3) * (16 * (tid / 32) + tid % 32).toNat + 2 ^ 4 * u + (4 * copy).toNat := by
    omega
  have hsN2 : ((tid % 32) % 8 * 16).toNat = 2 ^ 4 * ((tid % 32) % 8).toNat := by omega
  rw [hbaseN, hsN2]
  have hxor := nat_xor_disjoint_field (k := 4) (m := 3)
    (a := (16 * (tid / 32) + tid % 32).toNat)
    (s := u)
    (t := ((tid % 32) % 8).toNat)
    (c := (4 * copy).toNat) (by omega) hinnerLt (by omega)
  rw [hxor]
  have hcancel : u ^^^ ((tid % 32) % 8).toNat = grp.toNat := by
    dsimp only [u]
    rw [Nat.xor_comm ((tid % 32) % 8).toNat grp.toNat, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [hcancel]
  omega

/-- Symbolic unswizzle for site 760 (`grp = 7`, inner XOR `112`, outer `+`). -/
theorem hc_tma_unswizzle_7 (tid copy : ℤ)
    (ht0 : 0 ≤ tid) (ht1 : tid < 256) (hc0 : 0 ≤ copy) (hc1 : copy < 4) :
    ((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((112 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) + ((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((112 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ)) =
    128 * (16 * (tid / 32) + tid % 32) + 112 + 4 * copy := by
  have htmod : Int.tmod tid 32 = tid % 32 := int_tmod_eq_emod_of_nonneg ht0 (by decide)
  rw [htmod, copy_pack_eq hc0 hc1]; clear htmod
  have h1 : (tid / 32) % 4294967296 = tid / 32 := Int.emod_eq_of_lt (by omega) (by omega)
  have h2 : (tid % 32) % 4294967296 = tid % 32 := Int.emod_eq_of_lt (by omega) (by omega)
  have hs0 : 0 ≤ (tid % 32) % 8 * 16 := by omega
  have hs1 : (tid % 32) % 8 * 16 < 4294967296 := by omega
  have hsmod : ((tid % 32) % 8 * 16) % 4294967296 = (tid % 32) % 8 * 16 := Int.emod_eq_of_lt hs0 hs1
  have h112mod : (112 : ℤ) % 4294967296 = 112 := by decide
  rw [h1, h2, hsmod, hsmod, h112mod, bitvec32_xor_toNat_int hs0 hs1 (by decide) (by decide)]; clear h1 h2 hsmod h112mod
  have hsN : ((tid % 32) % 8 * 16).toNat = ((tid % 32) % 8).toNat * 16 := by omega
  have h112N : (112 : ℤ).toNat = 7 * 16 := by decide
  rw [hsN, h112N]
  have ⟨hinner, hinnerLt⟩ := nat_xor_shift4_lt (s := ((tid % 32) % 8).toNat) (g := 7) (by omega) (by decide)
  rw [hinner]
  have hcomp := nat_xor_complement_7 (s := ((tid % 32) % 8).toNat) (by omega)
  set u : Nat := ((tid % 32) % 8).toNat ^^^ 7
  have hu : (u : ℤ) + (tid % 32) % 8 = 7 := by omega
  set base : ℤ := (tid / 32) * 2048 + (tid % 32 * 128 + ((u * 16 : Nat) : ℤ)) + 4 * copy
  have hb0 : 0 ≤ base := by omega
  have hb1 : base < 4294967296 := by omega
  have hbmod : base % 4294967296 = base := Int.emod_eq_of_lt hb0 hb1
  have hdiv : base / 128 = 16 * (tid / 32) + tid % 32 := by omega
  have hrow : (base / 128) % 8 * 16 = (tid % 32) % 8 * 16 := by rw [hdiv]; omega
  rw [hbmod, hrow]
  omega

/-- Convenience corollary for padding site 747 (`grp = 6`, `c = 96`): output column equals `24 + copy`. -/
theorem hc_tma_col_747 (tid copy : ℤ)
    (ht0 : 0 ≤ tid) (ht1 : tid < 256) (hc0 : 0 ≤ copy) (hc1 : copy < 4) :
    ((toSigned .w32 ((Int.tmod (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((96 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((96 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) =
    24 + copy := by
  rw [hc_tma_unswizzle_grp tid copy 6 96 ht0 ht1 hc0 hc1 (by decide) (by decide) (by decide)]
  have htd : Int.tdiv (128 * (16 * (tid / 32) + tid % 32) + 16 * 6 + 4 * copy) 4 =
      (128 * (16 * (tid / 32) + tid % 32) + 16 * 6 + 4 * copy) / 4 :=
    int_tdiv_eq_ediv_of_nonneg (by omega) (by decide)
  rw [htd]
  have hm1 : ((128 * (16 * (tid / 32) + tid % 32) + 16 * 6 + 4 * copy) / 4) % 4294967296 =
      32 * (16 * (tid / 32) + tid % 32) + 24 + copy := by omega
  rw [hm1]
  have htm : Int.tmod (32 * (16 * (tid / 32) + tid % 32) + 24 + copy) 32 =
      (32 * (16 * (tid / 32) + tid % 32) + 24 + copy) % 32 :=
    int_tmod_eq_emod_of_nonneg (by omega) (by decide)
  rw [htm]
  have hm2 : (32 * (16 * (tid / 32) + tid % 32) + 24 + copy) % 32 = 24 + copy := by omega
  rw [hm2, toSigned_w32_emod_w64_of_bounds (by omega) (by omega)]

/-- Convenience corollary for padding site 760 (`grp = 7`, `c = 112`): output column equals `28 + copy`. -/
theorem hc_tma_col_760 (tid copy : ℤ)
    (ht0 : 0 ≤ tid) (ht1 : tid < 256) (hc0 : 0 ≤ copy) (hc1 : copy < 4) :
    ((toSigned .w32 ((Int.tmod (((Int.tdiv (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((112 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) + ((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((112 : ℤ)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ))) % (4294967296 : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) =
    28 + copy := by
  rw [hc_tma_unswizzle_7 tid copy ht0 ht1 hc0 hc1]
  have htd : Int.tdiv (128 * (16 * (tid / 32) + tid % 32) + 112 + 4 * copy) 4 =
      (128 * (16 * (tid / 32) + tid % 32) + 112 + 4 * copy) / 4 :=
    int_tdiv_eq_ediv_of_nonneg (by omega) (by decide)
  rw [htd]
  have hm1 : ((128 * (16 * (tid / 32) + tid % 32) + 112 + 4 * copy) / 4) % 4294967296 =
      32 * (16 * (tid / 32) + tid % 32) + 28 + copy := by omega
  rw [hm1]
  have htm : Int.tmod (32 * (16 * (tid / 32) + tid % 32) + 28 + copy) 32 =
      (32 * (16 * (tid / 32) + tid % 32) + 28 + copy) % 32 :=
    int_tmod_eq_emod_of_nonneg (by omega) (by decide)
  rw [htm]
  have hm2 : (32 * (16 * (tid / 32) + tid % 32) + 28 + copy) % 32 = 28 + copy := by omega
  rw [hm2, toSigned_w32_emod_w64_of_bounds (by omega) (by omega)]

/-- Exact output column for site 669 (`grp = 0`): equals `copy`. -/
theorem hc_tma_col_0 (tid copy : ℤ)
    (ht0 : 0 ≤ tid) (ht1 : tid < 256) (hc0 : 0 ≤ copy) (hc1 : copy < 4) :
    ((toSigned .w32 ((Int.tmod (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + (((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + (((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) =
    copy := by
  rw [hc_tma_unswizzle_0 tid copy ht0 ht1 hc0 hc1]
  have htd : Int.tdiv (128 * (16 * (tid / 32) + tid % 32) + 4 * copy) 4 =
      (128 * (16 * (tid / 32) + tid % 32) + 4 * copy) / 4 :=
    int_tdiv_eq_ediv_of_nonneg (by omega) (by decide)
  rw [htd]
  have hm1 : ((128 * (16 * (tid / 32) + tid % 32) + 4 * copy) / 4) % 4294967296 =
      32 * (16 * (tid / 32) + tid % 32) + copy := by omega
  rw [hm1]
  have htm : Int.tmod (32 * (16 * (tid / 32) + tid % 32) + copy) 32 =
      (32 * (16 * (tid / 32) + tid % 32) + copy) % 32 :=
    int_tmod_eq_emod_of_nonneg (by omega) (by decide)
  rw [htm]
  have hm2 : (32 * (16 * (tid / 32) + tid % 32) + copy) % 32 = copy := by omega
  rw [hm2, toSigned_w32_emod_w64_of_bounds (by omega) (by omega)]

/-- Exact output column for sites 682–747 (`0 ≤ grp < 8`, `c = 16 * grp`): equals `4 * grp + copy`. -/
theorem hc_tma_col_grp (tid copy grp c : ℤ)
    (ht0 : 0 ≤ tid) (ht1 : tid < 256) (hc0 : 0 ≤ copy) (hc1 : copy < 4)
    (hg0 : 0 ≤ grp) (hg1 : grp < 8) (hceq : c = 16 * grp) :
    ((toSigned .w32 ((Int.tmod (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((c)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((c)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) =
    4 * grp + copy := by
  rw [hc_tma_unswizzle_grp tid copy grp c ht0 ht1 hc0 hc1 hg0 hg1 hceq]
  have htd : Int.tdiv (128 * (16 * (tid / 32) + tid % 32) + 16 * grp + 4 * copy) 4 =
      (128 * (16 * (tid / 32) + tid % 32) + 16 * grp + 4 * copy) / 4 :=
    int_tdiv_eq_ediv_of_nonneg (by omega) (by decide)
  rw [htd]
  have hm1 : ((128 * (16 * (tid / 32) + tid % 32) + 16 * grp + 4 * copy) / 4) % 4294967296 =
      32 * (16 * (tid / 32) + tid % 32) + 4 * grp + copy := by omega
  rw [hm1]
  have htm : Int.tmod (32 * (16 * (tid / 32) + tid % 32) + 4 * grp + copy) 32 =
      (32 * (16 * (tid / 32) + tid % 32) + 4 * grp + copy) % 32 :=
    int_tmod_eq_emod_of_nonneg (by omega) (by decide)
  rw [htm]
  have hm2 : (32 * (16 * (tid / 32) + tid % 32) + 4 * grp + copy) % 32 = 4 * grp + copy := by omega
  rw [hm2, toSigned_w32_emod_w64_of_bounds (by omega) (by omega)]

private theorem hc_row_from_inView {ctaidX row nctaidX p_0 e_sz_M : ℤ}
    (h_ctaid0 : 0 ≤ ctaidX) (h_ctaid_lt : ctaidX < nctaidX)
    (h_nctaid : nctaidX = 1 * ((p_0 + 64 - 1) / 64))
    (h_p0_hi : p_0 < 4294967296) (h_p0_eq : p_0 = e_sz_M)
    (hr0 : 0 ≤ row) (hr1 : row < 64)
    (h_inView : (toSigned .w32 ((ctaidX * 64 + row) % 4294967296)) % 18446744073709551616 < e_sz_M) :
    (toSigned .w32 ((ctaidX * 64 + row) % 4294967296)) % 18446744073709551616 = ctaidX * 64 + row ∧
    ctaidX * 64 + row < e_sz_M := by
  have hmod : (ctaidX * 64 + row) % 4294967296 = ctaidX * 64 + row := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod, toSigned_w32] at h_inView ⊢
  split_ifs at h_inView ⊢ <;> omega

/-- Exact output row and `< e_sz_M` bound for site 669 (`grp = 0`). -/
theorem hc_tma_row_0 (ctaidX tid copy nctaidX p_0 e_sz_M : ℤ)
    (h_ctaid0 : 0 ≤ ctaidX) (h_ctaid_lt : ctaidX < nctaidX)
    (h_nctaid : nctaidX = 1 * ((p_0 + 64 - 1) / 64))
    (h_p0_hi : p_0 < 4294967296) (h_p0_eq : p_0 = e_sz_M)
    (ht0 : 0 ≤ tid) (ht1 : tid < 128) (ht_lane : tid % 32 < 16)
    (hc0 : 0 ≤ copy) (hc1 : copy < 4)
    (h_inView : ((toSigned .w32 (((ctaidX * (64 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + (((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + (((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((64 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_M) :
    ((toSigned .w32 (((ctaidX * (64 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + (((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + (((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((64 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) =
    ctaidX * 64 + (16 * (tid / 32) + tid % 32) ∧
    ctaidX * 64 + (16 * (tid / 32) + tid % 32) < e_sz_M := by
  have hunsw := hc_tma_unswizzle_0 tid copy ht0 (by omega) hc0 hc1
  rw [hunsw] at h_inView ⊢
  have htd1 : Int.tdiv (128 * (16 * (tid / 32) + tid % 32) + 4 * copy) 4 =
      (128 * (16 * (tid / 32) + tid % 32) + 4 * copy) / 4 :=
    int_tdiv_eq_ediv_of_nonneg (by omega) (by decide)
  rw [htd1] at h_inView ⊢
  have hm1 : ((128 * (16 * (tid / 32) + tid % 32) + 4 * copy) / 4) % 4294967296 =
      32 * (16 * (tid / 32) + tid % 32) + copy := by omega
  rw [hm1] at h_inView ⊢
  have htd2 : Int.tdiv (32 * (16 * (tid / 32) + tid % 32) + copy) 32 =
      (32 * (16 * (tid / 32) + tid % 32) + copy) / 32 :=
    int_tdiv_eq_ediv_of_nonneg (by omega) (by decide)
  rw [htd2] at h_inView ⊢
  have hm2 : ((32 * (16 * (tid / 32) + tid % 32) + copy) / 32) % 4294967296 =
      16 * (tid / 32) + tid % 32 := by omega
  rw [hm2] at h_inView ⊢
  have htm : Int.tmod (16 * (tid / 32) + tid % 32) 64 = (16 * (tid / 32) + tid % 32) % 64 :=
    int_tmod_eq_emod_of_nonneg (by omega) (by decide)
  rw [htm] at h_inView ⊢
  have hm3 : ((16 * (tid / 32) + tid % 32) % 64) % 4294967296 = 16 * (tid / 32) + tid % 32 := by omega
  rw [hm3] at h_inView ⊢
  exact hc_row_from_inView h_ctaid0 h_ctaid_lt h_nctaid h_p0_hi h_p0_eq (by omega) (by omega) h_inView

/-- Exact output row and `< e_sz_M` bound for sites 682–734 (`0 ≤ grp < 8`, `c = 16 * grp`). -/
theorem hc_tma_row_grp (ctaidX tid copy grp c nctaidX p_0 e_sz_M : ℤ)
    (h_ctaid0 : 0 ≤ ctaidX) (h_ctaid_lt : ctaidX < nctaidX)
    (h_nctaid : nctaidX = 1 * ((p_0 + 64 - 1) / 64))
    (h_p0_hi : p_0 < 4294967296) (h_p0_eq : p_0 = e_sz_M)
    (ht0 : 0 ≤ tid) (ht1 : tid < 128) (ht_lane : tid % 32 < 16)
    (hc0 : 0 ≤ copy) (hc1 : copy < 4)
    (hg0 : 0 ≤ grp) (hg1 : grp < 8) (hceq : c = 16 * grp)
    (h_inView : ((toSigned .w32 (((ctaidX * (64 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((c)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((c)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((64 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) < e_sz_M) :
    ((toSigned .w32 (((ctaidX * (64 : ℤ)) + ((Int.tmod (((Int.tdiv (((Int.tdiv (((((BitVec.ofNat 32 (((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((c)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((((((((((((((tid) / (32 : ℤ)) % (4294967296 : ℤ)) * (2048 : ℤ)) + ((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ)) * (128 : ℤ)) + ((((BitVec.ofNat 32 ((((((((Int.tmod (tid) ((32 : ℤ))) % (4294967296 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat) ^^^ (BitVec.ofNat 32 (((c)) % (4294967296 : ℤ)).toNat)).toNat : ℤ)))) + ((((((copy) % (4 : ℤ))) % (2 : ℤ)) * (4 : ℤ)) + (((((((copy) % (4 : ℤ))) / (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ)))) % (4294967296 : ℤ))) / (128 : ℤ))) % (8 : ℤ)) * (16 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)).toNat)).toNat : ℤ))) ((4 : ℤ))) % (4294967296 : ℤ))) ((32 : ℤ))) % (4294967296 : ℤ))) ((64 : ℤ))) % (4294967296 : ℤ))) % (4294967296 : ℤ))) % (18446744073709551616 : ℤ)) =
    ctaidX * 64 + (16 * (tid / 32) + tid % 32) ∧
    ctaidX * 64 + (16 * (tid / 32) + tid % 32) < e_sz_M := by
  have hunsw := hc_tma_unswizzle_grp tid copy grp c ht0 (by omega) hc0 hc1 hg0 hg1 hceq
  rw [hunsw] at h_inView ⊢
  have htd1 : Int.tdiv (128 * (16 * (tid / 32) + tid % 32) + 16 * grp + 4 * copy) 4 =
      (128 * (16 * (tid / 32) + tid % 32) + 16 * grp + 4 * copy) / 4 :=
    int_tdiv_eq_ediv_of_nonneg (by omega) (by decide)
  rw [htd1] at h_inView ⊢
  have hm1 : ((128 * (16 * (tid / 32) + tid % 32) + 16 * grp + 4 * copy) / 4) % 4294967296 =
      32 * (16 * (tid / 32) + tid % 32) + 4 * grp + copy := by omega
  rw [hm1] at h_inView ⊢
  have htd2 : Int.tdiv (32 * (16 * (tid / 32) + tid % 32) + 4 * grp + copy) 32 =
      (32 * (16 * (tid / 32) + tid % 32) + 4 * grp + copy) / 32 :=
    int_tdiv_eq_ediv_of_nonneg (by omega) (by decide)
  rw [htd2] at h_inView ⊢
  have hm2 : ((32 * (16 * (tid / 32) + tid % 32) + 4 * grp + copy) / 32) % 4294967296 =
      16 * (tid / 32) + tid % 32 := by omega
  rw [hm2] at h_inView ⊢
  have htm : Int.tmod (16 * (tid / 32) + tid % 32) 64 = (16 * (tid / 32) + tid % 32) % 64 :=
    int_tmod_eq_emod_of_nonneg (by omega) (by decide)
  rw [htm] at h_inView ⊢
  have hm3 : ((16 * (tid / 32) + tid % 32) % 64) % 4294967296 = 16 * (tid / 32) + tid % 32 := by omega
  rw [hm3] at h_inView ⊢
  exact hc_row_from_inView h_ctaid0 h_ctaid_lt h_nctaid h_p0_hi h_p0_eq (by omega) (by omega) h_inView

/-! ## 2. Shared 6-Stage SM100 Tensor-Core Pipeline `j_0 ∈ [0, 4096)` Algebra -/

private def stS0 (q : ℤ) : ℤ := ((q / 8) * 2 + q % 8) % 6
private noncomputable def stK (q k : ℤ) : ℤ :=
  ((q / 2 / 3 + (if k < toSigned .w64 (stS0 q) then 1 else 0)) - 1) % 18446744073709551616
private def stV (q k : ℤ) : Prop :=
  ((stK q k / 9223372036854775808) * 9223372036854775808 = 0) ∧ toSigned .w64 (stK q k) < 6

private def stNoHit (q : ℤ) : Prop :=
  ((((¬ (stV q 0 ∧ toSigned .w64 (q / 2 / 3) ≤ toSigned .w64 (stK q 0))) ∧
     (¬ (stV q 1 ∧ toSigned .w64 (q / 2 / 3) ≤ toSigned .w64 (stK q 1)))) ∧
    (¬ (stV q 2 ∧ toSigned .w64 (q / 2 / 3) ≤ toSigned .w64 (stK q 2)))) ∧
   (¬ (stV q 3 ∧ toSigned .w64 (q / 2 / 3) ≤ toSigned .w64 (stK q 3)))) ∧
  (¬ (stV q 4 ∧ toSigned .w64 (q / 2 / 3) ≤ toSigned .w64 (stK q 4)))

private def stP0 (q : ℤ) : Prop :=
  ((((stV q 0 ∧ ¬ (toSigned .w64 (stK q 0) < toSigned .w64 (q / 2 / 3))) ∧
     (¬ (stV q 1 ∧ toSigned .w64 (stK q 0) ≤ toSigned .w64 (stK q 1)))) ∧
    (¬ (stV q 2 ∧ toSigned .w64 (stK q 0) ≤ toSigned .w64 (stK q 2)))) ∧
   (¬ (stV q 3 ∧ toSigned .w64 (stK q 0) ≤ toSigned .w64 (stK q 3)))) ∧
  (¬ (stV q 4 ∧ toSigned .w64 (stK q 0) ≤ toSigned .w64 (stK q 4)))

private def stP1 (q : ℤ) : Prop :=
  ((((stV q 1 ∧ ¬ (toSigned .w64 (stK q 1) < toSigned .w64 (q / 2 / 3))) ∧
     (¬ (stV q 0 ∧ toSigned .w64 (stK q 1) < toSigned .w64 (stK q 0)))) ∧
    (¬ (stV q 2 ∧ toSigned .w64 (stK q 1) ≤ toSigned .w64 (stK q 2)))) ∧
   (¬ (stV q 3 ∧ toSigned .w64 (stK q 1) ≤ toSigned .w64 (stK q 3)))) ∧
  (¬ (stV q 4 ∧ toSigned .w64 (stK q 1) ≤ toSigned .w64 (stK q 4)))

private def stP2 (q : ℤ) : Prop :=
  ((((stV q 2 ∧ ¬ (toSigned .w64 (stK q 2) < toSigned .w64 (q / 2 / 3))) ∧
     (¬ (stV q 0 ∧ toSigned .w64 (stK q 2) < toSigned .w64 (stK q 0)))) ∧
    (¬ (stV q 1 ∧ toSigned .w64 (stK q 2) < toSigned .w64 (stK q 1)))) ∧
   (¬ (stV q 3 ∧ toSigned .w64 (stK q 2) ≤ toSigned .w64 (stK q 3)))) ∧
  (¬ (stV q 4 ∧ toSigned .w64 (stK q 2) ≤ toSigned .w64 (stK q 4)))

private def stP3 (q : ℤ) : Prop :=
  ((((stV q 3 ∧ ¬ (toSigned .w64 (stK q 3) < toSigned .w64 (q / 2 / 3))) ∧
     (¬ (stV q 0 ∧ toSigned .w64 (stK q 3) < toSigned .w64 (stK q 0)))) ∧
    (¬ (stV q 1 ∧ toSigned .w64 (stK q 3) < toSigned .w64 (stK q 1)))) ∧
   (¬ (stV q 2 ∧ toSigned .w64 (stK q 3) < toSigned .w64 (stK q 2)))) ∧
  (¬ (stV q 4 ∧ toSigned .w64 (stK q 3) ≤ toSigned .w64 (stK q 4)))

private noncomputable def stVal6 (q : ℤ) : ℤ :=
  if stP0 q then (((if (0 : ℤ) < toSigned .w64 (stS0 q) then 1 else 0) * 6 - 5) % 18446744073709551616)
  else if stP1 q then (((if (1 : ℤ) < toSigned .w64 (stS0 q) then 1 else 0) * 6 - 4) % 18446744073709551616)
  else if stP2 q then (((if (2 : ℤ) < toSigned .w64 (stS0 q) then 1 else 0) * 6 - 3) % 18446744073709551616)
  else if stP3 q then (((if (3 : ℤ) < toSigned .w64 (stS0 q) then 1 else 0) * 6 - 2) % 18446744073709551616)
  else (((if (4 : ℤ) < toSigned .w64 (stS0 q) then 1 else 0) * 6 - 1) % 18446744073709551616)

private noncomputable def stVal12 (q : ℤ) : ℤ :=
  if stP0 q then (((if (0 : ℤ) < toSigned .w64 (stS0 q) then 1 else 0) * 12 - 9) % 18446744073709551616)
  else if stP1 q then (((if (1 : ℤ) < toSigned .w64 (stS0 q) then 1 else 0) * 12 - 7) % 18446744073709551616)
  else if stP2 q then (((if (2 : ℤ) < toSigned .w64 (stS0 q) then 1 else 0) * 12 - 5) % 18446744073709551616)
  else if stP3 q then (((if (3 : ℤ) < toSigned .w64 (stS0 q) then 1 else 0) * 12 - 3) % 18446744073709551616)
  else (((if (4 : ℤ) < toSigned .w64 (stS0 q) then 1 else 0) * 12 - 1) % 18446744073709551616)

private noncomputable def stSlot16k (q : ℤ) : ℤ :=
  if stNoHit q then 0
  else ((if stP0 q then 0
    else (((if stP1 q then 0
      else ((if stP2 q then 0
        else ((if stP3 q then 0 else 16384) + 16384)) + 16384)) + 16384) % 4294967296)) + 16384)

private noncomputable def stSlot16kMod (q : ℤ) : ℤ :=
  if stNoHit q then 0
  else (((if stP0 q then 0
    else ((if stP1 q then 0
      else ((if stP2 q then 0
        else ((if stP3 q then 0 else 16384) + 16384)) + 16384)) + 16384)) + 16384) % 4294967296)

private noncomputable def stSlot16kMod0 (q : ℤ) : ℤ :=
  if stNoHit q then 0
  else (((if stP0 q then 0
    else ((if stP1 q then 0
      else (((0 : ℤ) + (if stP2 q then 0
        else ((if stP3 q then 0 else 16384) + 16384))) + 16384)) + 16384)) + 16384) % 4294967296)

private theorem hc_pipeline_master (q : ℤ) (hq0 : 0 ≤ q) (hq1 : q < 32) :
    (stVal12 q + (if stNoHit q then 1 - stVal12 q else 0) = 2 * stS0 q + 1) ∧
    (((2 * stS0 q + 1) - stVal6 q * 2) - (if stNoHit q then stVal6 q * (-2) else 0) = 1) ∧
    ((if stNoHit q then stVal6 q * (-2) else 0) * 64 + stVal6 q * 128 + (q / 2 / 3) * 768 = 128 * q) ∧
    (stSlot16k q = 16384 * stS0 q) := by
  have hfin : ∃ i : Fin 32, q = (i.val : ℤ) :=
    ⟨⟨q.toNat, by omega⟩, by dsimp; omega⟩
  rcases hfin with ⟨i, rfl⟩
  fin_cases i <;>
    simp only [stVal12, stVal6, stSlot16k, stNoHit, stP0, stP1, stP2, stP3, stV, stK, stS0,
      toSigned_w64] <;>
    norm_num

private theorem stSlot16kMod_eq (q : ℤ) (hq0 : 0 ≤ q) (hq1 : q < 32) :
    stSlot16kMod q = 16384 * stS0 q ∧ stSlot16kMod0 q = 16384 * stS0 q := by
  have h4 := (hc_pipeline_master q hq0 hq1).2.2.2
  dsimp only [stSlot16k] at h4
  dsimp only [stSlot16kMod, stSlot16kMod0]
  constructor <;> (split_ifs at h4 ⊢ <;> omega)

private theorem hc_j0_divs (j_0 : ℤ) (h0 : 0 ≤ j_0) (h1 : j_0 < 4096) :
    ((j_0 / 1024) % 18446744073709551616 = (j_0 / 128) / 8) ∧
    ((j_0 / 256) % 18446744073709551616 = (j_0 / 128) / 2) ∧
    ((j_0 / 128) % 18446744073709551616 = j_0 / 128) ∧
    ((j_0 / 64) % 18446744073709551616 = j_0 / 64) ∧
    ((j_0 / 8) % 18446744073709551616 = j_0 / 8) := by
  omega

private theorem hc_j0_tdiv_tmod (j_0 : ℤ) (h0 : 0 ≤ j_0) (h1 : j_0 < 4096) :
    (Int.tdiv (toSigned .w64 ((j_0 / 256) % 18446744073709551616)) 3 % 18446744073709551616 = (j_0 / 128) / 2 / 3) ∧
    (Int.tmod (toSigned .w64 (((((j_0 / 128) % 18446744073709551616) % 8) + (((j_0 / 1024) % 18446744073709551616) * 2)) % 18446744073709551616)) 6 % 18446744073709551616 = stS0 (j_0 / 128)) := by
  have hd := hc_j0_divs j_0 h0 h1
  set q := j_0 / 128
  have hq0 : 0 ≤ q := by omega
  have hq1 : q < 32 := by omega
  rw [hd.1, hd.2.1, hd.2.2.1]
  constructor
  · have hq2_0 : 0 ≤ q / 2 := by omega
    have hq2_1 : q / 2 < 9223372036854775808 := by omega
    rw [toSigned_w64_of_bounds hq2_0 hq2_1, int_tdiv_eq_ediv_of_nonneg hq2_0 (by decide)]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · have ha0 : 0 ≤ q % 8 + q / 8 * 2 := by omega
    have ha1 : q % 8 + q / 8 * 2 < 9223372036854775808 := by omega
    rw [Int.emod_eq_of_lt ha0 (by omega), toSigned_w64_of_bounds ha0 ha1,
        int_tmod_eq_emod_of_nonneg ha0 (by decide), Int.emod_eq_of_lt (by omega) (by omega)]
    dsimp only [stS0]; congr 1; ring

/-- Parametric `% 2^32` no-wrap helpers for `obl_rule_84..89` in groups 0 & 2. -/
theorem hc_obl_mod32_16k_1 (p : Prop) :
    (((if p then (0 : ℤ) else (16384 : ℤ)) + (16384 : ℤ)) % (4294967296 : ℤ)) =
      ((if p then (0 : ℤ) else (16384 : ℤ)) + (16384 : ℤ)) := by
  split_ifs <;> decide

theorem hc_obl_mod32_16k_2 (p1 p2 : Prop) :
    ((if p1 then (0 : ℤ) else (((if p2 then (0 : ℤ) else (16384 : ℤ)) + (16384 : ℤ)) % (4294967296 : ℤ))) % (4294967296 : ℤ)) =
      (if p1 then (0 : ℤ) else (((if p2 then (0 : ℤ) else (16384 : ℤ)) + (16384 : ℤ)) % (4294967296 : ℤ))) := by
  split_ifs <;> decide

theorem hc_obl_mod32_16k_3 (p1 p2 : Prop) :
    (((if p1 then (0 : ℤ) else (((if p2 then (0 : ℤ) else (16384 : ℤ)) + (16384 : ℤ)) % (4294967296 : ℤ))) + (16384 : ℤ)) % (4294967296 : ℤ)) =
      ((if p1 then (0 : ℤ) else (((if p2 then (0 : ℤ) else (16384 : ℤ)) + (16384 : ℤ)) % (4294967296 : ℤ))) + (16384 : ℤ)) := by
  split_ifs <;> decide

theorem hc_obl_mod32_16k_4 (p1 p2 p3 : Prop) :
    (((if p1 then (0 : ℤ) else ((if p2 then (0 : ℤ) else ((if p3 then (0 : ℤ) else (16384 : ℤ)) + (16384 : ℤ))) + (16384 : ℤ))) + (16384 : ℤ)) % (4294967296 : ℤ)) =
      ((if p1 then (0 : ℤ) else ((if p2 then (0 : ℤ) else ((if p3 then (0 : ℤ) else (16384 : ℤ)) + (16384 : ℤ))) + (16384 : ℤ))) + (16384 : ℤ)) := by
  split_ifs <;> decide

theorem hc_obl_mod32_16k_5 (p1 p2 p3 p4 : Prop) :
    (((if p1 then (0 : ℤ) else (((if p2 then (0 : ℤ) else ((if p3 then (0 : ℤ) else ((if p4 then (0 : ℤ) else (16384 : ℤ)) + (16384 : ℤ))) + (16384 : ℤ))) + (16384 : ℤ)) % (4294967296 : ℤ))) + (16384 : ℤ)) % (4294967296 : ℤ)) =
      ((if p1 then (0 : ℤ) else (((if p2 then (0 : ℤ) else ((if p3 then (0 : ℤ) else ((if p4 then (0 : ℤ) else (16384 : ℤ)) + (16384 : ℤ))) + (16384 : ℤ))) + (16384 : ℤ)) % (4294967296 : ℤ))) + (16384 : ℤ)) := by
  split_ifs <;> decide

private theorem hc_perm64_arith {j_0 b : ℤ} (_h0 : 0 ≤ j_0) (_h1 : j_0 < 4096)
    (hb : b = 128 * (j_0 / 128)) :
    (b + j_0 % 64) + (j_0 / 64) % 2 * 64 = j_0 := by omega

private theorem hc_perm8_arith {j_0 x v6 d : ℤ} (_h0 : 0 ≤ j_0) (_h1 : j_0 < 4096)
    (hb : x * 64 + v6 * 128 + d * 768 = 128 * (j_0 / 128)) :
    ((((((x * 64 + j_0 % 8) + v6 * 128) + ((j_0 / 8) / 4 % 2) * 32) + d * 768) +
      (j_0 / 64) % 2 * 64) + ((j_0 / 8) % 2) * 8) + ((j_0 / 8) / 2 % 2) * 16 = j_0 := by omega

private theorem hc_g1345_lhs_arith {j_0 v6 d x : ℤ} (_h0 : 0 ≤ j_0) (_h1 : j_0 < 4096)
    (hb : x * 64 + v6 * 128 + d * 768 = 128 * (j_0 / 128)) :
    ((((v6 * 128 + (if (j_0 / 64) % 2 = 1 then (1 : ℤ) else 0) * 64) + d * 768) + x * 64) +
      j_0 % 64) = j_0 := by split_ifs <;> omega

private theorem hc_g1345_rhs_arith {j_0 v6 d x : ℤ} (_h0 : 0 ≤ j_0) (_h1 : j_0 < 4096)
    (hb : x * 64 + v6 * 128 + d * 768 = 128 * (j_0 / 128)) :
    ((((x * 64 + v6 * 128) + d * 768) + j_0 % 64) +
      (if (j_0 / 64) % 2 = 1 then (1 : ℤ) else 0) * 64) = j_0 := by split_ifs <;> omega

private theorem hc_slot_half {s0 : ℤ} : (16384 * s0) / 2 = 8192 * s0 := by omega
private theorem hc_row0_lhs_eq {s0 j_0 ctaidX : ℤ} (_h0 : 0 ≤ j_0) :
    ((8192 * s0 + j_0 % 64) % 4096) / 64 + ctaidX * 64 = ctaidX * 64 := by omega
private theorem hc_row2_lhs_eq {s0 j_0 ctaidX : ℤ} (_h0 : 0 ≤ j_0) :
    ((8192 * s0 + (j_0 % 64 + 1024) % 18446744073709551616) % 4096) / 64 + ctaidX * 64 = 16 + ctaidX * 64 := by omega
private theorem hc_div8_8192 {s0 j_0 : ℤ} (_h0 : 0 ≤ j_0) :
    (8192 * s0 + j_0 % 8) / 8 = 1024 * s0 := by omega
private theorem hc_mod8_1024 {s0 a : ℤ} :
    (1024 * s0 + a % 8) % 8 = a % 8 := by omega
private theorem hc_div64_8192 {s0 j_0 : ℤ} (_h0 : 0 ≤ j_0) :
    (8192 * s0 + j_0 % 64) / 64 = 128 * s0 := by omega
private theorem hc_mod8_128 {s0 : ℤ} : (128 * s0) % 8 = 0 := by omega
private theorem hc_row0_rhs_eq {s0 ctaidX : ℤ} : (128 * s0) % 64 + ctaidX * 64 = ctaidX * 64 := by omega
private theorem hc_row2_rhs_eq {s0 ctaidX : ℤ} : (16 + 128 * s0) % 64 + ctaidX * 64 = 16 + ctaidX * 64 := by omega

private theorem hc_g02_col_lhs_arith {j_0 s0 v6 d x : ℤ} (_h0 : 0 ≤ j_0) (_h1 : j_0 < 4096)
    (hb : x * 64 + v6 * 128 + d * 768 = 128 * (j_0 / 128)) :
    (((((((v6 * 128 + (if (j_0 / 64) % 2 = 1 then (1 : ℤ) else 0) * 64) +
      (((j_0 / 8) % 8 / 4 + 0 / 4) % 2) * 32) +
      (((j_0 / 8) % 8 / 2 + 0 / 2) % 2) * 16) +
      d * 768) + (8192 * s0 + j_0 % 8) % 8) +
      (((1024 * s0 + 128 * s0) + (j_0 / 8) % 2) % 2) * 8) + x * 64) = j_0 := by
  split_ifs <;> omega

private theorem hc_g02_col_rhs_arith {j_0 s0 v6 d x : ℤ} (_h0 : 0 ≤ j_0) (_h1 : j_0 < 4096)
    (hb : x * 64 + v6 * 128 + d * 768 = 128 * (j_0 / 128)) :
    (((((((x * 64 + (8192 * s0 + j_0) % 8) + v6 * 128) +
      (((1024 * s0 + j_0 / 8) / 4 + (8192 * s0 + j_0 % 64) / 256) % 2) * 32) +
      d * 768) + (if (j_0 / 64) % 2 = 1 then (1 : ℤ) else 0) * 64) +
      (((1024 * s0 + 128 * s0 + j_0 / 8) % 2) * 8)) +
      (((((1024 * s0 + j_0 / 8) / 2) % 4 + ((8192 * s0 + j_0 % 64) / 128) % 4) % 2) * 16)) = j_0 := by
  split_ifs <;> omega

private theorem hc_parity_ite {b : ℤ} (h0 : 0 ≤ b) (h1 : b < 2) :
    (if b = 1 then (1 : ℤ) else 0) = b := by
  split_ifs <;> omega

private theorem ite_eq_of_eq {α : Sort _} {p : Prop} {d1 d2 : Decidable p} {a1 a2 b1 b2 : α}
    (ha : a1 = a2) (hb : b1 = b2) : @ite α p d1 a1 b1 = @ite α p d2 a2 b2 := by
  by_cases h : p <;> simp [h, ha, hb]

local macro "ite_dec_rfl" : tactic =>
  `(tactic| repeat (first | rfl | apply ite_eq_of_eq | congr 1))

/-- Exact shared proof for `obl_rule_90` (groups 0 & 2): 6-stage slot byte offset `= 16384 * _s0`. -/
theorem hc_obl_slot16k (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (let _s0 : ℤ := ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ));
    let _s1 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (0 : ℤ) < (toSigned .w64 (_s0)) then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p2 : Prop := (((((_s1) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s1)) < (6 : ℤ)));
    let _s3 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (1 : ℤ) < (toSigned .w64 (_s0)) then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p4 : Prop := (((((_s3) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s3)) < (6 : ℤ)));
    let _s5 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (2 : ℤ) < (toSigned .w64 (_s0)) then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _s7 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (3 : ℤ) < (toSigned .w64 (_s0)) then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p8 : Prop := (((((_s7) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s7)) < (6 : ℤ)));
    let _s9 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if (4 : ℤ) < (toSigned .w64 (_s0)) then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p10 : Prop := (((((_s9) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s9)) < (6 : ℤ)));
    ((if (((((¬ (_p2 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s1))))) ∧ (¬ (_p4 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s3)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p8 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s7)))))) ∧ (¬ (_p10 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s9)))))) then (0 : ℤ) else ((if (((((_p2 ∧ (¬ ((toSigned .w64 (_s1)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p4 ∧ ((toSigned .w64 (_s1)) ≤ (toSigned .w64 (_s3)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s1)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p8 ∧ ((toSigned .w64 (_s1)) ≤ (toSigned .w64 (_s7)))))) ∧ (¬ (_p10 ∧ ((toSigned .w64 (_s1)) ≤ (toSigned .w64 (_s9)))))) then (0 : ℤ) else (((if (((((_p4 ∧ (¬ ((toSigned .w64 (_s3)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p2 ∧ ((toSigned .w64 (_s3)) < (toSigned .w64 (_s1)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s3)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p8 ∧ ((toSigned .w64 (_s3)) ≤ (toSigned .w64 (_s7)))))) ∧ (¬ (_p10 ∧ ((toSigned .w64 (_s3)) ≤ (toSigned .w64 (_s9)))))) then (0 : ℤ) else ((if (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p2 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s1)))))) ∧ (¬ (_p4 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s3)))))) ∧ (¬ (_p8 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s7)))))) ∧ (¬ (_p10 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s9)))))) then (0 : ℤ) else ((if (((((_p8 ∧ (¬ ((toSigned .w64 (_s7)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p2 ∧ ((toSigned .w64 (_s7)) < (toSigned .w64 (_s1)))))) ∧ (¬ (_p4 ∧ ((toSigned .w64 (_s7)) < (toSigned .w64 (_s3)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s7)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p10 ∧ ((toSigned .w64 (_s7)) ≤ (toSigned .w64 (_s9)))))) then (0 : ℤ) else (16384 : ℤ)) + (16384 : ℤ))) + (16384 : ℤ))) + (16384 : ℤ)) % (4294967296 : ℤ))) + (16384 : ℤ))) = ((16384 : ℤ) * _s0))) := by
  have hd := hc_j0_divs j_0 h_j_0_lo h_j_0_hi
  have hq0 : 0 ≤ j_0 / 128 := by omega
  have hq1 : j_0 / 128 < 32 := by omega
  have h4 := (hc_pipeline_master (j_0 / 128) hq0 hq1).2.2.2
  extract_lets _s0 _s1 _p2 _s3 _p4 _s5 _p6 _s7 _p8 _s9 _p10
  have e0 : _s0 = stS0 (j_0 / 128) := by dsimp only [_s0, stS0]; rw [hd.1, hd.2.2.1]
  have e1 : _s1 = stK (j_0 / 128) 0 := by dsimp only [_s1, stK]; rw [hd.2.1, e0]
  have e3 : _s3 = stK (j_0 / 128) 1 := by dsimp only [_s3, stK]; rw [hd.2.1, e0]
  have e5 : _s5 = stK (j_0 / 128) 2 := by dsimp only [_s5, stK]; rw [hd.2.1, e0]
  have e7 : _s7 = stK (j_0 / 128) 3 := by dsimp only [_s7, stK]; rw [hd.2.1, e0]
  have e9 : _s9 = stK (j_0 / 128) 4 := by dsimp only [_s9, stK]; rw [hd.2.1, e0]
  have ep2 : _p2 = stV (j_0 / 128) 0 := by dsimp only [_p2, stV]; rw [e1]
  have ep4 : _p4 = stV (j_0 / 128) 1 := by dsimp only [_p4, stV]; rw [e3]
  have ep6 : _p6 = stV (j_0 / 128) 2 := by dsimp only [_p6, stV]; rw [e5]
  have ep8 : _p8 = stV (j_0 / 128) 3 := by dsimp only [_p8, stV]; rw [e7]
  have ep10 : _p10 = stV (j_0 / 128) 4 := by dsimp only [_p10, stV]; rw [e9]
  simp (config := { zeta := false, zetaDelta := false }) only [hd.2.1, e0, e1, e3, e5, e7, e9, ep2, ep4, ep6, ep8, ep10]
  dsimp only [stSlot16k, stNoHit, stP0, stP1, stP2, stP3] at h4
  rw [← h4]; ite_dec_rfl

/-- Exact shared proof for `obl_rule_73` / `obl_rule_102` (all 36 GEMM D certs): `= 2 * _s0 + 1`. -/
theorem hc_obl_table_2s0 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (let _s0 : ℤ := ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _s16 : ℤ := (if (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p1 then (1 : ℤ) else 0) * (12 : ℤ)) - (9 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p4 then (1 : ℤ) else 0) * (12 : ℤ)) - (7 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p7 then (1 : ℤ) else 0) * (12 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p10 then (1 : ℤ) else 0) * (12 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (12 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    ((_s16 + (if (((((¬ (_p3 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s14)))))) then ((1 : ℤ) - _s16) else (0 : ℤ))) = (((2 : ℤ) * _s0) + (1 : ℤ)))) := by
  have hd := hc_j0_divs j_0 h_j_0_lo h_j_0_hi
  have hq0 : 0 ≤ j_0 / 128 := by omega
  have hq1 : j_0 / 128 < 32 := by omega
  have h1 := (hc_pipeline_master (j_0 / 128) hq0 hq1).1
  extract_lets _s0 _p1 _s2 _p3 _p4 _s5 _p6 _p7 _s8 _p9 _p10 _s11 _p12 _p13 _s14 _p15 _s16
  have e0 : _s0 = stS0 (j_0 / 128) := by dsimp only [_s0, stS0]; rw [hd.1, hd.2.2.1]
  have e2 : _s2 = stK (j_0 / 128) 0 := by dsimp only [_s2, _p1, stK]; rw [hd.2.1, e0]
  have e5 : _s5 = stK (j_0 / 128) 1 := by dsimp only [_s5, _p4, stK]; rw [hd.2.1, e0]
  have e8 : _s8 = stK (j_0 / 128) 2 := by dsimp only [_s8, _p7, stK]; rw [hd.2.1, e0]
  have e11 : _s11 = stK (j_0 / 128) 3 := by dsimp only [_s11, _p10, stK]; rw [hd.2.1, e0]
  have e14 : _s14 = stK (j_0 / 128) 4 := by dsimp only [_s14, _p13, stK]; rw [hd.2.1, e0]
  have ep3 : _p3 = stV (j_0 / 128) 0 := by dsimp only [_p3, stV]; rw [e2]
  have ep6 : _p6 = stV (j_0 / 128) 1 := by dsimp only [_p6, stV]; rw [e5]
  have ep9 : _p9 = stV (j_0 / 128) 2 := by dsimp only [_p9, stV]; rw [e8]
  have ep12 : _p12 = stV (j_0 / 128) 3 := by dsimp only [_p12, stV]; rw [e11]
  have ep15 : _p15 = stV (j_0 / 128) 4 := by dsimp only [_p15, stV]; rw [e14]
  have e16 : _s16 = stVal12 (j_0 / 128) := by
    dsimp only [_s16, _p1, _p4, _p7, _p10, _p13, stVal12, stP0, stP1, stP2, stP3]
    simp (config := { zeta := false, zetaDelta := false }) only [hd.2.1, e0, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]; ite_dec_rfl
  simp (config := { zeta := false, zetaDelta := false }) only [hd.2.1, e0, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15, e16]
  dsimp only [stNoHit] at h1
  rw [← h1]; ite_dec_rfl

/-- Exact shared proof for `obl_rule_74` / `obl_rule_103` (all 36 GEMM D certs): `= (j_0 / 64) % 2`. -/
theorem hc_obl_table_parity (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (let _s0 : ℤ := ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _s16 : ℤ := (if (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    ((if ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((((2 : ℤ) * _s0) + (1 : ℤ)) - (_s16 * (2 : ℤ))) - (if (((((¬ (_p3 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s14)))))) then (_s16 * (-2 : ℤ)) else (0 : ℤ))) else (0 : ℤ)) = (((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)))) := by
  have hd := hc_j0_divs j_0 h_j_0_lo h_j_0_hi
  have hq0 : 0 ≤ j_0 / 128 := by omega
  have hq1 : j_0 / 128 < 32 := by omega
  have h2 := (hc_pipeline_master (j_0 / 128) hq0 hq1).2.1
  have hb0 : 0 ≤ (j_0 / 64) % 2 := by omega
  have hb1 : (j_0 / 64) % 2 < 2 := by omega
  extract_lets _s0 _p1 _s2 _p3 _p4 _s5 _p6 _p7 _s8 _p9 _p10 _s11 _p12 _p13 _s14 _p15 _s16
  have e0 : _s0 = stS0 (j_0 / 128) := by dsimp only [_s0, stS0]; rw [hd.1, hd.2.2.1]
  have e2 : _s2 = stK (j_0 / 128) 0 := by dsimp only [_s2, _p1, stK]; rw [hd.2.1, e0]
  have e5 : _s5 = stK (j_0 / 128) 1 := by dsimp only [_s5, _p4, stK]; rw [hd.2.1, e0]
  have e8 : _s8 = stK (j_0 / 128) 2 := by dsimp only [_s8, _p7, stK]; rw [hd.2.1, e0]
  have e11 : _s11 = stK (j_0 / 128) 3 := by dsimp only [_s11, _p10, stK]; rw [hd.2.1, e0]
  have e14 : _s14 = stK (j_0 / 128) 4 := by dsimp only [_s14, _p13, stK]; rw [hd.2.1, e0]
  have ep3 : _p3 = stV (j_0 / 128) 0 := by dsimp only [_p3, stV]; rw [e2]
  have ep6 : _p6 = stV (j_0 / 128) 1 := by dsimp only [_p6, stV]; rw [e5]
  have ep9 : _p9 = stV (j_0 / 128) 2 := by dsimp only [_p9, stV]; rw [e8]
  have ep12 : _p12 = stV (j_0 / 128) 3 := by dsimp only [_p12, stV]; rw [e11]
  have ep15 : _p15 = stV (j_0 / 128) 4 := by dsimp only [_p15, stV]; rw [e14]
  have e16 : _s16 = stVal6 (j_0 / 128) := by
    dsimp only [_s16, _p1, _p4, _p7, _p10, _p13, stVal6, stP0, stP1, stP2, stP3]
    simp (config := { zeta := false, zetaDelta := false }) only [hd.2.1, e0, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]; ite_dec_rfl
  simp (config := { zeta := false, zetaDelta := false }) only [hd.2.1, hd.2.2.2.1, e0, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15, e16]
  have h2' : ((2 * stS0 (j_0 / 128) + 1) - stVal6 (j_0 / 128) * 2) - (if (((((¬ (stV (j_0 / 128) 0 ∧ toSigned .w64 (j_0 / 128 / 2 / 3) ≤ toSigned .w64 (stK (j_0 / 128) 0))) ∧ (¬ (stV (j_0 / 128) 1 ∧ toSigned .w64 (j_0 / 128 / 2 / 3) ≤ toSigned .w64 (stK (j_0 / 128) 1)))) ∧ (¬ (stV (j_0 / 128) 2 ∧ toSigned .w64 (j_0 / 128 / 2 / 3) ≤ toSigned .w64 (stK (j_0 / 128) 2)))) ∧ (¬ (stV (j_0 / 128) 3 ∧ toSigned .w64 (j_0 / 128 / 2 / 3) ≤ toSigned .w64 (stK (j_0 / 128) 3)))) ∧ (¬ (stV (j_0 / 128) 4 ∧ toSigned .w64 (j_0 / 128 / 2 / 3) ≤ toSigned .w64 (stK (j_0 / 128) 4)))) then stVal6 (j_0 / 128) * (-2) else 0) = 1 := by dsimp only [stNoHit] at h2; rw [← h2]; ite_dec_rfl
  rw [h2']
  exact hc_parity_ite hb0 hb1

/-- Exact shared proof for `obl_rule_75` (groups 1, 3, 4, 5): 6-stage `K`-index permutation `= j_0`. -/
theorem hc_obl_perm_64 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (let _s0 : ℤ := ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _s16 : ℤ := (if (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    (((((((if (((((¬ (_p3 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s14)))))) then (_s16 * (-2 : ℤ)) else (0 : ℤ)) * (64 : ℤ)) + (_s16 * (128 : ℤ))) + (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) * (768 : ℤ))) + ((j_0) % (64 : ℤ))) + ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) = j_0)) := by
  have hd := hc_j0_divs j_0 h_j_0_lo h_j_0_hi
  have hq0 : 0 ≤ j_0 / 128 := by omega
  have hq1 : j_0 / 128 < 32 := by omega
  have hb := (hc_pipeline_master (j_0 / 128) hq0 hq1).2.2.1
  extract_lets _s0 _p1 _s2 _p3 _p4 _s5 _p6 _p7 _s8 _p9 _p10 _s11 _p12 _p13 _s14 _p15 _s16
  have e0 : _s0 = stS0 (j_0 / 128) := by dsimp only [_s0, stS0]; rw [hd.1, hd.2.2.1]
  have e2 : _s2 = stK (j_0 / 128) 0 := by dsimp only [_s2, _p1, stK]; rw [hd.2.1, e0]
  have e5 : _s5 = stK (j_0 / 128) 1 := by dsimp only [_s5, _p4, stK]; rw [hd.2.1, e0]
  have e8 : _s8 = stK (j_0 / 128) 2 := by dsimp only [_s8, _p7, stK]; rw [hd.2.1, e0]
  have e11 : _s11 = stK (j_0 / 128) 3 := by dsimp only [_s11, _p10, stK]; rw [hd.2.1, e0]
  have e14 : _s14 = stK (j_0 / 128) 4 := by dsimp only [_s14, _p13, stK]; rw [hd.2.1, e0]
  have ep3 : _p3 = stV (j_0 / 128) 0 := by dsimp only [_p3, stV]; rw [e2]
  have ep6 : _p6 = stV (j_0 / 128) 1 := by dsimp only [_p6, stV]; rw [e5]
  have ep9 : _p9 = stV (j_0 / 128) 2 := by dsimp only [_p9, stV]; rw [e8]
  have ep12 : _p12 = stV (j_0 / 128) 3 := by dsimp only [_p12, stV]; rw [e11]
  have ep15 : _p15 = stV (j_0 / 128) 4 := by dsimp only [_p15, stV]; rw [e14]
  have e16 : _s16 = stVal6 (j_0 / 128) := by
    dsimp only [_s16, _p1, _p4, _p7, _p10, _p13, stVal6, stP0, stP1, stP2, stP3]
    simp (config := { zeta := false, zetaDelta := false }) only [hd.2.1, e0, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]; ite_dec_rfl
  simp (config := { zeta := false, zetaDelta := false }) only [hd.2.1, hd.2.2.2.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15, e16]
  dsimp only [stNoHit] at hb
  exact hc_perm64_arith h_j_0_lo h_j_0_hi (by rw [← hb]; ite_dec_rfl)

/-- Exact shared proof for `obl_rule_105` (groups 0 & 2): 6-stage `K`-index permutation with 8-way bit split `= j_0`. -/
theorem hc_obl_perm_8 (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (let _s0 : ℤ := ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _s16 : ℤ := (if (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    ((((((((((if (((((¬ (_p3 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s14)))))) then (_s16 * (-2 : ℤ)) else (0 : ℤ)) * (64 : ℤ)) + (j_0 % (8 : ℤ))) + (_s16 * (128 : ℤ))) + ((((((j_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) / (4 : ℤ)) % (2 : ℤ)) * (32 : ℤ))) + (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) * (768 : ℤ))) + ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + (((((j_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) / (2 : ℤ)) % (2 : ℤ)) * (16 : ℤ))) = j_0)) := by
  have hd := hc_j0_divs j_0 h_j_0_lo h_j_0_hi
  have hq0 : 0 ≤ j_0 / 128 := by omega
  have hq1 : j_0 / 128 < 32 := by omega
  have hb := (hc_pipeline_master (j_0 / 128) hq0 hq1).2.2.1
  extract_lets _s0 _p1 _s2 _p3 _p4 _s5 _p6 _p7 _s8 _p9 _p10 _s11 _p12 _p13 _s14 _p15 _s16
  have e0 : _s0 = stS0 (j_0 / 128) := by dsimp only [_s0, stS0]; rw [hd.1, hd.2.2.1]
  have e2 : _s2 = stK (j_0 / 128) 0 := by dsimp only [_s2, _p1, stK]; rw [hd.2.1, e0]
  have e5 : _s5 = stK (j_0 / 128) 1 := by dsimp only [_s5, _p4, stK]; rw [hd.2.1, e0]
  have e8 : _s8 = stK (j_0 / 128) 2 := by dsimp only [_s8, _p7, stK]; rw [hd.2.1, e0]
  have e11 : _s11 = stK (j_0 / 128) 3 := by dsimp only [_s11, _p10, stK]; rw [hd.2.1, e0]
  have e14 : _s14 = stK (j_0 / 128) 4 := by dsimp only [_s14, _p13, stK]; rw [hd.2.1, e0]
  have ep3 : _p3 = stV (j_0 / 128) 0 := by dsimp only [_p3, stV]; rw [e2]
  have ep6 : _p6 = stV (j_0 / 128) 1 := by dsimp only [_p6, stV]; rw [e5]
  have ep9 : _p9 = stV (j_0 / 128) 2 := by dsimp only [_p9, stV]; rw [e8]
  have ep12 : _p12 = stV (j_0 / 128) 3 := by dsimp only [_p12, stV]; rw [e11]
  have ep15 : _p15 = stV (j_0 / 128) 4 := by dsimp only [_p15, stV]; rw [e14]
  have e16 : _s16 = stVal6 (j_0 / 128) := by
    dsimp only [_s16, _p1, _p4, _p7, _p10, _p13, stVal6, stP0, stP1, stP2, stP3]
    simp (config := { zeta := false, zetaDelta := false }) only [hd.2.1, e0, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]; ite_dec_rfl
  simp (config := { zeta := false, zetaDelta := false }) only [hd.2.1, hd.2.2.2.1, hd.2.2.2.2, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15, e16]
  dsimp only [stNoHit] at hb
  exact hc_perm8_arith h_j_0_lo h_j_0_hi (by rw [← hb]; ite_dec_rfl)

/-- Pre-rewrite `stage_k_0` LHS `K`-index for groups 1, 3, 4, 5 equals `j_0`. -/
theorem hc_g1345_idx_lhs (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (let _s0 : ℤ := ((Int.tmod ((toSigned .w64 ((((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _p16 : Prop := (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14))))));
    let _p17 : Prop := (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14))))));
    let _p18 : Prop := (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14))))));
    let _p19 : Prop := (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14))))));
    let _s20 : ℤ := (if _p16 then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p17 then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    let _s21 : ℤ := (if _p16 then ((((if _p1 then (1 : ℤ) else 0) * (12 : ℤ)) - (9 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p17 then ((((if _p4 then (1 : ℤ) else 0) * (12 : ℤ)) - (7 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p7 then (1 : ℤ) else 0) * (12 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p10 then (1 : ℤ) else 0) * (12 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (12 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    let _p22 : Prop := (((((¬ (_p3 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s14))))));
    let _s23 : ℤ := (if _p22 then (_s20 * (-2 : ℤ)) else (0 : ℤ));
    (((((_s20 * (128 : ℤ)) + ((if ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s21 + (if _p22 then ((1 : ℤ) - _s21) else (0 : ℤ))) - (_s20 * (2 : ℤ))) - _s23) else (0 : ℤ)) * (64 : ℤ))) + (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (768 : ℤ))) + (_s23 * (64 : ℤ))) + ((j_0) % (64 : ℤ)))) = j_0 := by
  have hd := hc_j0_divs j_0 h_j_0_lo h_j_0_hi
  have ht := hc_j0_tdiv_tmod j_0 h_j_0_lo h_j_0_hi
  have hq0 : 0 ≤ j_0 / 128 := by omega
  have hq1 : j_0 / 128 < 32 := by omega
  have hm := hc_pipeline_master (j_0 / 128) hq0 hq1
  extract_lets _s0 _p1 _s2 _p3 _p4 _s5 _p6 _p7 _s8 _p9 _p10 _s11 _p12 _p13 _s14 _p15 _p16 _p17 _p18 _p19 _s20 _s21 _p22 _s23
  have e0 : _s0 = stS0 (j_0 / 128) := ht.2
  have e2 : _s2 = stK (j_0 / 128) 0 := by dsimp only [_s2, _p1, stK]; rw [ht.1, e0]
  have e5 : _s5 = stK (j_0 / 128) 1 := by dsimp only [_s5, _p4, stK]; rw [ht.1, e0]
  have e8 : _s8 = stK (j_0 / 128) 2 := by dsimp only [_s8, _p7, stK]; rw [ht.1, e0]
  have e11 : _s11 = stK (j_0 / 128) 3 := by dsimp only [_s11, _p10, stK]; rw [ht.1, e0]
  have e14 : _s14 = stK (j_0 / 128) 4 := by dsimp only [_s14, _p13, stK]; rw [ht.1, e0]
  have ep3 : _p3 = stV (j_0 / 128) 0 := by dsimp only [_p3, stV]; rw [e2]
  have ep6 : _p6 = stV (j_0 / 128) 1 := by dsimp only [_p6, stV]; rw [e5]
  have ep9 : _p9 = stV (j_0 / 128) 2 := by dsimp only [_p9, stV]; rw [e8]
  have ep12 : _p12 = stV (j_0 / 128) 3 := by dsimp only [_p12, stV]; rw [e11]
  have ep15 : _p15 = stV (j_0 / 128) 4 := by dsimp only [_p15, stV]; rw [e14]
  have ep16 : _p16 = stP0 (j_0 / 128) := by dsimp only [_p16, stP0]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep17 : _p17 = stP1 (j_0 / 128) := by dsimp only [_p17, stP1]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep18 : _p18 = stP2 (j_0 / 128) := by dsimp only [_p18, stP2]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep19 : _p19 = stP3 (j_0 / 128) := by dsimp only [_p19, stP3]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have e20 : _s20 = stVal6 (j_0 / 128) := by dsimp only [_s20, _p1, _p4, _p7, _p10, _p13, stVal6]; simp (config := { zeta := false, zetaDelta := false }) only [e0, ep16, ep17, ep18, ep19]
  have e21 : _s21 = stVal12 (j_0 / 128) := by dsimp only [_s21, _p1, _p4, _p7, _p10, _p13, stVal12]; simp (config := { zeta := false, zetaDelta := false }) only [e0, ep16, ep17, ep18, ep19]
  have ep22 : _p22 = stNoHit (j_0 / 128) := by dsimp only [_p22, stNoHit]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have e23 : _s23 = (if stNoHit (j_0 / 128) then stVal6 (j_0 / 128) * (-2) else 0) := by dsimp only [_s23]; simp (config := { zeta := false, zetaDelta := false }) only [ep22, e20]
  simp (config := { zeta := false, zetaDelta := false }) only [ht.1, hd.2.2.2.1, e20, e21, ep22, e23, hm.1, hm.2.1]
  exact hc_g1345_lhs_arith h_j_0_lo h_j_0_hi hm.2.2.1

/-- Pre-rewrite `stage_k_0` RHS / `stage_k_1` LHS `K`-index for groups 1, 3, 4, 5 equals `j_0`. -/
theorem hc_g1345_idx_rhs (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (let _s0 : ℤ := ((Int.tmod ((toSigned .w64 ((((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _p16 : Prop := (((((¬ (_p3 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s14))))));
    let _p17 : Prop := (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14))))));
    let _p18 : Prop := (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14))))));
    let _p19 : Prop := (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14))))));
    let _p20 : Prop := (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14))))));
    let _s21 : ℤ := (if _p17 then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p20 then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    let _s22 : ℤ := (if _p16 then (_s21 * (-2 : ℤ)) else (0 : ℤ));
    let _s23 : ℤ := (if _p17 then ((((if _p1 then (1 : ℤ) else 0) * (12 : ℤ)) - (9 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p4 then (1 : ℤ) else 0) * (12 : ℤ)) - (7 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p7 then (1 : ℤ) else 0) * (12 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p20 then ((((if _p10 then (1 : ℤ) else 0) * (12 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (12 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    (((((_s22 * (64 : ℤ)) + (_s21 * (128 : ℤ))) + (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (768 : ℤ))) + ((j_0) % (64 : ℤ))) + ((if ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s23 + (if _p16 then ((1 : ℤ) - _s23) else (0 : ℤ))) - (_s21 * (2 : ℤ))) - _s22) else (0 : ℤ)) * (64 : ℤ)))) = j_0 := by
  have hd := hc_j0_divs j_0 h_j_0_lo h_j_0_hi
  have ht := hc_j0_tdiv_tmod j_0 h_j_0_lo h_j_0_hi
  have hq0 : 0 ≤ j_0 / 128 := by omega
  have hq1 : j_0 / 128 < 32 := by omega
  have hm := hc_pipeline_master (j_0 / 128) hq0 hq1
  extract_lets _s0 _p1 _s2 _p3 _p4 _s5 _p6 _p7 _s8 _p9 _p10 _s11 _p12 _p13 _s14 _p15 _p16 _p17 _p18 _p19 _p20 _s21 _s22 _s23
  have e0 : _s0 = stS0 (j_0 / 128) := ht.2
  have e2 : _s2 = stK (j_0 / 128) 0 := by dsimp only [_s2, _p1, stK]; rw [ht.1, e0]
  have e5 : _s5 = stK (j_0 / 128) 1 := by dsimp only [_s5, _p4, stK]; rw [ht.1, e0]
  have e8 : _s8 = stK (j_0 / 128) 2 := by dsimp only [_s8, _p7, stK]; rw [ht.1, e0]
  have e11 : _s11 = stK (j_0 / 128) 3 := by dsimp only [_s11, _p10, stK]; rw [ht.1, e0]
  have e14 : _s14 = stK (j_0 / 128) 4 := by dsimp only [_s14, _p13, stK]; rw [ht.1, e0]
  have ep3 : _p3 = stV (j_0 / 128) 0 := by dsimp only [_p3, stV]; rw [e2]
  have ep6 : _p6 = stV (j_0 / 128) 1 := by dsimp only [_p6, stV]; rw [e5]
  have ep9 : _p9 = stV (j_0 / 128) 2 := by dsimp only [_p9, stV]; rw [e8]
  have ep12 : _p12 = stV (j_0 / 128) 3 := by dsimp only [_p12, stV]; rw [e11]
  have ep15 : _p15 = stV (j_0 / 128) 4 := by dsimp only [_p15, stV]; rw [e14]
  have ep16 : _p16 = stNoHit (j_0 / 128) := by dsimp only [_p16, stNoHit]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep17 : _p17 = stP0 (j_0 / 128) := by dsimp only [_p17, stP0]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep18 : _p18 = stP1 (j_0 / 128) := by dsimp only [_p18, stP1]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep19 : _p19 = stP2 (j_0 / 128) := by dsimp only [_p19, stP2]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep20 : _p20 = stP3 (j_0 / 128) := by dsimp only [_p20, stP3]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have e21 : _s21 = stVal6 (j_0 / 128) := by dsimp only [_s21, _p1, _p4, _p7, _p10, _p13, stVal6]; simp (config := { zeta := false, zetaDelta := false }) only [e0, ep17, ep18, ep19, ep20]
  have e22 : _s22 = (if stNoHit (j_0 / 128) then stVal6 (j_0 / 128) * (-2) else 0) := by dsimp only [_s22]; simp (config := { zeta := false, zetaDelta := false }) only [ep16, e21]
  have e23 : _s23 = stVal12 (j_0 / 128) := by dsimp only [_s23, _p1, _p4, _p7, _p10, _p13, stVal12]; simp (config := { zeta := false, zetaDelta := false }) only [e0, ep17, ep18, ep19, ep20]
  simp (config := { zeta := false, zetaDelta := false }) only [ht.1, hd.2.2.2.1, e21, e22, e23, ep16, hm.1, hm.2.1]
  exact hc_g1345_rhs_arith h_j_0_lo h_j_0_hi hm.2.2.1

/-- Pre-rewrite `stage_k_0` LHS sum body for group 0 (`tid = 0`). -/
theorem hc_g0_body_lhs (e_input_a e_input_b : List ℤ → ℝ) (ctaidX e_sz_M col j_0 : ℤ)
    (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (let _s0 : ℤ := ((Int.tmod ((toSigned .w64 ((((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _p16 : Prop := (((((¬ (_p3 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s14))))));
    let _p17 : Prop := (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14))))));
    let _p18 : Prop := (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14))))));
    let _p19 : Prop := (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14))))));
    let _p20 : Prop := (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14))))));
    let _s21 : ℤ := ((if _p16 then (0 : ℤ) else (((if _p17 then (0 : ℤ) else ((if _p18 then (0 : ℤ) else ((if _p19 then (0 : ℤ) else ((if _p20 then (0 : ℤ) else (16384 : ℤ)) + (16384 : ℤ))) + (16384 : ℤ))) + (16384 : ℤ))) + (16384 : ℤ)) % (4294967296 : ℤ))) / (2 : ℤ));
    let _s22 : ℤ := (_s21 + ((j_0) % (64 : ℤ)));
    let _s23 : ℤ := (((_s22 % (4096 : ℤ)) / (64 : ℤ)) + (ctaidX * (64 : ℤ)));
    let _s24 : ℤ := (if _p17 then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p20 then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    let _s25 : ℤ := (if _p17 then ((((if _p1 then (1 : ℤ) else 0) * (12 : ℤ)) - (9 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p4 then (1 : ℤ) else 0) * (12 : ℤ)) - (7 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p7 then (1 : ℤ) else 0) * (12 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p20 then ((((if _p10 then (1 : ℤ) else 0) * (12 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (12 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    let _s26 : ℤ := (if _p16 then (_s24 * (-2 : ℤ)) else (0 : ℤ));
    let _s27 : ℤ := (_s21 + ((j_0) % (8 : ℤ)));
    let _s28 : ℤ := (_s27 / (8 : ℤ));
    let _s29 : ℤ := ((_s28 + (((((j_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (8 : ℤ));
    let _s30 : ℤ := (_s22 / (64 : ℤ));
    let _s31 : ℤ := (_s30 % (8 : ℤ));
    (if (_s23 < e_sz_M) then ((e_input_a [(max (_s23) ((0 : ℤ))), ((((((((_s24 * (128 : ℤ)) + ((if ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s25 + (if _p16 then ((1 : ℤ) - _s25) else (0 : ℤ))) - (_s24 * (2 : ℤ))) - _s26) else (0 : ℤ)) * (64 : ℤ))) + ((((_s29 / (4 : ℤ)) + (_s31 / (4 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((_s29 / (2 : ℤ)) + (_s31 / (2 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (768 : ℤ))) + (_s27 % (8 : ℤ))) + ((((_s28 + _s30) + (((((j_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + (_s26 * (64 : ℤ)))]) * (e_input_b [col, j_0])) else (((0 : ℤ)) : ℝ))) =
    (if (ctaidX * 64 < e_sz_M) then (e_input_a [max (ctaidX * 64) 0, j_0] * e_input_b [col, j_0]) else ((0 : ℤ) : ℝ)) := by
  have hd := hc_j0_divs j_0 h_j_0_lo h_j_0_hi
  have ht := hc_j0_tdiv_tmod j_0 h_j_0_lo h_j_0_hi
  have hq0 : 0 ≤ j_0 / 128 := by omega
  have hq1 : j_0 / 128 < 32 := by omega
  have hm := hc_pipeline_master (j_0 / 128) hq0 hq1
  have hsm := (stSlot16kMod_eq (j_0 / 128) hq0 hq1).1
  extract_lets _s0 _p1 _s2 _p3 _p4 _s5 _p6 _p7 _s8 _p9 _p10 _s11 _p12 _p13 _s14 _p15 _p16 _p17 _p18 _p19 _p20 _s21 _s22 _s23 _s24 _s25 _s26 _s27 _s28 _s29 _s30 _s31
  have e0 : _s0 = stS0 (j_0 / 128) := ht.2
  have e2 : _s2 = stK (j_0 / 128) 0 := by dsimp only [_s2, _p1, stK]; rw [ht.1, e0]
  have e5 : _s5 = stK (j_0 / 128) 1 := by dsimp only [_s5, _p4, stK]; rw [ht.1, e0]
  have e8 : _s8 = stK (j_0 / 128) 2 := by dsimp only [_s8, _p7, stK]; rw [ht.1, e0]
  have e11 : _s11 = stK (j_0 / 128) 3 := by dsimp only [_s11, _p10, stK]; rw [ht.1, e0]
  have e14 : _s14 = stK (j_0 / 128) 4 := by dsimp only [_s14, _p13, stK]; rw [ht.1, e0]
  have ep3 : _p3 = stV (j_0 / 128) 0 := by dsimp only [_p3, stV]; rw [e2]
  have ep6 : _p6 = stV (j_0 / 128) 1 := by dsimp only [_p6, stV]; rw [e5]
  have ep9 : _p9 = stV (j_0 / 128) 2 := by dsimp only [_p9, stV]; rw [e8]
  have ep12 : _p12 = stV (j_0 / 128) 3 := by dsimp only [_p12, stV]; rw [e11]
  have ep15 : _p15 = stV (j_0 / 128) 4 := by dsimp only [_p15, stV]; rw [e14]
  have ep16 : _p16 = stNoHit (j_0 / 128) := by dsimp only [_p16, stNoHit]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep17 : _p17 = stP0 (j_0 / 128) := by dsimp only [_p17, stP0]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep18 : _p18 = stP1 (j_0 / 128) := by dsimp only [_p18, stP1]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep19 : _p19 = stP2 (j_0 / 128) := by dsimp only [_p19, stP2]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep20 : _p20 = stP3 (j_0 / 128) := by dsimp only [_p20, stP3]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have e21 : _s21 = 8192 * stS0 (j_0 / 128) := by
    dsimp only [_s21]; simp (config := { zeta := false, zetaDelta := false }) only [ep16, ep17, ep18, ep19, ep20]
    change stSlot16kMod (j_0 / 128) / 2 = _; rw [hsm]; exact hc_slot_half
  have e22 : _s22 = 8192 * stS0 (j_0 / 128) + j_0 % 64 := by dsimp only [_s22]; rw [e21]
  have e23 : _s23 = ctaidX * 64 := by dsimp only [_s23]; rw [e22]; exact hc_row0_lhs_eq h_j_0_lo
  have e24 : _s24 = stVal6 (j_0 / 128) := by dsimp only [_s24, _p1, _p4, _p7, _p10, _p13, stVal6]; simp (config := { zeta := false, zetaDelta := false }) only [e0, ep17, ep18, ep19, ep20]
  have e25 : _s25 = stVal12 (j_0 / 128) := by dsimp only [_s25, _p1, _p4, _p7, _p10, _p13, stVal12]; simp (config := { zeta := false, zetaDelta := false }) only [e0, ep17, ep18, ep19, ep20]
  have e26 : _s26 = (if stNoHit (j_0 / 128) then stVal6 (j_0 / 128) * (-2) else 0) := by dsimp only [_s26]; simp (config := { zeta := false, zetaDelta := false }) only [ep16, e24]
  have e27 : _s27 = 8192 * stS0 (j_0 / 128) + j_0 % 8 := by dsimp only [_s27]; rw [e21]
  have e28 : _s28 = 1024 * stS0 (j_0 / 128) := by dsimp only [_s28]; rw [e27]; exact hc_div8_8192 h_j_0_lo
  have e29 : _s29 = (j_0 / 8) % 8 := by dsimp only [_s29]; rw [e28, hd.2.2.2.2]; exact hc_mod8_1024
  have e30 : _s30 = 128 * stS0 (j_0 / 128) := by dsimp only [_s30]; rw [e22]; exact hc_div64_8192 h_j_0_lo
  have e31 : _s31 = 0 := by dsimp only [_s31]; rw [e30]; exact hc_mod8_128
  simp (config := { zeta := false, zetaDelta := false }) only [e23, e24, e25, e26, ep16, e27, e28, e29, e30, e31, ht.1, hd.2.2.2.1, hd.2.2.2.2, hm.1, hm.2.1]
  rw [hc_g02_col_lhs_arith h_j_0_lo h_j_0_hi hm.2.2.1]

/-- Pre-rewrite `stage_k_0` RHS / `stage_k_1` LHS sum body for group 0 (`tid = 0`). -/
theorem hc_g0_body_rhs (e_input_a e_input_b : List ℤ → ℝ) (ctaidX e_sz_M col j_0 : ℤ)
    (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (let _s0 : ℤ := ((Int.tmod ((toSigned .w64 ((((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _p16 : Prop := (((((¬ (_p3 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s14))))));
    let _p17 : Prop := (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14))))));
    let _p18 : Prop := (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14))))));
    let _p19 : Prop := (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14))))));
    let _p20 : Prop := (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14))))));
    let _s21 : ℤ := ((if _p16 then (0 : ℤ) else (((if _p17 then (0 : ℤ) else ((if _p18 then (0 : ℤ) else (((0 : ℤ) + (if _p19 then (0 : ℤ) else ((if _p20 then (0 : ℤ) else (16384 : ℤ)) + (16384 : ℤ)))) + (16384 : ℤ))) + (16384 : ℤ))) + (16384 : ℤ)) % (4294967296 : ℤ))) / (2 : ℤ));
    let _s22 : ℤ := (_s21 + ((j_0) % (64 : ℤ)));
    let _s23 : ℤ := (_s22 / (64 : ℤ));
    let _s24 : ℤ := ((_s23 % (64 : ℤ)) + (ctaidX * (64 : ℤ)));
    let _s25 : ℤ := (if _p17 then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p20 then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    let _s26 : ℤ := (if _p16 then (_s25 * (-2 : ℤ)) else (0 : ℤ));
    let _s27 : ℤ := ((_s21 + ((j_0) % (8 : ℤ))) / (8 : ℤ));
    let _s28 : ℤ := (_s27 + (((j_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)));
    let _s29 : ℤ := (if _p17 then ((((if _p1 then (1 : ℤ) else 0) * (12 : ℤ)) - (9 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p4 then (1 : ℤ) else 0) * (12 : ℤ)) - (7 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p7 then (1 : ℤ) else 0) * (12 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p20 then ((((if _p10 then (1 : ℤ) else 0) * (12 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (12 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    (if (_s24 < e_sz_M) then ((e_input_a [(max (_s24) ((0 : ℤ))), ((((((((_s26 * (64 : ℤ)) + ((_s21 + j_0) % (8 : ℤ))) + (_s25 * (128 : ℤ))) + ((((_s28 / (4 : ℤ)) + (_s22 / (256 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (768 : ℤ))) + ((if ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s29 + (if _p16 then ((1 : ℤ) - _s29) else (0 : ℤ))) - (_s25 * (2 : ℤ))) - _s26) else (0 : ℤ)) * (64 : ℤ))) + ((((_s27 + _s23) + (((j_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + (((((_s28 / (2 : ℤ)) % (4 : ℤ)) + ((_s22 / (128 : ℤ)) % (4 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))]) * (e_input_b [col, j_0])) else (((0 : ℤ)) : ℝ))) =
    (if (ctaidX * 64 < e_sz_M) then (e_input_a [max (ctaidX * 64) 0, j_0] * e_input_b [col, j_0]) else ((0 : ℤ) : ℝ)) := by
  have hd := hc_j0_divs j_0 h_j_0_lo h_j_0_hi
  have ht := hc_j0_tdiv_tmod j_0 h_j_0_lo h_j_0_hi
  have hq0 : 0 ≤ j_0 / 128 := by omega
  have hq1 : j_0 / 128 < 32 := by omega
  have hm := hc_pipeline_master (j_0 / 128) hq0 hq1
  have hsm := (stSlot16kMod_eq (j_0 / 128) hq0 hq1).2
  extract_lets _s0 _p1 _s2 _p3 _p4 _s5 _p6 _p7 _s8 _p9 _p10 _s11 _p12 _p13 _s14 _p15 _p16 _p17 _p18 _p19 _p20 _s21 _s22 _s23 _s24 _s25 _s26 _s27 _s28 _s29
  have e0 : _s0 = stS0 (j_0 / 128) := ht.2
  have e2 : _s2 = stK (j_0 / 128) 0 := by dsimp only [_s2, _p1, stK]; rw [ht.1, e0]
  have e5 : _s5 = stK (j_0 / 128) 1 := by dsimp only [_s5, _p4, stK]; rw [ht.1, e0]
  have e8 : _s8 = stK (j_0 / 128) 2 := by dsimp only [_s8, _p7, stK]; rw [ht.1, e0]
  have e11 : _s11 = stK (j_0 / 128) 3 := by dsimp only [_s11, _p10, stK]; rw [ht.1, e0]
  have e14 : _s14 = stK (j_0 / 128) 4 := by dsimp only [_s14, _p13, stK]; rw [ht.1, e0]
  have ep3 : _p3 = stV (j_0 / 128) 0 := by dsimp only [_p3, stV]; rw [e2]
  have ep6 : _p6 = stV (j_0 / 128) 1 := by dsimp only [_p6, stV]; rw [e5]
  have ep9 : _p9 = stV (j_0 / 128) 2 := by dsimp only [_p9, stV]; rw [e8]
  have ep12 : _p12 = stV (j_0 / 128) 3 := by dsimp only [_p12, stV]; rw [e11]
  have ep15 : _p15 = stV (j_0 / 128) 4 := by dsimp only [_p15, stV]; rw [e14]
  have ep16 : _p16 = stNoHit (j_0 / 128) := by dsimp only [_p16, stNoHit]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep17 : _p17 = stP0 (j_0 / 128) := by dsimp only [_p17, stP0]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep18 : _p18 = stP1 (j_0 / 128) := by dsimp only [_p18, stP1]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep19 : _p19 = stP2 (j_0 / 128) := by dsimp only [_p19, stP2]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep20 : _p20 = stP3 (j_0 / 128) := by dsimp only [_p20, stP3]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have e21 : _s21 = 8192 * stS0 (j_0 / 128) := by
    dsimp only [_s21]; simp (config := { zeta := false, zetaDelta := false }) only [ep16, ep17, ep18, ep19, ep20]
    change stSlot16kMod0 (j_0 / 128) / 2 = _; rw [hsm]; exact hc_slot_half
  have e22 : _s22 = 8192 * stS0 (j_0 / 128) + j_0 % 64 := by dsimp only [_s22]; rw [e21]
  have e23 : _s23 = 128 * stS0 (j_0 / 128) := by dsimp only [_s23]; rw [e22]; exact hc_div64_8192 h_j_0_lo
  have e24 : _s24 = ctaidX * 64 := by dsimp only [_s24]; rw [e23]; exact hc_row0_rhs_eq
  have e25 : _s25 = stVal6 (j_0 / 128) := by dsimp only [_s25, _p1, _p4, _p7, _p10, _p13, stVal6]; simp (config := { zeta := false, zetaDelta := false }) only [e0, ep17, ep18, ep19, ep20]
  have e26 : _s26 = (if stNoHit (j_0 / 128) then stVal6 (j_0 / 128) * (-2) else 0) := by dsimp only [_s26]; simp (config := { zeta := false, zetaDelta := false }) only [ep16, e25]
  have e27 : _s27 = 1024 * stS0 (j_0 / 128) := by dsimp only [_s27]; rw [e21]; exact hc_div8_8192 h_j_0_lo
  have e28 : _s28 = 1024 * stS0 (j_0 / 128) + j_0 / 8 := by dsimp only [_s28]; rw [e27, hd.2.2.2.2]
  have e29 : _s29 = stVal12 (j_0 / 128) := by dsimp only [_s29, _p1, _p4, _p7, _p10, _p13, stVal12]; simp (config := { zeta := false, zetaDelta := false }) only [e0, ep17, ep18, ep19, ep20]
  simp (config := { zeta := false, zetaDelta := false }) only [e24, e25, e26, ep16, e27, e28, e29, e21, e22, e23, ht.1, hd.2.2.2.1, hd.2.2.2.2, hm.1, hm.2.1]
  rw [hc_g02_col_rhs_arith h_j_0_lo h_j_0_hi hm.2.2.1]

/-- Pre-rewrite `stage_k_0` LHS sum body for group 2 (`tid = 32`). -/
theorem hc_g2_body_lhs (e_input_a e_input_b : List ℤ → ℝ) (ctaidX e_sz_M col j_0 : ℤ)
    (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (let _s0 : ℤ := ((Int.tmod ((toSigned .w64 ((((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _p16 : Prop := (((((¬ (_p3 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s14))))));
    let _p17 : Prop := (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14))))));
    let _p18 : Prop := (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14))))));
    let _p19 : Prop := (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14))))));
    let _p20 : Prop := (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14))))));
    let _s21 : ℤ := ((if _p16 then (0 : ℤ) else (((if _p17 then (0 : ℤ) else ((if _p18 then (0 : ℤ) else ((if _p19 then (0 : ℤ) else ((if _p20 then (0 : ℤ) else (16384 : ℤ)) + (16384 : ℤ))) + (16384 : ℤ))) + (16384 : ℤ))) + (16384 : ℤ)) % (4294967296 : ℤ))) / (2 : ℤ));
    let _s22 : ℤ := ((((_s21 + ((((j_0) % (64 : ℤ)) + (1024 : ℤ)) % (18446744073709551616 : ℤ))) % (4096 : ℤ)) / (64 : ℤ)) + (ctaidX * (64 : ℤ)));
    let _s23 : ℤ := (if _p17 then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p20 then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    let _s24 : ℤ := (if _p17 then ((((if _p1 then (1 : ℤ) else 0) * (12 : ℤ)) - (9 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p4 then (1 : ℤ) else 0) * (12 : ℤ)) - (7 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p7 then (1 : ℤ) else 0) * (12 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p20 then ((((if _p10 then (1 : ℤ) else 0) * (12 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (12 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    let _s25 : ℤ := (if _p16 then (_s23 * (-2 : ℤ)) else (0 : ℤ));
    let _s26 : ℤ := (_s21 + ((j_0) % (8 : ℤ)));
    let _s27 : ℤ := (_s26 / (8 : ℤ));
    let _s28 : ℤ := ((_s27 + (((((j_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (8 : ℤ));
    let _s29 : ℤ := ((_s21 + ((j_0) % (64 : ℤ))) / (64 : ℤ));
    let _s30 : ℤ := (_s29 % (8 : ℤ));
    (if (_s22 < e_sz_M) then ((e_input_a [(max (_s22) ((0 : ℤ))), ((((((((_s23 * (128 : ℤ)) + ((if ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s24 + (if _p16 then ((1 : ℤ) - _s24) else (0 : ℤ))) - (_s23 * (2 : ℤ))) - _s25) else (0 : ℤ)) * (64 : ℤ))) + ((((_s28 / (4 : ℤ)) + (_s30 / (4 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + ((((_s28 / (2 : ℤ)) + (_s30 / (2 : ℤ))) % (2 : ℤ)) * (16 : ℤ))) + (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (768 : ℤ))) + (_s26 % (8 : ℤ))) + ((((_s27 + _s29) + (((((j_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + (_s25 * (64 : ℤ)))]) * (e_input_b [col, j_0])) else (((0 : ℤ)) : ℝ))) =
    (if (16 + ctaidX * 64 < e_sz_M) then (e_input_a [max (16 + ctaidX * 64) 0, j_0] * e_input_b [col, j_0]) else ((0 : ℤ) : ℝ)) := by
  have hd := hc_j0_divs j_0 h_j_0_lo h_j_0_hi
  have ht := hc_j0_tdiv_tmod j_0 h_j_0_lo h_j_0_hi
  have hq0 : 0 ≤ j_0 / 128 := by omega
  have hq1 : j_0 / 128 < 32 := by omega
  have hm := hc_pipeline_master (j_0 / 128) hq0 hq1
  have hsm := (stSlot16kMod_eq (j_0 / 128) hq0 hq1).1
  extract_lets _s0 _p1 _s2 _p3 _p4 _s5 _p6 _p7 _s8 _p9 _p10 _s11 _p12 _p13 _s14 _p15 _p16 _p17 _p18 _p19 _p20 _s21 _s22 _s23 _s24 _s25 _s26 _s27 _s28 _s29 _s30
  have e0 : _s0 = stS0 (j_0 / 128) := ht.2
  have e2 : _s2 = stK (j_0 / 128) 0 := by dsimp only [_s2, _p1, stK]; rw [ht.1, e0]
  have e5 : _s5 = stK (j_0 / 128) 1 := by dsimp only [_s5, _p4, stK]; rw [ht.1, e0]
  have e8 : _s8 = stK (j_0 / 128) 2 := by dsimp only [_s8, _p7, stK]; rw [ht.1, e0]
  have e11 : _s11 = stK (j_0 / 128) 3 := by dsimp only [_s11, _p10, stK]; rw [ht.1, e0]
  have e14 : _s14 = stK (j_0 / 128) 4 := by dsimp only [_s14, _p13, stK]; rw [ht.1, e0]
  have ep3 : _p3 = stV (j_0 / 128) 0 := by dsimp only [_p3, stV]; rw [e2]
  have ep6 : _p6 = stV (j_0 / 128) 1 := by dsimp only [_p6, stV]; rw [e5]
  have ep9 : _p9 = stV (j_0 / 128) 2 := by dsimp only [_p9, stV]; rw [e8]
  have ep12 : _p12 = stV (j_0 / 128) 3 := by dsimp only [_p12, stV]; rw [e11]
  have ep15 : _p15 = stV (j_0 / 128) 4 := by dsimp only [_p15, stV]; rw [e14]
  have ep16 : _p16 = stNoHit (j_0 / 128) := by dsimp only [_p16, stNoHit]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep17 : _p17 = stP0 (j_0 / 128) := by dsimp only [_p17, stP0]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep18 : _p18 = stP1 (j_0 / 128) := by dsimp only [_p18, stP1]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep19 : _p19 = stP2 (j_0 / 128) := by dsimp only [_p19, stP2]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep20 : _p20 = stP3 (j_0 / 128) := by dsimp only [_p20, stP3]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have e21 : _s21 = 8192 * stS0 (j_0 / 128) := by
    dsimp only [_s21]; simp (config := { zeta := false, zetaDelta := false }) only [ep16, ep17, ep18, ep19, ep20]
    change stSlot16kMod (j_0 / 128) / 2 = _; rw [hsm]; exact hc_slot_half
  have e22 : _s22 = 16 + ctaidX * 64 := by dsimp only [_s22]; rw [e21]; exact hc_row2_lhs_eq h_j_0_lo
  have e23 : _s23 = stVal6 (j_0 / 128) := by dsimp only [_s23, _p1, _p4, _p7, _p10, _p13, stVal6]; simp (config := { zeta := false, zetaDelta := false }) only [e0, ep17, ep18, ep19, ep20]
  have e24 : _s24 = stVal12 (j_0 / 128) := by dsimp only [_s24, _p1, _p4, _p7, _p10, _p13, stVal12]; simp (config := { zeta := false, zetaDelta := false }) only [e0, ep17, ep18, ep19, ep20]
  have e25 : _s25 = (if stNoHit (j_0 / 128) then stVal6 (j_0 / 128) * (-2) else 0) := by dsimp only [_s25]; simp (config := { zeta := false, zetaDelta := false }) only [ep16, e23]
  have e26 : _s26 = 8192 * stS0 (j_0 / 128) + j_0 % 8 := by dsimp only [_s26]; rw [e21]
  have e27 : _s27 = 1024 * stS0 (j_0 / 128) := by dsimp only [_s27]; rw [e26]; exact hc_div8_8192 h_j_0_lo
  have e28 : _s28 = (j_0 / 8) % 8 := by dsimp only [_s28]; rw [e27, hd.2.2.2.2]; exact hc_mod8_1024
  have e29 : _s29 = 128 * stS0 (j_0 / 128) := by dsimp only [_s29]; rw [e21]; exact hc_div64_8192 h_j_0_lo
  have e30 : _s30 = 0 := by dsimp only [_s30]; rw [e29]; exact hc_mod8_128
  simp (config := { zeta := false, zetaDelta := false }) only [e22, e23, e24, e25, ep16, e26, e27, e28, e29, e30, ht.1, hd.2.2.2.1, hd.2.2.2.2, hm.1, hm.2.1]
  rw [hc_g02_col_lhs_arith h_j_0_lo h_j_0_hi hm.2.2.1]

/-- Pre-rewrite `stage_k_0` RHS / `stage_k_1` LHS sum body for group 2 (`tid = 32`). -/
theorem hc_g2_body_rhs (e_input_a e_input_b : List ℤ → ℝ) (ctaidX e_sz_M col j_0 : ℤ)
    (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (let _s0 : ℤ := ((Int.tmod ((toSigned .w64 ((((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _p16 : Prop := (((((¬ (_p3 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s14))))));
    let _p17 : Prop := (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14))))));
    let _p18 : Prop := (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14))))));
    let _p19 : Prop := (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14))))));
    let _p20 : Prop := (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14))))));
    let _s21 : ℤ := ((if _p16 then (0 : ℤ) else (((if _p17 then (0 : ℤ) else ((if _p18 then (0 : ℤ) else (((0 : ℤ) + (if _p19 then (0 : ℤ) else ((if _p20 then (0 : ℤ) else (16384 : ℤ)) + (16384 : ℤ)))) + (16384 : ℤ))) + (16384 : ℤ))) + (16384 : ℤ)) % (4294967296 : ℤ))) / (2 : ℤ));
    let _s22 : ℤ := (_s21 + ((j_0) % (64 : ℤ)));
    let _s23 : ℤ := (_s22 / (64 : ℤ));
    let _s24 : ℤ := ((((16 : ℤ) + _s23) % (64 : ℤ)) + (ctaidX * (64 : ℤ)));
    let _s25 : ℤ := (if _p17 then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p20 then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    let _s26 : ℤ := (if _p16 then (_s25 * (-2 : ℤ)) else (0 : ℤ));
    let _s27 : ℤ := ((_s21 + ((j_0) % (8 : ℤ))) / (8 : ℤ));
    let _s28 : ℤ := (_s27 + (((j_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)));
    let _s29 : ℤ := (if _p17 then ((((if _p1 then (1 : ℤ) else 0) * (12 : ℤ)) - (9 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p4 then (1 : ℤ) else 0) * (12 : ℤ)) - (7 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p7 then (1 : ℤ) else 0) * (12 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p20 then ((((if _p10 then (1 : ℤ) else 0) * (12 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (12 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    (if (_s24 < e_sz_M) then ((e_input_a [(max (_s24) ((0 : ℤ))), ((((((((_s26 * (64 : ℤ)) + ((_s21 + j_0) % (8 : ℤ))) + (_s25 * (128 : ℤ))) + ((((_s28 / (4 : ℤ)) + (_s22 / (256 : ℤ))) % (2 : ℤ)) * (32 : ℤ))) + (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (768 : ℤ))) + ((if ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s29 + (if _p16 then ((1 : ℤ) - _s29) else (0 : ℤ))) - (_s25 * (2 : ℤ))) - _s26) else (0 : ℤ)) * (64 : ℤ))) + ((((_s27 + _s23) + (((j_0) / (8 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (8 : ℤ))) + (((((_s28 / (2 : ℤ)) % (4 : ℤ)) + ((_s22 / (128 : ℤ)) % (4 : ℤ))) % (2 : ℤ)) * (16 : ℤ)))]) * (e_input_b [col, j_0])) else (((0 : ℤ)) : ℝ))) =
    (if (16 + ctaidX * 64 < e_sz_M) then (e_input_a [max (16 + ctaidX * 64) 0, j_0] * e_input_b [col, j_0]) else ((0 : ℤ) : ℝ)) := by
  have hd := hc_j0_divs j_0 h_j_0_lo h_j_0_hi
  have ht := hc_j0_tdiv_tmod j_0 h_j_0_lo h_j_0_hi
  have hq0 : 0 ≤ j_0 / 128 := by omega
  have hq1 : j_0 / 128 < 32 := by omega
  have hm := hc_pipeline_master (j_0 / 128) hq0 hq1
  have hsm := (stSlot16kMod_eq (j_0 / 128) hq0 hq1).2
  extract_lets _s0 _p1 _s2 _p3 _p4 _s5 _p6 _p7 _s8 _p9 _p10 _s11 _p12 _p13 _s14 _p15 _p16 _p17 _p18 _p19 _p20 _s21 _s22 _s23 _s24 _s25 _s26 _s27 _s28 _s29
  have e0 : _s0 = stS0 (j_0 / 128) := ht.2
  have e2 : _s2 = stK (j_0 / 128) 0 := by dsimp only [_s2, _p1, stK]; rw [ht.1, e0]
  have e5 : _s5 = stK (j_0 / 128) 1 := by dsimp only [_s5, _p4, stK]; rw [ht.1, e0]
  have e8 : _s8 = stK (j_0 / 128) 2 := by dsimp only [_s8, _p7, stK]; rw [ht.1, e0]
  have e11 : _s11 = stK (j_0 / 128) 3 := by dsimp only [_s11, _p10, stK]; rw [ht.1, e0]
  have e14 : _s14 = stK (j_0 / 128) 4 := by dsimp only [_s14, _p13, stK]; rw [ht.1, e0]
  have ep3 : _p3 = stV (j_0 / 128) 0 := by dsimp only [_p3, stV]; rw [e2]
  have ep6 : _p6 = stV (j_0 / 128) 1 := by dsimp only [_p6, stV]; rw [e5]
  have ep9 : _p9 = stV (j_0 / 128) 2 := by dsimp only [_p9, stV]; rw [e8]
  have ep12 : _p12 = stV (j_0 / 128) 3 := by dsimp only [_p12, stV]; rw [e11]
  have ep15 : _p15 = stV (j_0 / 128) 4 := by dsimp only [_p15, stV]; rw [e14]
  have ep16 : _p16 = stNoHit (j_0 / 128) := by dsimp only [_p16, stNoHit]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep17 : _p17 = stP0 (j_0 / 128) := by dsimp only [_p17, stP0]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep18 : _p18 = stP1 (j_0 / 128) := by dsimp only [_p18, stP1]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep19 : _p19 = stP2 (j_0 / 128) := by dsimp only [_p19, stP2]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep20 : _p20 = stP3 (j_0 / 128) := by dsimp only [_p20, stP3]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have e21 : _s21 = 8192 * stS0 (j_0 / 128) := by
    dsimp only [_s21]; simp (config := { zeta := false, zetaDelta := false }) only [ep16, ep17, ep18, ep19, ep20]
    change stSlot16kMod0 (j_0 / 128) / 2 = _; rw [hsm]; exact hc_slot_half
  have e22 : _s22 = 8192 * stS0 (j_0 / 128) + j_0 % 64 := by dsimp only [_s22]; rw [e21]
  have e23 : _s23 = 128 * stS0 (j_0 / 128) := by dsimp only [_s23]; rw [e22]; exact hc_div64_8192 h_j_0_lo
  have e24 : _s24 = 16 + ctaidX * 64 := by dsimp only [_s24]; rw [e23]; exact hc_row2_rhs_eq
  have e25 : _s25 = stVal6 (j_0 / 128) := by dsimp only [_s25, _p1, _p4, _p7, _p10, _p13, stVal6]; simp (config := { zeta := false, zetaDelta := false }) only [e0, ep17, ep18, ep19, ep20]
  have e26 : _s26 = (if stNoHit (j_0 / 128) then stVal6 (j_0 / 128) * (-2) else 0) := by dsimp only [_s26]; simp (config := { zeta := false, zetaDelta := false }) only [ep16, e25]
  have e27 : _s27 = 1024 * stS0 (j_0 / 128) := by dsimp only [_s27]; rw [e21]; exact hc_div8_8192 h_j_0_lo
  have e28 : _s28 = 1024 * stS0 (j_0 / 128) + j_0 / 8 := by dsimp only [_s28]; rw [e27, hd.2.2.2.2]
  have e29 : _s29 = stVal12 (j_0 / 128) := by dsimp only [_s29, _p1, _p4, _p7, _p10, _p13, stVal12]; simp (config := { zeta := false, zetaDelta := false }) only [e0, ep17, ep18, ep19, ep20]
  simp (config := { zeta := false, zetaDelta := false }) only [e24, e25, e26, ep16, e27, e28, e29, e21, e22, e23, ht.1, hd.2.2.2.1, hd.2.2.2.2, hm.1, hm.2.1]
  rw [hc_g02_col_rhs_arith h_j_0_lo h_j_0_hi hm.2.2.1]

/-- Sum-body wrapper for `hc_g1345_idx_lhs` (avoids `let`-unfolding at call sites). -/
theorem hc_g1345_body_lhs (f : ℤ → ℝ) (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (let _s0 : ℤ := ((Int.tmod ((toSigned .w64 ((((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _p16 : Prop := (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14))))));
    let _p17 : Prop := (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14))))));
    let _p18 : Prop := (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14))))));
    let _p19 : Prop := (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14))))));
    let _s20 : ℤ := (if _p16 then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p17 then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    let _s21 : ℤ := (if _p16 then ((((if _p1 then (1 : ℤ) else 0) * (12 : ℤ)) - (9 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p17 then ((((if _p4 then (1 : ℤ) else 0) * (12 : ℤ)) - (7 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p7 then (1 : ℤ) else 0) * (12 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p10 then (1 : ℤ) else 0) * (12 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (12 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    let _p22 : Prop := (((((¬ (_p3 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s14))))));
    let _s23 : ℤ := (if _p22 then (_s20 * (-2 : ℤ)) else (0 : ℤ));
    f (((((_s20 * (128 : ℤ)) + ((if ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s21 + (if _p22 then ((1 : ℤ) - _s21) else (0 : ℤ))) - (_s20 * (2 : ℤ))) - _s23) else (0 : ℤ)) * (64 : ℤ))) + (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (768 : ℤ))) + (_s23 * (64 : ℤ))) + ((j_0) % (64 : ℤ)))) = f j_0 := by
  have hd := hc_j0_divs j_0 h_j_0_lo h_j_0_hi
  have ht := hc_j0_tdiv_tmod j_0 h_j_0_lo h_j_0_hi
  have hq0 : 0 ≤ j_0 / 128 := by omega
  have hq1 : j_0 / 128 < 32 := by omega
  have hm := hc_pipeline_master (j_0 / 128) hq0 hq1
  extract_lets _s0 _p1 _s2 _p3 _p4 _s5 _p6 _p7 _s8 _p9 _p10 _s11 _p12 _p13 _s14 _p15 _p16 _p17 _p18 _p19 _s20 _s21 _p22 _s23
  have e0 : _s0 = stS0 (j_0 / 128) := ht.2
  have e2 : _s2 = stK (j_0 / 128) 0 := by dsimp only [_s2, _p1, stK]; rw [ht.1, e0]
  have e5 : _s5 = stK (j_0 / 128) 1 := by dsimp only [_s5, _p4, stK]; rw [ht.1, e0]
  have e8 : _s8 = stK (j_0 / 128) 2 := by dsimp only [_s8, _p7, stK]; rw [ht.1, e0]
  have e11 : _s11 = stK (j_0 / 128) 3 := by dsimp only [_s11, _p10, stK]; rw [ht.1, e0]
  have e14 : _s14 = stK (j_0 / 128) 4 := by dsimp only [_s14, _p13, stK]; rw [ht.1, e0]
  have ep3 : _p3 = stV (j_0 / 128) 0 := by dsimp only [_p3, stV]; rw [e2]
  have ep6 : _p6 = stV (j_0 / 128) 1 := by dsimp only [_p6, stV]; rw [e5]
  have ep9 : _p9 = stV (j_0 / 128) 2 := by dsimp only [_p9, stV]; rw [e8]
  have ep12 : _p12 = stV (j_0 / 128) 3 := by dsimp only [_p12, stV]; rw [e11]
  have ep15 : _p15 = stV (j_0 / 128) 4 := by dsimp only [_p15, stV]; rw [e14]
  have ep16 : _p16 = stP0 (j_0 / 128) := by dsimp only [_p16, stP0]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep17 : _p17 = stP1 (j_0 / 128) := by dsimp only [_p17, stP1]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep18 : _p18 = stP2 (j_0 / 128) := by dsimp only [_p18, stP2]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep19 : _p19 = stP3 (j_0 / 128) := by dsimp only [_p19, stP3]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have e20 : _s20 = stVal6 (j_0 / 128) := by dsimp only [_s20, _p1, _p4, _p7, _p10, _p13, stVal6]; simp (config := { zeta := false, zetaDelta := false }) only [e0, ep16, ep17, ep18, ep19]
  have e21 : _s21 = stVal12 (j_0 / 128) := by dsimp only [_s21, _p1, _p4, _p7, _p10, _p13, stVal12]; simp (config := { zeta := false, zetaDelta := false }) only [e0, ep16, ep17, ep18, ep19]
  have ep22 : _p22 = stNoHit (j_0 / 128) := by dsimp only [_p22, stNoHit]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have e23 : _s23 = (if stNoHit (j_0 / 128) then stVal6 (j_0 / 128) * (-2) else 0) := by dsimp only [_s23]; simp (config := { zeta := false, zetaDelta := false }) only [ep22, e20]
  simp (config := { zeta := false, zetaDelta := false }) only [ht.1, hd.2.2.2.1, e20, e21, ep22, e23, hm.1, hm.2.1]
  rw [hc_g1345_lhs_arith h_j_0_lo h_j_0_hi hm.2.2.1]

/-- Sum-body wrapper for `hc_g1345_idx_rhs` (avoids `let`-unfolding at call sites). -/
theorem hc_g1345_body_rhs (f : ℤ → ℝ) (j_0 : ℤ) (h_j_0_lo : (0 : ℤ) ≤ j_0) (h_j_0_hi : j_0 < (4096 : ℤ)) :
    (let _s0 : ℤ := ((Int.tmod ((toSigned .w64 ((((((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ)) + ((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ))) % (18446744073709551616 : ℤ))))) ((6 : ℤ))) % (18446744073709551616 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _p16 : Prop := (((((¬ (_p3 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)))) ≤ (toSigned .w64 (_s14))))));
    let _p17 : Prop := (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14))))));
    let _p18 : Prop := (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14))))));
    let _p19 : Prop := (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14))))));
    let _p20 : Prop := (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14))))));
    let _s21 : ℤ := (if _p17 then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p20 then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    let _s22 : ℤ := (if _p16 then (_s21 * (-2 : ℤ)) else (0 : ℤ));
    let _s23 : ℤ := (if _p17 then ((((if _p1 then (1 : ℤ) else 0) * (12 : ℤ)) - (9 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p18 then ((((if _p4 then (1 : ℤ) else 0) * (12 : ℤ)) - (7 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p19 then ((((if _p7 then (1 : ℤ) else 0) * (12 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if _p20 then ((((if _p10 then (1 : ℤ) else 0) * (12 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (12 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    f (((((_s22 * (64 : ℤ)) + (_s21 * (128 : ℤ))) + (((Int.tdiv ((toSigned .w64 ((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ))))) ((3 : ℤ))) % (18446744073709551616 : ℤ)) * (768 : ℤ))) + ((j_0) % (64 : ℤ))) + ((if ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) = 1) then (((_s23 + (if _p16 then ((1 : ℤ) - _s23) else (0 : ℤ))) - (_s21 * (2 : ℤ))) - _s22) else (0 : ℤ)) * (64 : ℤ)))) = f j_0 := by
  have hd := hc_j0_divs j_0 h_j_0_lo h_j_0_hi
  have ht := hc_j0_tdiv_tmod j_0 h_j_0_lo h_j_0_hi
  have hq0 : 0 ≤ j_0 / 128 := by omega
  have hq1 : j_0 / 128 < 32 := by omega
  have hm := hc_pipeline_master (j_0 / 128) hq0 hq1
  extract_lets _s0 _p1 _s2 _p3 _p4 _s5 _p6 _p7 _s8 _p9 _p10 _s11 _p12 _p13 _s14 _p15 _p16 _p17 _p18 _p19 _p20 _s21 _s22 _s23
  have e0 : _s0 = stS0 (j_0 / 128) := ht.2
  have e2 : _s2 = stK (j_0 / 128) 0 := by dsimp only [_s2, _p1, stK]; rw [ht.1, e0]
  have e5 : _s5 = stK (j_0 / 128) 1 := by dsimp only [_s5, _p4, stK]; rw [ht.1, e0]
  have e8 : _s8 = stK (j_0 / 128) 2 := by dsimp only [_s8, _p7, stK]; rw [ht.1, e0]
  have e11 : _s11 = stK (j_0 / 128) 3 := by dsimp only [_s11, _p10, stK]; rw [ht.1, e0]
  have e14 : _s14 = stK (j_0 / 128) 4 := by dsimp only [_s14, _p13, stK]; rw [ht.1, e0]
  have ep3 : _p3 = stV (j_0 / 128) 0 := by dsimp only [_p3, stV]; rw [e2]
  have ep6 : _p6 = stV (j_0 / 128) 1 := by dsimp only [_p6, stV]; rw [e5]
  have ep9 : _p9 = stV (j_0 / 128) 2 := by dsimp only [_p9, stV]; rw [e8]
  have ep12 : _p12 = stV (j_0 / 128) 3 := by dsimp only [_p12, stV]; rw [e11]
  have ep15 : _p15 = stV (j_0 / 128) 4 := by dsimp only [_p15, stV]; rw [e14]
  have ep16 : _p16 = stNoHit (j_0 / 128) := by dsimp only [_p16, stNoHit]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep17 : _p17 = stP0 (j_0 / 128) := by dsimp only [_p17, stP0]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep18 : _p18 = stP1 (j_0 / 128) := by dsimp only [_p18, stP1]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep19 : _p19 = stP2 (j_0 / 128) := by dsimp only [_p19, stP2]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have ep20 : _p20 = stP3 (j_0 / 128) := by dsimp only [_p20, stP3]; rw [ht.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
  have e21 : _s21 = stVal6 (j_0 / 128) := by dsimp only [_s21, _p1, _p4, _p7, _p10, _p13, stVal6]; simp (config := { zeta := false, zetaDelta := false }) only [e0, ep17, ep18, ep19, ep20]
  have e22 : _s22 = (if stNoHit (j_0 / 128) then stVal6 (j_0 / 128) * (-2) else 0) := by dsimp only [_s22]; simp (config := { zeta := false, zetaDelta := false }) only [ep16, e21]
  have e23 : _s23 = stVal12 (j_0 / 128) := by dsimp only [_s23, _p1, _p4, _p7, _p10, _p13, stVal12]; simp (config := { zeta := false, zetaDelta := false }) only [e0, ep17, ep18, ep19, ep20]
  simp (config := { zeta := false, zetaDelta := false }) only [ht.1, hd.2.2.2.1, e21, e22, e23, ep16, hm.1, hm.2.1]
  rw [hc_g1345_rhs_arith h_j_0_lo h_j_0_hi hm.2.2.1]

/-- Sum-level permutation wrapper for groups 1, 3, 4, 5 (`rule_step_26` / `rule_step_28`). -/
theorem hc_sum_perm_64 (f : ℤ → ℤ → ℝ) :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (let _s0 : ℤ := ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _s16 : ℤ := (if (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    f j_0 (((((((if (((((¬ (_p3 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s14)))))) then (_s16 * (-2 : ℤ)) else (0 : ℤ)) * (64 : ℤ)) + (_s16 * (128 : ℤ))) + (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) * (768 : ℤ))) + ((j_0) % (64 : ℤ))) + ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ)))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), f j_0 j_0) := by
  refine Finset.sum_congr rfl fun j_0 hj => ?_
  have ⟨h_j_0_lo, h_j_0_hi⟩ := Finset.mem_Ico.mp hj
  have hd := hc_j0_divs j_0 h_j_0_lo h_j_0_hi
  have hq0 : 0 ≤ j_0 / 128 := by omega
  have hq1 : j_0 / 128 < 32 := by omega
  have h3 := (hc_pipeline_master (j_0 / 128) hq0 hq1).2.2.1
  extract_lets _s0 _p1 _s2 _p3 _p4 _s5 _p6 _p7 _s8 _p9 _p10 _s11 _p12 _p13 _s14 _p15 _s16
  have e0 : _s0 = stS0 (j_0 / 128) := by dsimp only [_s0, stS0]; rw [hd.1, hd.2.2.1]
  have e2 : _s2 = stK (j_0 / 128) 0 := by dsimp only [_s2, _p1, stK]; rw [hd.2.1, e0]
  have e5 : _s5 = stK (j_0 / 128) 1 := by dsimp only [_s5, _p4, stK]; rw [hd.2.1, e0]
  have e8 : _s8 = stK (j_0 / 128) 2 := by dsimp only [_s8, _p7, stK]; rw [hd.2.1, e0]
  have e11 : _s11 = stK (j_0 / 128) 3 := by dsimp only [_s11, _p10, stK]; rw [hd.2.1, e0]
  have e14 : _s14 = stK (j_0 / 128) 4 := by dsimp only [_s14, _p13, stK]; rw [hd.2.1, e0]
  have ep3 : _p3 = stV (j_0 / 128) 0 := by dsimp only [_p3, stV]; rw [e2]
  have ep6 : _p6 = stV (j_0 / 128) 1 := by dsimp only [_p6, stV]; rw [e5]
  have ep9 : _p9 = stV (j_0 / 128) 2 := by dsimp only [_p9, stV]; rw [e8]
  have ep12 : _p12 = stV (j_0 / 128) 3 := by dsimp only [_p12, stV]; rw [e11]
  have ep15 : _p15 = stV (j_0 / 128) 4 := by dsimp only [_p15, stV]; rw [e14]
  have e16 : _s16 = stVal6 (j_0 / 128) := by
    dsimp only [_s16, _p1, _p4, _p7, _p10, _p13, stVal6, stP0, stP1, stP2, stP3]
    simp (config := { zeta := false, zetaDelta := false }) only [hd.2.1, e0, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
    ite_dec_rfl
  simp (config := { zeta := false, zetaDelta := false }) only [hd.2.1, hd.2.2.2.1, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15, e16]
  have hnh : (if ((((¬ (stV (j_0 / 128) 0 ∧ toSigned .w64 (j_0 / 128 / 2 / 3) ≤ toSigned .w64 (stK (j_0 / 128) 0))) ∧
      (¬ (stV (j_0 / 128) 1 ∧ toSigned .w64 (j_0 / 128 / 2 / 3) ≤ toSigned .w64 (stK (j_0 / 128) 1)))) ∧
      (¬ (stV (j_0 / 128) 2 ∧ toSigned .w64 (j_0 / 128 / 2 / 3) ≤ toSigned .w64 (stK (j_0 / 128) 2)))) ∧
      (¬ (stV (j_0 / 128) 3 ∧ toSigned .w64 (j_0 / 128 / 2 / 3) ≤ toSigned .w64 (stK (j_0 / 128) 3)))) ∧
      (¬ (stV (j_0 / 128) 4 ∧ toSigned .w64 (j_0 / 128 / 2 / 3) ≤ toSigned .w64 (stK (j_0 / 128) 4)))
      then stVal6 (j_0 / 128) * (-2) else 0) =
      (if stNoHit (j_0 / 128) then stVal6 (j_0 / 128) * (-2) else 0) := by
    dsimp only [stNoHit]; ite_dec_rfl
  rw [hnh, hc_perm64_arith h_j_0_lo h_j_0_hi h3]

/-- Sum-level permutation wrapper for groups 0 & 2 (`rule_step_50` / `rule_step_51`). -/
theorem hc_sum_perm_8 (f : ℤ → ℤ → ℝ) :
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), (let _s0 : ℤ := ((((((j_0) / (1024 : ℤ)) % (18446744073709551616 : ℤ)) * (2 : ℤ)) + (((((j_0) / (128 : ℤ)) % (18446744073709551616 : ℤ))) % (8 : ℤ))) % (6 : ℤ));
    let _p1 : Prop := ((0 : ℤ) < (toSigned .w64 (_s0)));
    let _s2 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p1 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p3 : Prop := (((((_s2) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s2)) < (6 : ℤ)));
    let _p4 : Prop := ((1 : ℤ) < (toSigned .w64 (_s0)));
    let _s5 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p4 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p6 : Prop := (((((_s5) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s5)) < (6 : ℤ)));
    let _p7 : Prop := ((2 : ℤ) < (toSigned .w64 (_s0)));
    let _s8 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p7 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p9 : Prop := (((((_s8) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s8)) < (6 : ℤ)));
    let _p10 : Prop := ((3 : ℤ) < (toSigned .w64 (_s0)));
    let _s11 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p10 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p12 : Prop := (((((_s11) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s11)) < (6 : ℤ)));
    let _p13 : Prop := ((4 : ℤ) < (toSigned .w64 (_s0)));
    let _s14 : ℤ := (((((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) + (if _p13 then (1 : ℤ) else 0)) - (1 : ℤ)) % (18446744073709551616 : ℤ));
    let _p15 : Prop := (((((_s14) / (9223372036854775808 : ℤ)) * (9223372036854775808 : ℤ)) = (0 : ℤ)) ∧ ((toSigned .w64 (_s14)) < (6 : ℤ)));
    let _s16 : ℤ := (if (((((_p3 ∧ (¬ ((toSigned .w64 (_s2)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s2)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p1 then (1 : ℤ) else 0) * (6 : ℤ)) - (5 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p6 ∧ (¬ ((toSigned .w64 (_s5)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s5)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s5)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p4 then (1 : ℤ) else 0) * (6 : ℤ)) - (4 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p9 ∧ (¬ ((toSigned .w64 (_s8)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s8)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s8)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p7 then (1 : ℤ) else 0) * (6 : ℤ)) - (3 : ℤ)) % (18446744073709551616 : ℤ)) else (if (((((_p12 ∧ (¬ ((toSigned .w64 (_s11)) < (toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ))))))) ∧ (¬ (_p3 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s2)))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (_s11)) < (toSigned .w64 (_s8)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (_s11)) ≤ (toSigned .w64 (_s14)))))) then ((((if _p10 then (1 : ℤ) else 0) * (6 : ℤ)) - (2 : ℤ)) % (18446744073709551616 : ℤ)) else ((((if _p13 then (1 : ℤ) else 0) * (6 : ℤ)) - (1 : ℤ)) % (18446744073709551616 : ℤ))))));
    f j_0 ((((((((((if (((((¬ (_p3 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s2))))) ∧ (¬ (_p6 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s5)))))) ∧ (¬ (_p9 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s8)))))) ∧ (¬ (_p12 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s11)))))) ∧ (¬ (_p15 ∧ ((toSigned .w64 (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)))) ≤ (toSigned .w64 (_s14)))))) then (_s16 * (-2 : ℤ)) else (0 : ℤ)) * (64 : ℤ)) + (j_0 % (8 : ℤ))) + (_s16 * (128 : ℤ))) + ((((((j_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) / (4 : ℤ)) % (2 : ℤ)) * (32 : ℤ))) + (((((j_0) / (256 : ℤ)) % (18446744073709551616 : ℤ)) / (3 : ℤ)) * (768 : ℤ))) + ((((((j_0) / (64 : ℤ)) % (18446744073709551616 : ℤ))) % (2 : ℤ)) * (64 : ℤ))) + (((((j_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) % (2 : ℤ)) * (8 : ℤ))) + ((((((j_0) / (8 : ℤ)) % (18446744073709551616 : ℤ)) / (2 : ℤ)) % (2 : ℤ)) * (16 : ℤ)))))) =
    (∑ j_0 ∈ Finset.Ico ((0 : ℤ)) ((4096 : ℤ)), f j_0 j_0) := by
  refine Finset.sum_congr rfl fun j_0 hj => ?_
  have ⟨h_j_0_lo, h_j_0_hi⟩ := Finset.mem_Ico.mp hj
  have hd := hc_j0_divs j_0 h_j_0_lo h_j_0_hi
  have hq0 : 0 ≤ j_0 / 128 := by omega
  have hq1 : j_0 / 128 < 32 := by omega
  have h3 := (hc_pipeline_master (j_0 / 128) hq0 hq1).2.2.1
  extract_lets _s0 _p1 _s2 _p3 _p4 _s5 _p6 _p7 _s8 _p9 _p10 _s11 _p12 _p13 _s14 _p15 _s16
  have e0 : _s0 = stS0 (j_0 / 128) := by dsimp only [_s0, stS0]; rw [hd.1, hd.2.2.1]
  have e2 : _s2 = stK (j_0 / 128) 0 := by dsimp only [_s2, _p1, stK]; rw [hd.2.1, e0]
  have e5 : _s5 = stK (j_0 / 128) 1 := by dsimp only [_s5, _p4, stK]; rw [hd.2.1, e0]
  have e8 : _s8 = stK (j_0 / 128) 2 := by dsimp only [_s8, _p7, stK]; rw [hd.2.1, e0]
  have e11 : _s11 = stK (j_0 / 128) 3 := by dsimp only [_s11, _p10, stK]; rw [hd.2.1, e0]
  have e14 : _s14 = stK (j_0 / 128) 4 := by dsimp only [_s14, _p13, stK]; rw [hd.2.1, e0]
  have ep3 : _p3 = stV (j_0 / 128) 0 := by dsimp only [_p3, stV]; rw [e2]
  have ep6 : _p6 = stV (j_0 / 128) 1 := by dsimp only [_p6, stV]; rw [e5]
  have ep9 : _p9 = stV (j_0 / 128) 2 := by dsimp only [_p9, stV]; rw [e8]
  have ep12 : _p12 = stV (j_0 / 128) 3 := by dsimp only [_p12, stV]; rw [e11]
  have ep15 : _p15 = stV (j_0 / 128) 4 := by dsimp only [_p15, stV]; rw [e14]
  have e16 : _s16 = stVal6 (j_0 / 128) := by
    dsimp only [_s16, _p1, _p4, _p7, _p10, _p13, stVal6, stP0, stP1, stP2, stP3]
    simp (config := { zeta := false, zetaDelta := false }) only [hd.2.1, e0, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15]
    ite_dec_rfl
  simp (config := { zeta := false, zetaDelta := false }) only [hd.2.1, hd.2.2.2.1, hd.2.2.2.2, e2, e5, e8, e11, e14, ep3, ep6, ep9, ep12, ep15, e16]
  have hnh : (if ((((¬ (stV (j_0 / 128) 0 ∧ toSigned .w64 (j_0 / 128 / 2 / 3) ≤ toSigned .w64 (stK (j_0 / 128) 0))) ∧
      (¬ (stV (j_0 / 128) 1 ∧ toSigned .w64 (j_0 / 128 / 2 / 3) ≤ toSigned .w64 (stK (j_0 / 128) 1)))) ∧
      (¬ (stV (j_0 / 128) 2 ∧ toSigned .w64 (j_0 / 128 / 2 / 3) ≤ toSigned .w64 (stK (j_0 / 128) 2)))) ∧
      (¬ (stV (j_0 / 128) 3 ∧ toSigned .w64 (j_0 / 128 / 2 / 3) ≤ toSigned .w64 (stK (j_0 / 128) 3)))) ∧
      (¬ (stV (j_0 / 128) 4 ∧ toSigned .w64 (j_0 / 128 / 2 / 3) ≤ toSigned .w64 (stK (j_0 / 128) 4)))
      then stVal6 (j_0 / 128) * (-2) else 0) =
      (if stNoHit (j_0 / 128) then stVal6 (j_0 / 128) * (-2) else 0) := by
    dsimp only [stNoHit]; ite_dec_rfl
  rw [hnh, hc_perm8_arith h_j_0_lo h_j_0_hi h3]

end DeepGEMM.sm100_tf32_hc_prenorm_gemm_impl.sm100_45d9ef0842.Functional.Common
