import Reconstruct.CertTactic

import CuTe.flash_attention_4.src.flash_attn.cute.compute_block_sparsity
import CuTe.flash_attention_4.tests.cute.mask_mod_definitions

set_option maxHeartbeats 800000

/-!
# Release-Clean `ProofCore` Functional Certificate: FA-4 `BlockSparsityKernel` — Write 1, Site 1337 (`mask_block_idx`, output view 2)

Proves (strictly inside `ProofCore`, zero `Check`, zero `ErrorBound`, zero SMT, zero `sorryAx`,
zero `native_decide`):
1. Exact pure-math rank/inverse combinatorics (`kindRank_lt_kindCount`, `kindRank_strictMono_of_true`,
   `kindAt_kindRank_eq`) for `BlockSparsityKernel_spec`'s `kindCount`/`kindRank`/`kindAt`.
2. Value-equivalence milestones (`milestone_kl_eq_normK`, `milestone_normK_eq_normS`,
   `milestone_normS_eq_rawS`, `milestone_kl_eq_rawS`): at site 1337 (`st.global.b32 [%rd, %r159]`
   writing `mask_block_idx[b, h, qb, r]`), under the `:249` loop invariant (`r = kindRank blocks.1 b h qb kb`)
   and the active-block store guard (`blocks.1[b, h, qb, kb] = true`), the stored signed 32-bit
   PTX value `toSigned .w32 ((kb.val : ℤ) % 2^32)` equals
   `(BlockSparsityKernel_spec B H Lq Lk 128 128 mini_causal).f_machine state input`'s
   `mask_block_idx[b, h, qb, r]`.
3. `unwritten_tail_preserves_old`: for every tail entry `r ≥ kindCount blocks.1 b h qb`,
   `f_machine.mask_block_idx[b, h, qb, r] = state.mask_block_idx[b, h, qb, r]` (matching the
   `Concrete` frame theorem on unwritten cells of partial-write state view 2).
4. `race_free_mini_causal_exact`: exact closed-form characterization on the Issue #3195 race-free
   domain `1 ≤ Lk ≤ 128` (`cdiv Lk 128 = 1`, single iteration `kb = 0`).
5. `denote_normKernel_eq_normSpec`: exact `SymTerm.denote` identity on `termNormKernel`/`termNormSpec`.
-/

namespace FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Functional.Write1_Site1337

open PtxSem.Semantics PtxSem.Symbolic SymValue PtxSem.Symbolic.Reconstruct
open CuTe.flash_attention_4.src.flash_attn.cute.compute_block_sparsity
open CuTe.flash_attention_4.tests.cute.mask_mod_definitions
open scoped Classical

/-! ## 1. Pure-Math Rank / Inverse Combinatorics (`kindRank` ↔ `kindAt`) -/

theorem kindRank_lt_kindCount {B H M N : ℕ} (isKind : Spec.Tensor Bool [B, H, M, N])
    (b : Fin B) (h : Fin H) (qb : Fin M) (kb : Fin N)
    (hact : isKind[b, h, qb, kb] = true) :
    kindRank isKind b h qb kb < kindCount isKind b h qb := by
  unfold kindRank kindCount
  apply Finset.sum_lt_sum
  · intro kb' _
    by_cases hlt : (kb' : ℕ) < kb <;> by_cases hk : isKind[b, h, qb, kb'] = true <;> simp [hlt, hk]
  · refine ⟨kb, Finset.mem_univ kb, ?_⟩
    simp [hact]

theorem kindRank_strictMono_of_true {B H M N : ℕ} (isKind : Spec.Tensor Bool [B, H, M, N])
    (b : Fin B) (h : Fin H) (qb : Fin M) {kb₁ kb₂ : Fin N}
    (hlt : kb₁.val < kb₂.val) (hact₁ : isKind[b, h, qb, kb₁] = true) :
    kindRank isKind b h qb kb₁ < kindRank isKind b h qb kb₂ := by
  unfold kindRank
  apply Finset.sum_lt_sum
  · intro kb' _
    by_cases h1 : (kb' : ℕ) < kb₁
    · have h2 : (kb' : ℕ) < kb₂ := lt_trans h1 hlt
      by_cases hk : isKind[b, h, qb, kb'] = true <;> simp [h1, h2, hk]
    · by_cases h2 : (kb' : ℕ) < kb₂ <;> by_cases hk : isKind[b, h, qb, kb'] = true <;> simp [h1, h2, hk]
  · refine ⟨kb₁, Finset.mem_univ kb₁, ?_⟩
    simp [hlt, hact₁]

theorem kindRank_inj_of_true {B H M N : ℕ} (isKind : Spec.Tensor Bool [B, H, M, N])
    (b : Fin B) (h : Fin H) (qb : Fin M) {kb₁ kb₂ : Fin N}
    (hact₁ : isKind[b, h, qb, kb₁] = true) (hact₂ : isKind[b, h, qb, kb₂] = true)
    (heq : kindRank isKind b h qb kb₁ = kindRank isKind b h qb kb₂) :
    kb₁ = kb₂ := by
  rcases lt_trichotomy kb₁.val kb₂.val with hlt | hval | hgt
  · exact absurd heq (Nat.ne_of_lt (kindRank_strictMono_of_true isKind b h qb hlt hact₁))
  · exact Fin.ext hval
  · exact absurd heq.symm (Nat.ne_of_lt (kindRank_strictMono_of_true isKind b h qb hgt hact₂))

theorem kindAt_kindRank_eq {B H M N : ℕ} (isKind : Spec.Tensor Bool [B, H, M, N])
    (b : Fin B) (h : Fin H) (qb : Fin M) (kb : Fin N)
    (hact : isKind[b, h, qb, kb] = true) :
    kindAt isKind b h qb (kindRank isKind b h qb kb) = (kb.val : ℤ) := by
  unfold kindAt
  rw [Finset.sum_eq_single kb]
  · simp [hact]
  · intro kb' _ hne
    by_cases hcond : isKind[b, h, qb, kb'] = true ∧ kindRank isKind b h qb kb' = kindRank isKind b h qb kb
    · exact absurd (kindRank_inj_of_true isKind b h qb hcond.1 hact hcond.2) hne
    · simp [hcond]
  · intro hmem; exact absurd (Finset.mem_univ kb) hmem

/-! ## 2. Goal Environment & Context Hypotheses (`CertHyps`) -/

/-- Bundled certificate context hypotheses for Write 1, Site 1337 (`mask_block_idx`, output view 2):
signed-32-bit launch bounds, `:249` loop-carried rank invariant (`r = kindRank blocks.1 b h qb kb`),
and active mask-block guard (`blocks.1[b, h, qb, kb] = true`). -/
structure CertHyps {B H Lq Lk : ℕ}
    (b : Fin B) (h : Fin H)
    (qb : Fin (Spec.Tensor.cdiv Lq 128))
    (kb r : Fin (Spec.Tensor.cdiv Lk 128)) : Prop where
  h_Lk_lt : Lk < 2 ^ 31
  h_guard_active :
    (blockKinds Lq Lk 128 128 (mini_causal (B := B) (H := H))).1[b, h, qb, kb] = true
  h_inv_rank :
    r.val = kindRank (blockKinds Lq Lk 128 128 (mini_causal (B := B) (H := H))).1 b h qb kb

/-! ## 3. Milestone Equivalences (`kl → normK → normS → rawS`) & Tail Preservation -/

section CertProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {B H Lq Lk : ℕ}
  {b : Fin B} {h : Fin H}
  {qb : Fin (Spec.Tensor.cdiv Lq 128)}
  {kb r : Fin (Spec.Tensor.cdiv Lk 128)}
  (state : BlockSparsityKernel_State B H (Spec.Tensor.cdiv Lq 128) (Spec.Tensor.cdiv Lk 128))
  (input : BlockSparsityKernel_In)
  (hC : CertHyps b h qb kb r)
include hC

/-- Milestone: rolled PTX signed-32-bit store value (`%r159 = iter`) equals exact integer `kb`. -/
theorem milestone_kl_eq_normK :
    toSigned .w32 ((kb.val : ℤ) % (4294967296 : ℤ)) = (kb.val : ℤ) := by
  have hkb_lt : kb.val < 2 ^ 24 := by
    have h1 := kb.isLt; have h2 := hC.h_Lk_lt; unfold Spec.Tensor.cdiv at h1; omega
  rw [Int.emod_eq_of_lt (by omega) (by omega : (kb.val : ℤ) < 4294967296)]
  unfold toSigned; simp only [Width.bits]; split_ifs <;> omega

/-- Milestone: normalized kernel value `kb` equals `kindAt blocks.1 b h qb r`. -/
theorem milestone_normK_eq_normS :
    (kb.val : ℤ) =
      kindAt (blockKinds Lq Lk 128 128 (mini_causal (B := B) (H := H))).1 b h qb r.val := by
  rw [hC.h_inv_rank, kindAt_kindRank_eq _ b h qb kb hC.h_guard_active]

/-- Milestone: normalized spec `kindAt` equals `BlockSparsityKernel_spec.f_machine.mask_block_idx[b, h, qb, r]`. -/
theorem milestone_normS_eq_rawS :
    kindAt (blockKinds Lq Lk 128 128 (mini_causal (B := B) (H := H))).1 b h qb r.val =
      ((BlockSparsityKernel_spec B H Lq Lk 128 128 (mini_causal (B := B) (H := H))).f_machine state input).mask_block_idx[b, h, qb, r] := by
  have hr_lt : r.val < kindCount (blockKinds Lq Lk 128 128 (mini_causal (B := B) (H := H))).1 b h qb := by
    rw [hC.h_inv_rank]
    exact kindRank_lt_kindCount _ b h qb kb hC.h_guard_active
  dsimp only [BlockSparsityKernel_spec]
  simp [hr_lt]

/-- End-to-end pure-math equivalence from PTX stored 32-bit word (`%r159`) to `BlockSparsityKernel_spec.f_machine`. -/
theorem milestone_kl_eq_rawS :
    toSigned .w32 ((kb.val : ℤ) % (4294967296 : ℤ)) =
      ((BlockSparsityKernel_spec B H Lq Lk 128 128 (mini_causal (B := B) (H := H))).f_machine state input).mask_block_idx[b, h, qb, r] :=
  (milestone_kl_eq_normK hC).trans ((milestone_normK_eq_normS hC).trans (milestone_normS_eq_rawS state input hC))

end CertProof

/-- Unwritten tail preservation: for any entry `r ≥ kindCount blocks.1 b h qb`,
`f_machine.mask_block_idx[b, h, qb, r]` equals `state.mask_block_idx[b, h, qb, r]`,
and no active guarded write (`CertHyps`) targets `r`. -/
theorem unwritten_tail_preserves_old {B H Lq Lk : ℕ}
    (state : BlockSparsityKernel_State B H (Spec.Tensor.cdiv Lq 128) (Spec.Tensor.cdiv Lk 128))
    (input : BlockSparsityKernel_In)
    (b : Fin B) (h : Fin H)
    (qb : Fin (Spec.Tensor.cdiv Lq 128))
    (r : Fin (Spec.Tensor.cdiv Lk 128))
    (htail : kindCount (blockKinds Lq Lk 128 128 (mini_causal (B := B) (H := H))).1 b h qb ≤ r.val) :
    ((BlockSparsityKernel_spec B H Lq Lk 128 128 (mini_causal (B := B) (H := H))).f_machine state input).mask_block_idx[b, h, qb, r] =
      state.mask_block_idx[b, h, qb, r] ∧
    (∀ kb : Fin (Spec.Tensor.cdiv Lk 128), ¬ CertHyps b h qb kb r) := by
  refine ⟨?_, ?_⟩
  · dsimp only [BlockSparsityKernel_spec]
    have hnot : ¬ r.val < kindCount (blockKinds Lq Lk 128 128 (mini_causal (B := B) (H := H))).1 b h qb :=
      Nat.not_lt.mpr htail
    simp [hnot]
  · intro kb hC
    have hlt := kindRank_lt_kindCount _ b h qb kb hC.h_guard_active
    rw [← hC.h_inv_rank] at hlt
    omega

/-- Exact race-free specialization on `SafeFromIssue3195` (`1 ≤ Lk ≤ 128`, single iteration `kb = 0`):
- when `2 ≤ Lk ≤ 128`, block 0 is a mask block and site 1337 stores `0 = f_machine.mask_block_idx[b, h, qb, 0]`;
- when `Lk = 1`, `kindCount = 0`, site 1337 does not fire, and `f_machine.mask_block_idx[b, h, qb, 0] = old[b, h, qb, 0]`. -/
theorem race_free_mini_causal_exact {B H Lq Lk : ℕ}
    (hLk_ge : 1 ≤ Lk) (hLk_le : Lk ≤ 128)
    (state : BlockSparsityKernel_State B H (Spec.Tensor.cdiv Lq 128) (Spec.Tensor.cdiv Lk 128))
    (input : BlockSparsityKernel_In)
    (b : Fin B) (h : Fin H)
    (qb : Fin (Spec.Tensor.cdiv Lq 128))
    (r0 : Fin (Spec.Tensor.cdiv Lk 128)) :
    (2 ≤ Lk →
      toSigned .w32 ((0 : ℤ) % (4294967296 : ℤ)) =
        ((BlockSparsityKernel_spec B H Lq Lk 128 128 (mini_causal (B := B) (H := H))).f_machine state input).mask_block_idx[b, h, qb, r0]) ∧
    (Lk = 1 →
      ((BlockSparsityKernel_spec B H Lq Lk 128 128 (mini_causal (B := B) (H := H))).f_machine state input).mask_block_idx[b, h, qb, r0] =
        state.mask_block_idx[b, h, qb, r0]) := by
  have hcdiv1 : Spec.Tensor.cdiv Lk 128 = 1 := by unfold Spec.Tensor.cdiv; omega
  have hr0_val : r0.val = 0 := by have := r0.isLt; omega
  have hqb_mul : 128 * qb.val < Lq := by have := qb.isLt; unfold Spec.Tensor.cdiv at this; omega
  constructor
  · intro hLk2
    have hact : (blockKinds Lq Lk 128 128 (mini_causal (B := B) (H := H))).1[b, h, qb, r0] = true := by
      dsimp only [blockKinds]
      rw [decide_eq_true_eq]
      refine ⟨⟨⟨128 * qb.val, hqb_mul⟩, ⟨0, by omega⟩, by dsimp; omega, by dsimp; omega, by simp [mini_causal]⟩,
              ⟨⟨128 * qb.val, hqb_mul⟩, ⟨1, by omega⟩, by dsimp; omega, by dsimp; omega, by simp [mini_causal]⟩⟩
    have hrank0 : kindRank (blockKinds Lq Lk 128 128 (mini_causal (B := B) (H := H))).1 b h qb r0 = 0 := by
      unfold kindRank
      apply Finset.sum_eq_zero
      intro kb' _
      have : ¬ (kb' : ℕ) < r0.val := by omega
      simp [this]
    have hC : CertHyps b h qb r0 r0 := ⟨by omega, hact, by omega⟩
    have hm := milestone_kl_eq_rawS state input hC
    simpa [hr0_val] using hm
  · intro hLk1
    have hcnt0 : kindCount (blockKinds Lq Lk 128 128 (mini_causal (B := B) (H := H))).1 b h qb = 0 := by
      unfold kindCount
      apply Finset.sum_eq_zero
      intro kb' _
      have hfalse : (blockKinds Lq Lk 128 128 (mini_causal (B := B) (H := H))).1[b, h, qb, kb'] = false := by
        dsimp only [blockKinds]
        rw [decide_eq_false_iff_not]
        rintro ⟨_, ⟨i, j, _, _, hmc⟩⟩
        have hj0 : j.val = 0 := by have := j.isLt; omega
        simp [mini_causal, hj0] at hmc
      simp [hfalse]
    exact (unwritten_tail_preserves_old state input b h qb r0 (by omega)).1

/-! ## 4. Certified `SymTerm` DAG Definitions & `SymTerm.denote` Join -/

def termNormKernel : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 0)
def termNormSpec : SymTerm := SymTerm.var (PtxSem.Symbolic.Var.iter 0)

/-- Exact structural identity on `SymTerm.denote` between normalized kernel and spec. -/
theorem denote_normKernel_eq_normSpec (I : SymInterp) :
    termNormKernel.denote I [] = termNormSpec.denote I [] := rfl

end FA_4.kernel_cutlass_kernel_flash_attncutecompute_bloc.sm100_7d3c6e5946.Functional.Write1_Site1337
