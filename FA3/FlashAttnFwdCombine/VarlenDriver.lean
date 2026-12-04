import FA3.FlashAttnFwdCombine.VarlenSlse

/-! Parameterized `ProofCore`-only replay driver and memoized short-circuiting DAG evaluator
for all 27 `Varlen=1` `FA-3/FlashAttnFwdCombine` instances (`kBlockM ∈ {16, 8}`, `logS ∈ {4..8}`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace FA_3.FlashAttnFwdCombine.VarlenDriver

open Lean Meta Elab Tactic
open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay
open PtxSem.Symbolic.Reconstruct.StructuralTactic
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)
open FA_3.FlashAttnFwdCombine.Common
open FA_3.FlashAttnFwdCombine.NonVarlen
open FA_3.FlashAttnFwdCombine.NonVarlenDriver
open FA_3.FlashAttnFwdCombine.VarlenBase
open FA_3.FlashAttnFwdCombine.Varlen
open FA_3.FlashAttnFwdCombine.VarlenSlse

section Primitives

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem evalIntRV_symTerm_eq {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {v : ℤ} (hab : a = b) (hb : evalIntRV rv env M b = some v) :
    evalIntRV rv env M a = some v :=
  hab ▸ hb

theorem hasMod64RV_symTerm_eq {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {u : ℤ} (hab : a = b) (hb : HasMod64RV rv env M b u) :
    HasMod64RV rv env M a u :=
  hab ▸ hb

theorem evalIntRV_pbin_or_left1 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} (ha : evalIntRV rv env M a = some 1) :
    evalIntRV rv env M (.app2 (.pbin .or) a b) = some 1 :=
  evalIntRV_pbin_or_left ha

theorem evalIntRV_setp_s64_eq_zero_true {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} {x : ℤ}
    (ha : evalIntRV rv env M a = some x) (hx : x = 0) :
    evalIntRV rv env M (.app2 (.setp .eq ⟨.s, .w64⟩) a (.const 0)) = some 1 := by
  subst hx
  simpa [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval] using
    evalIntRV_setp_s64 (c := .eq) ha (evalIntRV_const rv env M 0)

theorem evalIntRV_setp_s64_eq_zero_false {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} {x : ℤ}
    (ha : evalIntRV rv env M a = some x) (hx0 : 0 ≤ x) (hx64 : x < 2 ^ 64) (hne : x ≠ 0) :
    evalIntRV rv env M (.app2 (.setp .eq ⟨.s, .w64⟩) a (.const 0)) = some 0 := by
  have hneq : toSigned .w64 x ≠ 0 := by
    unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]
    split_ifs <;> omega
  simpa [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval, hneq] using
    evalIntRV_setp_s64 (c := .eq) ha (evalIntRV_const rv env M 0)

theorem evalIntRV_setp_s32_true {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (h : c.eval (toSigned .w32 x) (toSigned .w32 y) = true) :
    evalIntRV rv env M (.app2 (.setp c ⟨.s, .w32⟩) a b) = some 1 := by
  simpa [h] using evalIntRV_setp_s32 (c := c) ha hb

theorem evalIntRV_setp_s32_false {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (h : c.eval (toSigned .w32 x) (toSigned .w32 y) = false) :
    evalIntRV rv env M (.app2 (.setp c ⟨.s, .w32⟩) a b) = some 0 := by
  simpa [h] using evalIntRV_setp_s32 (c := c) ha hb

theorem evalIntRV_setp_u32_true {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (h : c.eval x y = true) :
    evalIntRV rv env M (.app2 (.setp c ⟨.u, .w32⟩) a b) = some 1 := by
  simpa [h] using evalIntRV_setp_u32 (c := c) ha hb

theorem evalIntRV_setp_u32_false {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (h : c.eval x y = false) :
    evalIntRV rv env M (.app2 (.setp c ⟨.u, .w32⟩) a b) = some 0 := by
  simpa [h] using evalIntRV_setp_u32 (c := c) ha hb

theorem evalIntRV_setp_s64_true {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (h : c.eval (toSigned .w64 x) (toSigned .w64 y) = true) :
    evalIntRV rv env M (.app2 (.setp c ⟨.s, .w64⟩) a b) = some 1 := by
  simpa [h] using evalIntRV_setp_s64 (c := c) ha hb

theorem evalIntRV_setp_s64_false {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (h : c.eval (toSigned .w64 x) (toSigned .w64 y) = false) :
    evalIntRV rv env M (.app2 (.setp c ⟨.s, .w64⟩) a b) = some 0 := by
  simpa [h] using evalIntRV_setp_s64 (c := c) ha hb

theorem evalIntRV_setp_u64_true {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (h : c.eval x y = true) :
    evalIntRV rv env M (.app2 (.setp c ⟨.u, .w64⟩) a b) = some 1 := by
  simpa [h] using evalIntRV_setp_u64 (c := c) ha hb

theorem evalIntRV_setp_u64_false {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (h : c.eval x y = false) :
    evalIntRV rv env M (.app2 (.setp c ⟨.u, .w64⟩) a b) = some 0 := by
  simpa [h] using evalIntRV_setp_u64 (c := c) ha hb

theorem evalIntRV_zcmp_true {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (h : c.eval x y = true) :
    evalIntRV rv env M (.app2 (.zcmp c) a b) = some 1 := by
  simpa [h] using evalIntRV_zcmp (c := c) ha hb

theorem evalIntRV_zcmp_false {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (h : c.eval x y = false) :
    evalIntRV rv env M (.app2 (.zcmp c) a b) = some 0 := by
  simpa [h] using evalIntRV_zcmp (c := c) ha hb

theorem hasMod64RV_of_signed {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} {x : ℤ} (ha : evalIntRV rv env M a = some x) :
    HasMod64RV rv env M a (signedBits .w64 x) := by
  refine ⟨x, ha, ?_⟩
  obtain ⟨k, hk⟩ := signedBits_w64_exists x
  change x = signedBits .w64 x + k * 2 ^ 64 at hk
  conv_lhs => rw [hk]
  rw [Int.add_mul_emod_self_right]

theorem evalIntRV_of_hasMod64_exact {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} {u : ℤ} (ha : HasMod64RV rv env M a u)
    (heq : ∀ v, evalIntRV rv env M a = some v → 0 ≤ v ∧ v < 2 ^ 64)
    (h0 : 0 ≤ u) (h64 : u < 2 ^ 64) :
    evalIntRV rv env M a = some u := by
  rcases ha with ⟨v, hv, hm⟩
  have ⟨hv0, hv64⟩ := heq v hv
  rw [Int.emod_eq_of_lt hv0 hv64, Int.emod_eq_of_lt h0 h64] at hm
  rw [hv, hm]

theorem evalIntRV_add64_of_hasMod64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : HasMod64RV rv env M a x) (hb : HasMod64RV rv env M b y) :
    evalIntRV rv env M (.app2 (.ibin .add ⟨bas, .w64⟩) a b) = some ((x + y) % 2 ^ 64) :=
  evalIntRV_add64_finish bas ha hb rfl

theorem evalIntRV_sub64_of_hasMod64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : HasMod64RV rv env M a x) (hb : HasMod64RV rv env M b y) :
    evalIntRV rv env M (.app2 (.ibin .sub ⟨bas, .w64⟩) a b) = some ((x - y) % 2 ^ 64) := by
  rcases ha with ⟨va, hva, hma⟩; rcases hb with ⟨vb, hvb, hmb⟩
  rw [evalIntRV_sub64 (bas := bas) hva hvb, Option.some.injEq, Int.sub_emod, hma, hmb, ← Int.sub_emod]

theorem evalIntRV_mulLo64_of_hasMod64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : HasMod64RV rv env M a x) (hb : HasMod64RV rv env M b y) :
    evalIntRV rv env M (.app2 (.ibin .mulLo ⟨bas, .w64⟩) a b) = some ((x * y) % 2 ^ 64) := by
  rcases ha with ⟨va, hva, hma⟩; rcases hb with ⟨vb, hvb, hmb⟩
  rw [evalIntRV_mulLo64 (bas := bas) hva hvb, Option.some.injEq, Int.mul_emod, hma, hmb, ← Int.mul_emod]

theorem evalIntRV_shl64_of_hasMod64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x : ℤ} {k : ℕ}
    (ha : HasMod64RV rv env M a x) (hb : evalIntRV rv env M b = some (k : ℤ)) (hk : k ≤ 64) :
    evalIntRV rv env M (.app2 (.shl ⟨bas, .w64⟩) a b) = some ((x * 2 ^ k) % 2 ^ 64) := by
  rcases ha with ⟨va, hva, hma⟩
  rw [evalIntRV_shl64 (bas := bas) hva hb hk, Option.some.injEq, Int.mul_emod, hma, ← Int.mul_emod]

theorem evalIntRV_from_mod64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} {x : ℤ} (ha : evalIntRV rv env M a = some (x % 2 ^ 64))
    (h0 : 0 ≤ x) (h64 : x < 2 ^ 64) :
    evalIntRV rv env M a = some x := by
  rw [Int.emod_eq_of_lt h0 h64] at ha; exact ha

theorem evalIntRV_mod64_congr {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} {x y : ℤ} (ha : evalIntRV rv env M a = some (x % 2 ^ 64)) (heq : x = y) :
    evalIntRV rv env M a = some (y % 2 ^ 64) := by
  rw [heq] at ha; exact ha

theorem evalIntRV_shl64_exact {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x : ℤ} {k : ℕ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some (k : ℤ))
    (hk : k < 64) (h0 : 0 ≤ x * 2 ^ k) (h64 : x * 2 ^ k < 2 ^ 64) :
    evalIntRV rv env M (.app2 (.shl ⟨bas, .w64⟩) a b) = some (x * 2 ^ k) := by
  rw [evalIntRV_shl64 (bas := bas) ha hb (Nat.le_of_lt hk), Int.emod_eq_of_lt h0 h64]

theorem nat_and_mask_hi {n k : ℕ} (hn : n < 2 ^ 32) (hk : k ≤ 32) :
    n &&& (2 ^ 32 - 2 ^ k) = (n / 2 ^ k) * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have h1 : (2 ^ 32 - 2 ^ k) = (2 ^ (32 - k) - 1) * 2 ^ k := by
    rw [Nat.sub_mul, one_mul, ← Nat.pow_add, Nat.sub_add_cancel hk]
  rw [h1, Nat.mul_comm _ (2 ^ k), Nat.testBit_two_pow_mul,
      Nat.mul_comm (n / 2 ^ k) (2 ^ k), Nat.testBit_two_pow_mul]
  by_cases hi : k ≤ i
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
    by_cases h32 : i < 32
    · have hsub : i - k < 32 - k := by omega
      simp only [hsub, decide_true, Bool.and_true]
      rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hi]
    · have hlt : n.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      have hdiv : (n / 2 ^ k).testBit (i - k) = false := by
        rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hi]; exact hlt
      simp [hlt, hdiv]
  · simp [hi]

theorem nat_testBit_add_mul_two_pow {a b k i : ℕ} (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hi)]
    have heven : 2 ∣ 2 ^ (k - i) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k - i by omega)
      rw [hm, Nat.pow_add, Nat.pow_one]; exact ⟨2 ^ m, rfl⟩
    obtain ⟨m, hm⟩ := heven
    rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), hm]
    simp [Nat.and_one_is_mod, Nat.add_mod, Nat.mul_mod]
  · simp only [hi, ↓reduceIte]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hki : k ≤ i := Nat.le_of_not_lt hi
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hki]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt ha, Nat.zero_add]

theorem nat_xor_add_pow2 {x k : ℕ} (hx : x < 2 ^ k) :
    (x + 2 ^ k) ^^^ 2 ^ k = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  have h1 : x + 2 ^ k = x + 1 * 2 ^ k := by simp
  rw [h1, nat_testBit_add_mul_two_pow hx]
  by_cases hi : i < k
  · have hne : k ≠ i := by omega
    simp [hi, hne]
  · by_cases heq : k = i
    · subst heq
      simp [Nat.testBit_lt_two_pow hx]
    · have hgt : 0 < i - k := by omega
      have h1_tb : (1 : ℕ).testBit (i - k) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hgt))
      have hx_tb : x.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi, heq, h1_tb, hx_tb]

theorem nat_or_disjoint_eq_add {a b k : ℕ} (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, nat_testBit_add_mul_two_pow ha, Nat.mul_comm b (2 ^ k), Nat.testBit_two_pow_mul]
  by_cases hi : i < k
  · simp [hi, show ¬(k ≤ i) by omega]
  · have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, ha0, show k ≤ i by omega]

theorem nat_xor_disjoint_eq_add {a b k : ℕ} (ha : a < 2 ^ k) :
    a ^^^ (b * 2 ^ k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, ← nat_or_disjoint_eq_add ha, Nat.testBit_or]
  by_cases hi : i < k
  · have hb : (b * 2 ^ k).testBit i = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show ¬(k ≤ i) by omega]
    simp [hb]
  · have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [ha0]

theorem evalIntRV_and32_mask_lo {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x : ℤ} {k : ℕ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some (2 ^ k - 1 : ℤ))
    (hk : k ≤ 32) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 32) :
    evalIntRV rv env M (.app2 (.ibin .and ⟨bas, .w32⟩) a b) = some (x % 2 ^ k) := by
  have h1k : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
  have h2k : (2 : ℤ) ^ k ≤ 2 ^ 32 := pow_le_pow_right₀ (by norm_num) hk
  have h1 := evalIntRV_and32 (bas := bas) ha hb hx0 hxl (by omega) (by omega)
  rw [h1, Option.some.injEq]
  have hcast : ((2 : ℤ) ^ k - 1) = (((2 ^ k - 1 : ℕ) : ℤ)) := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; norm_cast
  rw [hcast, Int.toNat_natCast, Nat.and_two_pow_sub_one_eq_mod]
  have hx_eq : x = (x.toNat : ℤ) := by omega
  conv_rhs => rw [hx_eq]
  norm_cast

theorem evalIntRV_and32_mask_hi {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x : ℤ} {k : ℕ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some (2 ^ 32 - 2 ^ k : ℤ))
    (hk : k ≤ 32) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 32) :
    evalIntRV rv env M (.app2 (.ibin .and ⟨bas, .w32⟩) a b) = some ((x / 2 ^ k) * 2 ^ k) := by
  have hk2 : (2 : ℤ) ^ k ≤ 2 ^ 32 := pow_le_pow_right₀ (by norm_num) hk
  have hk1 : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
  have h1 := evalIntRV_and32 (bas := bas) ha hb hx0 hxl (by omega) (by omega)
  rw [h1, Option.some.injEq]
  have hcast : ((2 : ℤ) ^ 32 - 2 ^ k) = (((2 ^ 32 - 2 ^ k : ℕ) : ℤ)) := by
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide) hk)]; norm_cast
  rw [hcast, Int.toNat_natCast, nat_and_mask_hi (by omega) hk]
  have hdiv : ((x.toNat / 2 ^ k : ℕ) : ℤ) = x / 2 ^ k := by
    have : x = (x.toNat : ℤ) := by omega
    conv_rhs => rw [this]
    norm_cast
  push_cast [hdiv]
  rfl

theorem evalIntRV_and64_mask_lo {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x : ℤ} {k : ℕ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some (2 ^ k - 1 : ℤ))
    (hk : k ≤ 64) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 64) :
    evalIntRV rv env M (.app2 (.ibin .and ⟨bas, .w64⟩) a b) = some (x % 2 ^ k) := by
  have h1k : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
  have h2k : (2 : ℤ) ^ k ≤ 2 ^ 64 := pow_le_pow_right₀ (by norm_num) hk
  have h1 := evalIntRV_and64 (bas := bas) ha hb hx0 hxl (by omega) (by omega)
  rw [h1, Option.some.injEq]
  have hcast : ((2 : ℤ) ^ k - 1) = (((2 ^ k - 1 : ℕ) : ℤ)) := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; norm_cast
  rw [hcast, Int.toNat_natCast, Nat.and_two_pow_sub_one_eq_mod]
  have hx_eq : x = (x.toNat : ℤ) := by omega
  conv_rhs => rw [hx_eq]
  norm_cast

theorem evalIntRV_or64_zero_left {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {y : ℤ}
    (ha : evalIntRV rv env M a = some 0) (hb : evalIntRV rv env M b = some y)
    (hy0 : 0 ≤ y) (hyl : y < 2 ^ 64) :
    evalIntRV rv env M (.app2 (.ibin .or ⟨bas, .w64⟩) a b) = some y := by
  rw [evalIntRV_or64 (bas := bas) ha hb (by omega) (by omega) hy0 hyl]
  simp only [Int.toNat_zero, Nat.zero_or]
  exact congrArg some (by omega)

theorem evalIntRV_or64_zero_right {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some 0)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 64) :
    evalIntRV rv env M (.app2 (.ibin .or ⟨bas, .w64⟩) a b) = some x := by
  rw [evalIntRV_or64 (bas := bas) ha hb hx0 hxl (by omega) (by omega)]
  simp only [Int.toNat_zero, Nat.or_zero]
  exact congrArg some (by omega)

theorem evalIntRV_or64_disjoint {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ} {k : ℕ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (hx0 : 0 ≤ x) (hxk : x < 2 ^ k) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 64) (hdvd : (2 : ℤ) ^ k ∣ y)
    (hsum : x + y < 2 ^ 64) :
    evalIntRV rv env M (.app2 (.ibin .or ⟨bas, .w64⟩) a b) = some (x + y) := by
  rw [evalIntRV_or64 (bas := bas) ha hb hx0 (by omega) hy0 hyl, Option.some.injEq]
  obtain ⟨q, hq⟩ := hdvd
  have h2k_pos : (0 : ℤ) < 2 ^ k := by positivity
  have hq0 : 0 ≤ q := by nlinarith
  have h2k_cast : ((2 : ℤ) ^ k) = ((2 ^ k : ℕ) : ℤ) := by push_cast; rfl
  have hy_nat : y.toNat = q.toNat * 2 ^ k := by
    have : (y.toNat : ℤ) = ((q.toNat * 2 ^ k : ℕ) : ℤ) := by
      push_cast; rw [Int.toNat_of_nonneg hy0, Int.toNat_of_nonneg hq0, hq]; ring
    exact_mod_cast this
  have hx_lt : x.toNat < 2 ^ k := by
    have : (x.toNat : ℤ) < ((2 ^ k : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hx0, ← h2k_cast]; exact hxk
    exact_mod_cast this
  rw [hy_nat, nat_or_disjoint_eq_add hx_lt]
  push_cast; rw [Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hq0, hq]; ring

theorem evalIntRV_xor32_add_pow2 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x : ℤ} {k : ℕ}
    (ha : evalIntRV rv env M a = some (x + 2 ^ k)) (hb : evalIntRV rv env M b = some (2 ^ k))
    (hk : k < 31) (hx0 : 0 ≤ x) (hxk : x < 2 ^ k) :
    evalIntRV rv env M (.app2 (.ibin .xor ⟨bas, .w32⟩) a b) = some x := by
  have hk_nn : (0 : ℤ) ≤ 2 ^ k := pow_nonneg (by norm_num) k
  have hk2 : (2 : ℤ) ^ k < 2 ^ 31 := pow_lt_pow_right₀ (by norm_num) hk
  have h2k_cast : ((2 : ℤ) ^ k) = ((2 ^ k : ℕ) : ℤ) := by push_cast; rfl
  rw [evalIntRV_xor32 (bas := bas) ha hb (by omega) (by omega) hk_nn (by omega), Option.some.injEq]
  have hx_lt : x.toNat < 2 ^ k := by
    have : (x.toNat : ℤ) < ((2 ^ k : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hx0, ← h2k_cast]; exact hxk
    exact_mod_cast this
  have ha_nat : (x + 2 ^ k).toNat = x.toNat + 2 ^ k := by
    have : ((x + 2 ^ k).toNat : ℤ) = ((x.toNat + 2 ^ k : ℕ) : ℤ) := by
      push_cast; rw [Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg (by omega)]
    exact_mod_cast this
  have hb_nat : ((2 : ℤ) ^ k).toNat = 2 ^ k := by rw [h2k_cast, Int.toNat_natCast]
  rw [ha_nat, hb_nat, nat_xor_add_pow2 hx_lt]
  exact Int.toNat_of_nonneg hx0

theorem evalIntRV_xor32_disjoint {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ} {k : ℕ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (hx0 : 0 ≤ x) (hxk : x < 2 ^ k) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 32) (hdvd : (2 : ℤ) ^ k ∣ y)
    (hsum : x + y < 2 ^ 32) :
    evalIntRV rv env M (.app2 (.ibin .xor ⟨bas, .w32⟩) a b) = some (x + y) := by
  rw [evalIntRV_xor32 (bas := bas) ha hb hx0 (by omega) hy0 hyl, Option.some.injEq]
  obtain ⟨q, hq⟩ := hdvd
  have h2k_pos : (0 : ℤ) < 2 ^ k := by positivity
  have hq0 : 0 ≤ q := by nlinarith
  have h2k_cast : ((2 : ℤ) ^ k) = ((2 ^ k : ℕ) : ℤ) := by push_cast; rfl
  have hy_nat : y.toNat = q.toNat * 2 ^ k := by
    have : (y.toNat : ℤ) = ((q.toNat * 2 ^ k : ℕ) : ℤ) := by
      push_cast; rw [Int.toNat_of_nonneg hy0, Int.toNat_of_nonneg hq0, hq]; ring
    exact_mod_cast this
  have hx_lt : x.toNat < 2 ^ k := by
    have : (x.toNat : ℤ) < ((2 ^ k : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hx0, ← h2k_cast]; exact hxk
    exact_mod_cast this
  rw [hy_nat, nat_xor_disjoint_eq_add hx_lt]
  push_cast; rw [Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hq0, hq]; ring

theorem evalIntRV_vl_specElem_seqlen_q {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {tRest : SymTerm}
    (F : PreFactsVL BM BK maxS L M B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (halgo : paramInt L 288 .w32 = 0)
    (b : Fin B) (hcz : (cid.z : ℤ) = (b : ℤ))
    (hspec : rv.spec "sz.seqlen_q" [(b : ℤ)] = some (.int (seqlen_q b))) :
    let t25 := SymTerm.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 0)
    let tZ := SymTerm.app3 .selp t25 (.var (.sreg .ctaidZ)) tRest
    evalIntRV rv env M
      (.app1 (.specElem "sz.seqlen_q" .nat) (.app2 .idxCons (signed32Term tZ) (.const 0))) =
      some (seqlen_q b : ℤ) := by
  apply evalIntRV_specElem_1 (i := (b : ℤ)) _ hspec
  have hp288 : withRunVal rv env (.param 288 .w32) = some (.int 0) := by
    simp only [withRunVal, he.hparam 288 .w32, F.hload_288, halgo]
  have hcz_v : withRunVal rv env (.sreg .ctaidZ) = some (.int (b : ℤ)) := by
    simp only [withRunVal, he.hcz, hcz]
  have hB := F.hB_lt
  have hlt : ¬ ((2147483648 : ℤ) ≤ (b : ℤ)) := by omega
  simp [signed32Term, SymTerm.eval, Option.bind_eq_bind, hp288, hcz_v,
    Fn2.eval, ITy.read, toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31),
    Cmp.eval, hlt]

theorem evalIntRV_cover_2 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {sites : List Nat} {a b : SymTerm} {va vb res : ℤ}
    (ha : evalIntRV rv env M a = some va) (hb : evalIntRV rv env M b = some vb)
    (hcov : rv.cover sites [va, vb] = some res) :
    evalIntRV rv env M (.app1 (.cover sites) (.app2 .idxCons a (.app2 .idxCons b (.const 0)))) =
      some res := by
  apply evalIntRV_cover (is := [va, vb]) _ hcov
  simp [evalIndexIntsRV, evalRunVal_of_evalIntRV ha, evalRunVal_of_evalIntRV hb]

theorem evalRunVal_of_eval {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (hcell : ∀ a w z, env (.initCell a w) = some (.int z) → 0 ≤ a ∧ M₀.load a.toNat w = some (.int z)) :
    ∀ (x : SymTerm) {z : ℤ},
      x.eval (fun v => match withRunVal rv env v with | some (.int z) => some z | _ => none) = some z →
      evalRunVal rv env M₀ x = some (.int z) := by
  intro x
  induction x with
  | const c => intro z h; simp only [SymTerm.eval, Option.some.injEq] at h; simp [evalRunVal, h]
  | var v =>
    intro z h
    simp only [SymTerm.eval] at h
    cases hv : withRunVal rv env v with
    | none => simp [hv] at h
    | some val =>
      cases val with
      | int k => simp [hv] at h; subst h; simp [evalRunVal, hv]
      | num _ _ | pair _ _ => simp [hv] at h
  | unknown => intro z h; simp [SymTerm.eval] at h
  | app1 f a ih =>
    intro z h
    simp only [SymTerm.eval, Option.bind_eq_bind] at h
    obtain ⟨za, ha, hf⟩ := Option.bind_eq_some_iff.1 h
    have iha := ih ha
    cases f with
    | specElem _ _ | initShared _ | cover _ => simp [Fn1.evalIn, Fn1.eval] at hf
    | initCell w =>
      simp only [Fn1.evalIn] at hf
      have hev : env (.initCell za w) = some (.int z) := by
        cases h0 : env (.initCell za w) with
        | none => simp [withRunVal, h0] at hf
        | some val =>
          cases val with
          | int k => simp [withRunVal, h0] at hf; subst hf; rfl
          | num _ _ | pair _ _ => simp [withRunVal, h0] at hf
      obtain ⟨h0, hl⟩ := hcell za w z hev
      simp [evalRunVal, iha, Fn1.evalVal, h0, hl]
    | iun _ _ | popc _ | cvt _ _ | lo _ | hi _ | pnot | assumed _ =>
      simp only [evalRunVal, iha, Option.bind_eq_bind, Option.bind_some]
      rw [Fn1.evalIn_of_not_isData _ (by simp [Fn1.isData])] at hf
      rw [Fn1.evalVal_int (by rfl), hf, Option.map_some]
    | cvtData _ _ _ _ _ _ | fun1 _ _ _ | cvtFromF8x2 _ | clcCanceled | clcCtaid _
    | bufferCell _ _ | e2m1Value | real _ | roundInt _ | finalCell _ | decodeFloat _
    | cellUnchanged | byteOwner | byteCoord _ _ | coverIter _ | nestSum _ | nestTile _ _ | swizzle _ _ =>
      simp [Fn1.evalIn, Fn1.eval] at hf
  | app2 f a b iha ihb =>
    intro z h
    simp only [SymTerm.eval, Option.bind_eq_bind] at h
    obtain ⟨za, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨zb, hb, hf⟩ := Option.bind_eq_some_iff.1 h
    have iha' := iha ha
    have ihb' := ihb hb
    cases f with
    | tripsOf _ => simp [Fn2.eval] at hf
    | pbin op =>
      cases op with
      | and =>
        simp only [Fn2.eval, Option.some.injEq] at hf
        subst hf
        by_cases hz : za = 0
        · subst hz; simp [evalRunVal, iha']
        · by_cases h1 : za = 1
          · subst h1; simp [evalRunVal, iha', ihb', Fn2.evalVal, Fn2.isData, Fn2.eval]
          · simp [evalRunVal, iha', ihb', hz, h1, Fn2.evalVal, Fn2.isData, Fn2.eval]
      | or =>
        simp only [Fn2.eval, Option.some.injEq] at hf
        subst hf
        by_cases h1 : za = 1
        · subst h1; simp [evalRunVal, iha']
        · simp [evalRunVal, iha', ihb', h1, Fn2.evalVal, Fn2.isData, Fn2.eval]
      | xor =>
        simp only [Fn2.eval, Option.some.injEq] at hf
        subst hf
        simp [evalRunVal, iha', ihb', Fn2.evalVal, Fn2.isData, Fn2.eval]
    | zbin op t =>
      simp only [Fn2.eval] at hf
      simp [evalRunVal, iha', ihb', Fn2.evalVal, hf]
    | zcmp c =>
      simp only [Fn2.eval, Option.some.injEq] at hf
      subst hf
      simp [evalRunVal, iha', ihb', Fn2.evalVal]
    | ibin _ _ | shl _ | shr _ | mulWide _ | setp _ _ | pack _ | addx2 _ =>
      simp only [evalRunVal, iha', ihb', Option.bind_eq_bind, Option.bind_some]
      rw [Fn2.evalVal_int (by rfl) (by intro _ _ heq; cases heq), hf, Option.map_some]
    | fbin _ _ _ | fsetp _ _ _ _ | cvtPack _ | cvtToF8x2 _ | mmaAcc | mmaSum
    | initElem _ _ | readOf _ _ _ | readIn _ _ | carried _ _ _ | real _ | realCmp _
    | idxCons | cutValue _ _ =>
      simp [Fn2.eval] at hf
  | app3 f a b c iha ihb ihc =>
    intro z h
    cases f with
    | selp =>
      simp only [SymTerm.eval, Option.bind_eq_bind] at h
      obtain ⟨za, ha, hrest⟩ := Option.bind_eq_some_iff.1 h
      have iha' := iha ha
      simp only [evalRunVal, iha', Option.bind_eq_bind, Option.bind_some]
      by_cases h1 : za = 1
      · subst h1; simp only [↓reduceIte] at hrest ⊢; exact ihb hrest
      · simp only [h1, ↓reduceIte, Val.int.injEq] at hrest ⊢; exact ihc hrest
    | bfe _ | madLo _ | madWide _ | prmt =>
      simp only [SymTerm.eval, Option.bind_eq_bind] at h
      obtain ⟨za, ha, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨zb, hb, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨zc, hc, hf⟩ := Option.bind_eq_some_iff.1 h
      simp only [evalRunVal, iha ha, ihb hb, ihc hc, Option.bind_eq_bind, Option.bind_some]
      rw [Fn3.evalVal_int (by rfl), hf, Option.map_some]
    | wgElemOf _ _ _ | familyReadOf _ _ _ | reduce _ _ | ffma _ _ | ffmaMix _ _ _ | substHoles _ _ =>
      simp only [SymTerm.eval, Option.bind_eq_bind] at h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, hf⟩ := Option.bind_eq_some_iff.1 h
      simp [Fn3.eval] at hf

theorem evalIntRV_specElem_1_rv {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {name : String} {ty : SpecElemTy} {a : SymTerm} {i v : ℤ}
    (hcell : ∀ addr w z, env (.initCell addr w) = some (.int z) → 0 ≤ addr ∧ M.load addr.toNat w = some (.int z))
    (ha : evalIntRV rv env M a = some i)
    (hspec : rv.spec name [i] = some (.int v)) :
    evalIntRV rv env M (.app1 (.specElem name ty) (.app2 .idxCons a (.const 0))) = some v := by
  have hi_rv : evalIndexIntsRV rv env M (.app2 .idxCons a (.const 0)) = some [i] := by
    simp [evalIndexIntsRV, evalRunVal_of_evalIntRV ha]
  cases h : SymTerm.indexInts (withRunVal rv env) (.app2 .idxCons a (.const 0)) with
  | none => exact evalIntRV_specElem_rv h hi_rv hspec
  | some is =>
    have his : is = [i] := by
      simp only [SymTerm.indexInts, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨z, hz, hrest⟩ := Option.bind_eq_some_iff.1 h
      simp only [Option.bind_some, Option.some.injEq] at hrest
      have hrv := evalRunVal_of_eval hcell a hz
      have hrv2 := evalRunVal_of_evalIntRV ha
      rw [hrv, Option.some.injEq, Val.int.injEq] at hrv2
      subst hrv2; exact hrest.symm
    subst his
    simp [evalIntRV, evalRunVal, Option.bind_eq_bind, h, hspec]

theorem evalIntRV_specElem_1_threadEnv {rv : RunVal 𝕜} {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {M : Mem 𝕜}
    {name : String} {ty : SpecElemTy} {a : SymTerm} {i v : ℤ}
    (ha : evalIntRV rv (threadEnv L cid t) M a = some i)
    (hspec : rv.spec name [i] = some (.int v)) :
    evalIntRV rv (threadEnv L cid t) M (.app1 (.specElem name ty) (.app2 .idxCons a (.const 0))) = some v :=
  evalIntRV_specElem_1_rv (fun _ _ _ h => by simp [threadEnv] at h) ha hspec

theorem evalIntRV_specElem_1_atIndices {rv : RunVal 𝕜} {L : Launch 𝕜} {idxs : List ℤ} {M : Mem 𝕜}
    {name : String} {ty : SpecElemTy} {a : SymTerm} {i v : ℤ}
    (ha : evalIntRV rv (atIndices (launchEnv L) idxs) M a = some i)
    (hspec : rv.spec name [i] = some (.int v)) :
    evalIntRV rv (atIndices (launchEnv L) idxs) M (.app1 (.specElem name ty) (.app2 .idxCons a (.const 0))) = some v :=
  evalIntRV_specElem_1_rv (fun _ _ _ h => by simp [atIndices, launchEnv, threadEnv] at h) ha hspec

theorem evalIntRV_vl_specElem_seqlen_q_rv {rv : RunVal 𝕜} {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {M : Mem 𝕜}
    {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ} {tZ : SymTerm}
    (F : PreFactsVL BM BK maxS L M B H Dv seqlen_q numSplits)
    (b : Fin B) (htZ : evalIntRV rv (threadEnv L cid t) M tZ = some (b : ℤ))
    (hspec : rv.spec "sz.seqlen_q" [(b : ℤ)] = some (.int (seqlen_q b))) :
    evalIntRV rv (threadEnv L cid t) M
      (.app1 (.specElem "sz.seqlen_q" .nat) (.app2 .idxCons (signed32Term tZ) (.const 0))) =
      some (seqlen_q b : ℤ) := by
  have hs := evalIntRV_signed32_of_lt htZ (Int.natCast_nonneg _) (by have := F.hB_lt; omega)
  exact evalIntRV_specElem_1_threadEnv hs hspec

/-! ### Algo 1 (`LINEARIZE_M_AND_BATCH`) cut line proofs (`CL[0..13]`) -/

theorem vl_cut_vacuous_iter0_std {E : StructuralSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {cl : CutLineSummary} {a b c : SymTerm}
    (hruns : cl.runs = .app2 (.pbin .and)
      (.app2 (.pbin .and) a (.app2 (.pbin .and) (.app2 (.setp .le ⟨.u, .w64⟩) (.const 0) (.var (.iter 0))) b)) c) :
    E.CutLineHoldsAtRV L M₀ rv cl :=
  cutLine_vacuous_of_not_holds fun cid t _ => by
    rw [hruns]
    exact not_holdsInRV_pbin_and_left (not_holdsInRV_pbin_and_right
      (not_holdsInRV_pbin_and_left not_holdsInRV_iter0_le_threadEnv))

theorem vl_cut_vacuous_iter0_94 {E : StructuralSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {cl : CutLineSummary} {a b c d : SymTerm}
    (hruns : cl.runs = .app2 (.pbin .and)
      (.app2 (.pbin .and) a (.app2 (.pbin .and)
        (.app2 (.pbin .and) (.app2 (.setp .le ⟨.u, .w64⟩) (.const 0) (.var (.iter 0))) b) c)) d) :
    E.CutLineHoldsAtRV L M₀ rv cl :=
  cutLine_vacuous_of_not_holds fun cid t _ => by
    rw [hruns]
    exact not_holdsInRV_pbin_and_left (not_holdsInRV_pbin_and_right
      (not_holdsInRV_pbin_and_left (not_holdsInRV_pbin_and_left not_holdsInRV_iter0_le_threadEnv)))

def vl_t42 : SymTerm := .app1 .pnot (.app2 (.setp .gt ⟨.u, .w32⟩) (.var .tid) (.const 31))
def vl_t1273 : SymTerm := .app2 (.pbin .and) vl_t27 vl_t42
def vl_warpBase : SymTerm :=
  .app2 (.shl ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 5)) (.const 5)
def vl_kMinus1 : SymTerm := .app2 (.ibin .sub ⟨.u, .w64⟩) (.var (.ctaTrips 54)) (.const 1)
def vl_off64 : SymTerm := .app2 (.zbin .mul .int) (.const 18446744073709551616) vl_kMinus1
def vl_prevTot : SymTerm := .app2 (.cutValue 54 .w32) vl_ctaKey (.app2 (.zbin .add .int) (.const 0) vl_off64)

def vl_ballotBitVar (i : ℕ) : SymTerm :=
  let tidE := if i = 0 then vl_warpBase else .app2 (.ibin .add ⟨.u, .w32⟩) vl_warpBase (.const i)
  .app3 .selp (.app2 (.setp .le ⟨.s, .w32⟩) (.app2 (.cutValue 130 .w32) vl_ctaKey tidE) (.var (.sreg .ctaidX)))
    (.const ((2 ^ i : ℕ) : ℤ)) (.const 0)

def vl_ballotTermVar : ℕ → SymTerm
  | 0 => vl_ballotBitVar 0
  | n + 1 => .app2 (.ibin .add ⟨.u, .w32⟩) (vl_ballotTermVar n) (vl_ballotBitVar (n + 1))

def vl_ballotBitConst (i : ℕ) : SymTerm :=
  .app3 .selp (.app2 (.setp .le ⟨.s, .w32⟩) (.app2 (.cutValue 130 .w32) vl_ctaKey (.const i)) (.var (.sreg .ctaidX)))
    (.const ((2 ^ i : ℕ) : ℤ)) (.const 0)

def vl_ballotTermConst : ℕ → SymTerm
  | 0 => vl_ballotBitConst 0
  | n + 1 => .app2 (.ibin .add ⟨.u, .w32⟩) (vl_ballotTermConst n) (vl_ballotBitConst (n + 1))

def vl_raw130 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩)
    (.app2 (.cutValue 121 .w32) vl_ctaKey (.app2 (.zbin .add .int) (.var .tid) vl_off64)) vl_prevTot

def vl_raw133 : SymTerm := .app1 (.popc ⟨.b, .w32⟩) (vl_ballotTermVar 31)

def vl_holds133 : SymTerm :=
  .app2 (.pbin .and)
    (.app2 (.zcmp .le) (.const 0) (signed32Term vl_raw133))
    (.app2 (.zcmp .le) (signed32Term vl_raw133) (.const 32))

def vl_runs140 : SymTerm :=
  .app2 (.pbin .and)
    (.app2 (.pbin .and) vl_t27 (.app1 .pnot (.app2 (.setp .eq ⟨.s, .w32⟩) (vl_ballotTermConst 31) (.const 0))))
    vl_t42

def vl_raw140 : SymTerm :=
  let idx := .app2 (.ibin .add ⟨.u, .w32⟩) vl_warpBase
    (.app2 (.ibin .and ⟨.u, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.cutValue 133 .w32) vl_ctaKey vl_warpBase) (.const 4294967295))
      (.const 31))
  .app2 (.cutValue 121 .w32) vl_ctaKey (.app2 (.zbin .add .int) idx vl_off64)

def vl_raw141 : SymTerm :=
  let step := .app2 (.zbin .mul .int) (.const 32)
    (.app2 (.ibin .sub ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) vl_kMinus1 (.const 1)) (.const 1))
  .app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.cutValue 133 .w32) vl_ctaKey vl_warpBase) step

def vl_raw143 : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩)
    (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) vl_prevTot)
    (.app3 .selp (.app2 (.setp .eq ⟨.s, .w32⟩) (vl_ballotTermVar 31) (.const 0))
      (.const 0) (.app2 (.cutValue 140 .w32) vl_ctaKey vl_warpBase))

theorem evalIntRV_vl_warpBase_lt32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} (he : EnvAgrees L cid t env) (ht : t < 32) :
    evalIntRV rv env M₀ vl_warpBase = some 0 := by
  have htid := evalIntRV_env_tid (rv := rv) (M₀ := M₀) he
  have hshr := evalIntRV_shr_u32 (k := 5) htid (evalIntRV_const _ _ _ 5) (by decide) (by omega) (by omega)
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)] at hshr
  have hshl := evalIntRV_shl32_exact (bas := .u) (k := 5) hshr (evalIntRV_const _ _ _ 5) (by decide) (by norm_num) (by norm_num)
  simpa [vl_warpBase] using hshl

theorem evalIntRV_vl_t42_elim {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} (he : EnvAgrees L cid t env) (ht : t < 256)
    (h42 : HoldsInRV rv env M₀ vl_t42) : t < 32 := by
  have htid := evalIntRV_env_tid (rv := rv) (M₀ := M₀) he
  have hgt := evalIntRV_setp_u32 (c := .gt) htid (evalIntRV_const _ _ _ 31)
  have hnot := evalIntRV_pnot hgt
  unfold vl_t42 at h42
  rw [holdsInRV_iff_evalIntRV hnot] at h42
  by_contra hge
  have hgt' : (31 : ℤ) < (t : ℤ) := by omega
  simp [Cmp.eval, hgt'] at h42

theorem evalIntRV_vl_t42_intro {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} (he : EnvAgrees L cid t env) (ht : t < 32) :
    evalIntRV rv env M₀ vl_t42 = some 1 := by
  have htid := evalIntRV_env_tid (rv := rv) (M₀ := M₀) he
  have hgt := evalIntRV_setp_u32 (c := .gt) htid (evalIntRV_const _ _ _ 31)
  have h0 : evalIntRV rv env M₀ (.app2 (.setp .gt ⟨.u, .w32⟩) (.var .tid) (.const 31)) = some 0 := by
    rw [hgt, Option.some.injEq]; simp [Cmp.eval, show ¬((t : ℤ) > 31) by omega]
  exact evalIntRV_pnot_zero h0

theorem evalIntRV_vl_t27_elim {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (h27 : HoldsInRV rv env M₀ vl_t27) :
    paramInt L 288 .w32 = 1 := by
  rcases F.halgo_01 with h0 | h1
  · have ⟨_, _, h27_0, _, _⟩ := evalIntRV_vl_algo0 (rv := rv) F he h0
    unfold vl_t27 vl_t25 vl_t26 at h27
    rw [holdsInRV_iff_evalIntRV h27_0] at h27
    exact absurd h27 (by decide)
  · exact h1

theorem evalIntRV_vl_ballotBitVar {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t i : ℕ} (he : EnvAgrees L cid t env) (ht : t < 32) (hi : i < 32) :
    let P (j : ℕ) : Bool := decide (toSigned .w32 (rv.cuts 130 (vlCtaKey cid) j) ≤ toSigned .w32 (cid.x : ℤ))
    evalIntRV rv env M₀ (vl_ballotBitVar i) = some (if P i then ((2 ^ i : ℕ) : ℤ) else 0) := by
  have hwb := evalIntRV_vl_warpBase_lt32 (rv := rv) (M₀ := M₀) he ht
  have hcta : evalIntRV rv env M₀ vl_ctaKey = some (vlCtaKey cid) := by
    simpa [vl_ctaKey, ctaKeyVal, vlCtaKey] using evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he
  have htidE : evalIntRV rv env M₀ (if i = 0 then vl_warpBase else .app2 (.ibin .add ⟨.u, .w32⟩) vl_warpBase (.const i)) = some (i : ℤ) := by
    split_ifs with h0
    · subst h0; exact hwb
    · have ha := evalIntRV_add32_exact (bas := .u) hwb (evalIntRV_const _ _ _ i) (by omega) (by omega)
      simpa using ha
  have hcut := evalIntRV_cutValue (s := 130) (w := .w32) hcta htidE
  have hcx : evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := evalIntRV_env_ctaidX he
  have hcmp := evalIntRV_setp_s32 (c := .le) hcut hcx
  dsimp only [vl_ballotBitVar, Cmp.eval] at hcmp ⊢
  by_cases hle : toSigned .w32 (rv.cuts 130 (vlCtaKey cid) i) ≤ toSigned .w32 (cid.x : ℤ)
  · simp only [hle, decide_true, ↓reduceIte] at hcmp ⊢
    exact evalIntRV_selp_true_int hcmp (evalIntRV_const _ _ _ _)
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte] at hcmp ⊢
    exact evalIntRV_selp_false_int hcmp (evalIntRV_const _ _ _ 0)

theorem evalIntRV_vl_ballotTermVar {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} (he : EnvAgrees L cid t env) (ht : t < 32) :
    ∀ n < 32,
      let P (j : ℕ) : Bool := decide (toSigned .w32 (rv.cuts 130 (vlCtaKey cid) j) ≤ toSigned .w32 (cid.x : ℤ))
      evalIntRV rv env M₀ (vl_ballotTermVar n) = some (ballotMaskN P (n + 1) : ℤ)
  | 0, _ => by
    have h := evalIntRV_vl_ballotBitVar (rv := rv) (M₀ := M₀) (i := 0) he ht (by decide)
    simpa [vl_ballotTermVar, ballotMaskN] using h
  | n + 1, hn => by
    have ih := evalIntRV_vl_ballotTermVar (rv := rv) (M₀ := M₀) he ht n (by omega)
    have hb := evalIntRV_vl_ballotBitVar (rv := rv) (M₀ := M₀) (i := n + 1) he ht hn
    set P : ℕ → Bool := fun j => decide (toSigned .w32 (rv.cuts 130 (vlCtaKey cid) j) ≤ toSigned .w32 (cid.x : ℤ))
    have hltZ : (ballotMaskN P (n + 1) : ℤ) < ((2 ^ (n + 1) : ℕ) : ℤ) := by exact_mod_cast ballotMaskN_lt P (n + 1)
    have hpow : (2 : ℕ) ^ (n + 1) + 2 ^ (n + 1) ≤ 2 ^ 32 := by
      have : 2 ^ (n + 2) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at this; omega
    have hpowZ : ((2 ^ (n + 1) : ℕ) : ℤ) + ((2 ^ (n + 1) : ℕ) : ℤ) ≤ 2 ^ 32 := by exact_mod_cast hpow
    have h0 : 0 ≤ (ballotMaskN P (n + 1) : ℤ) + (if P (n + 1) then ((2 ^ (n + 1) : ℕ) : ℤ) else 0) := by
      cases P (n + 1) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> positivity
    have hlt : (ballotMaskN P (n + 1) : ℤ) + (if P (n + 1) then ((2 ^ (n + 1) : ℕ) : ℤ) else 0) < 2 ^ 32 := by
      cases P (n + 1) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have hadd := evalIntRV_add32_exact (bas := .u) ih hb h0 hlt
    dsimp only [vl_ballotTermVar]
    rw [hadd, Option.some.injEq]
    conv_rhs => rw [ballotMaskN.eq_2]
    cases P (n + 1) <;> simp

theorem evalIntRV_vl_ballotBitConst {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t i : ℕ} (he : EnvAgrees L cid t env) :
    let P (j : ℕ) : Bool := decide (toSigned .w32 (rv.cuts 130 (vlCtaKey cid) j) ≤ toSigned .w32 (cid.x : ℤ))
    evalIntRV rv env M₀ (vl_ballotBitConst i) = some (if P i then ((2 ^ i : ℕ) : ℤ) else 0) := by
  have hcta : evalIntRV rv env M₀ vl_ctaKey = some (vlCtaKey cid) := by
    simpa [vl_ctaKey, ctaKeyVal, vlCtaKey] using evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he
  have hcut := evalIntRV_cutValue (s := 130) (w := .w32) hcta (evalIntRV_const _ _ _ i)
  have hcx : evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := evalIntRV_env_ctaidX he
  have hcmp := evalIntRV_setp_s32 (c := .le) hcut hcx
  dsimp only [vl_ballotBitConst, Cmp.eval] at hcmp ⊢
  by_cases hle : toSigned .w32 (rv.cuts 130 (vlCtaKey cid) i) ≤ toSigned .w32 (cid.x : ℤ)
  · simp only [hle, decide_true, ↓reduceIte] at hcmp ⊢
    exact evalIntRV_selp_true_int hcmp (evalIntRV_const _ _ _ _)
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte] at hcmp ⊢
    exact evalIntRV_selp_false_int hcmp (evalIntRV_const _ _ _ 0)

theorem evalIntRV_vl_ballotTermConst {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} (he : EnvAgrees L cid t env) :
    ∀ n < 32,
      let P (j : ℕ) : Bool := decide (toSigned .w32 (rv.cuts 130 (vlCtaKey cid) j) ≤ toSigned .w32 (cid.x : ℤ))
      evalIntRV rv env M₀ (vl_ballotTermConst n) = some (ballotMaskN P (n + 1) : ℤ)
  | 0, _ => by
    have h := evalIntRV_vl_ballotBitConst (rv := rv) (M₀ := M₀) (i := 0) he
    simpa [vl_ballotTermConst, ballotMaskN] using h
  | n + 1, hn => by
    have ih := evalIntRV_vl_ballotTermConst (rv := rv) (M₀ := M₀) he n (by omega)
    have hb := evalIntRV_vl_ballotBitConst (rv := rv) (M₀ := M₀) (i := n + 1) he
    set P : ℕ → Bool := fun j => decide (toSigned .w32 (rv.cuts 130 (vlCtaKey cid) j) ≤ toSigned .w32 (cid.x : ℤ))
    have hltZ : (ballotMaskN P (n + 1) : ℤ) < ((2 ^ (n + 1) : ℕ) : ℤ) := by exact_mod_cast ballotMaskN_lt P (n + 1)
    have hpow : (2 : ℕ) ^ (n + 1) + 2 ^ (n + 1) ≤ 2 ^ 32 := by
      have : 2 ^ (n + 2) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at this; omega
    have hpowZ : ((2 ^ (n + 1) : ℕ) : ℤ) + ((2 ^ (n + 1) : ℕ) : ℤ) ≤ 2 ^ 32 := by exact_mod_cast hpow
    have h0 : 0 ≤ (ballotMaskN P (n + 1) : ℤ) + (if P (n + 1) then ((2 ^ (n + 1) : ℕ) : ℤ) else 0) := by
      cases P (n + 1) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> positivity
    have hlt : (ballotMaskN P (n + 1) : ℤ) + (if P (n + 1) then ((2 ^ (n + 1) : ℕ) : ℤ) else 0) < 2 ^ 32 := by
      cases P (n + 1) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have hadd := evalIntRV_add32_exact (bas := .u) ih hb h0 hlt
    dsimp only [vl_ballotTermConst]
    rw [hadd, Option.some.injEq]
    conv_rhs => rw [ballotMaskN.eq_2]
    cases P (n + 1) <;> simp

theorem evalIntRV_vl_algo1_loop54 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (hA1 : SafeVarlenAlgo1 BM L B H seqlen_q rv)
    (he : EnvAgrees L cid t env) (hg : InGrid L 256 cid t) (h1 : paramInt L 288 .w32 = 1) :
    ∃ k : ℕ, rv.ctaTrips 54 cid.x = some (k : ℤ) ∧
      1 ≤ k ∧ 32 * ((k : ℤ) - 1) < (B : ℤ) ∧
      evalIntRV rv env M₀ vl_kMinus1 = some ((k : ℤ) - 1) ∧
      evalIntRV rv env M₀ vl_off64 = some (18446744073709551616 * ((k : ℤ) - 1)) ∧
      let prevTot := rv.cuts 54 (vlCtaKey cid) (0 + 18446744073709551616 * ((k : ℤ) - 1))
      evalIntRV rv env M₀ vl_prevTot = some prevTot ∧
      0 ≤ prevTot ∧ prevTot ≤ (cid.x : ℤ) ∧
      (∀ i : ℕ, i < 32 →
        0 ≤ rv.cuts 121 (vlCtaKey cid) ((i : ℤ) + 18446744073709551616 * ((k : ℤ) - 1)) ∧
        prevTot + rv.cuts 121 (vlCtaKey cid) ((i : ℤ) + 18446744073709551616 * ((k : ℤ) - 1)) < 2 ^ 31) ∧
      (∀ i j : ℕ, i ≤ j → j < 32 →
        rv.cuts 121 (vlCtaKey cid) ((i : ℤ) + 18446744073709551616 * ((k : ℤ) - 1)) ≤
        rv.cuts 121 (vlCtaKey cid) ((j : ℤ) + 18446744073709551616 * ((k : ℤ) - 1))) := by
  obtain ⟨_, _, _, hloop⟩ := hA1 h1
  obtain ⟨k, htrips, hk1, hkB, hp0, hpx, h121_bd, h121_mono⟩ := hloop cid hg.1 hg.2.1 hg.2.2.1
  have hB := F.hB_lt
  have htr := evalIntRV_env_ctaTrips (rv := rv) (M₀ := M₀) he htrips
  have hkm1 : evalIntRV rv env M₀ vl_kMinus1 = some ((k : ℤ) - 1) := by
    unfold vl_kMinus1
    have h := evalIntRV_sub64 (bas := .u) htr (evalIntRV_const _ _ _ 1)
    rw [h, Option.some.injEq, Int.emod_eq_of_lt (by omega) (by omega)]
  have hoff : evalIntRV rv env M₀ vl_off64 = some (18446744073709551616 * ((k : ℤ) - 1)) :=
    evalIntRV_zbin_mul (evalIntRV_const _ _ _ 18446744073709551616) hkm1
  have hcta : evalIntRV rv env M₀ vl_ctaKey = some (vlCtaKey cid) := by
    simpa [vl_ctaKey, ctaKeyVal, vlCtaKey] using evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he
  have hpt : evalIntRV rv env M₀ vl_prevTot =
      some (rv.cuts 54 (vlCtaKey cid) (0 + 18446744073709551616 * ((k : ℤ) - 1))) :=
    evalIntRV_cutValue (s := 54) (w := .w32) hcta (evalIntRV_zbin_add (evalIntRV_const _ _ _ 0) hoff)
  exact ⟨k, htrips, hk1, hkB, hkm1, hoff, hpt, hp0, hpx, h121_bd, h121_mono⟩

theorem evalIntRV_vl_raw130 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (hA1 : SafeVarlenAlgo1 BM L B H seqlen_q rv)
    (he : EnvAgrees L cid t env) (hg : InGrid L 256 cid t) (ht : t < 32) (h1 : paramInt L 288 .w32 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ 32 * ((k : ℤ) - 1) < (B : ℤ) ∧
      let prevTot := rv.cuts 54 (vlCtaKey cid) (0 + 18446744073709551616 * ((k : ℤ) - 1))
      let v := rv.cuts 121 (vlCtaKey cid) ((t : ℤ) + 18446744073709551616 * ((k : ℤ) - 1))
      evalIntRV rv env M₀ vl_raw130 = some (v + prevTot) ∧ 0 ≤ v + prevTot ∧ v + prevTot < 2 ^ 31 := by
  obtain ⟨k, _, hk1, hkB, _, hoff, hpt, hp0, _, h121_bd, _⟩ := evalIntRV_vl_algo1_loop54 F hA1 he hg h1
  have hcta : evalIntRV rv env M₀ vl_ctaKey = some (vlCtaKey cid) := by
    simpa [vl_ctaKey, ctaKeyVal, vlCtaKey] using evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he
  have htid := evalIntRV_env_tid (rv := rv) (M₀ := M₀) he
  have h121 := evalIntRV_cutValue (s := 121) (w := .w32) hcta (evalIntRV_zbin_add htid hoff)
  have ⟨hv0, hv31⟩ := h121_bd t ht
  have hadd := evalIntRV_add32_exact (bas := .s) h121 hpt (by omega) (by omega)
  exact ⟨k, hk1, hkB, hadd, by omega, by omega⟩

theorem evalIntRV_vl_tid_div_mod {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} (he : EnvAgrees L cid t env) (ht : t < 256)
    (lanes logLanes ush : ℕ) (hpow : lanes = 2 ^ logLanes) (hush : ush = 32 - logLanes)
    (hlog : logLanes ≤ 5) :
    let tShift := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid)
      (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var .tid) (.const 31)) (.const ush))
    let tMod := SymTerm.app2 (.ibin .sub ⟨.s, .w32⟩) (.var .tid)
      (.app2 (.ibin .and ⟨.b, .w32⟩) tShift (.const (2 ^ 32 - (lanes : ℤ))))
    let tDiv := SymTerm.app2 (.shr ⟨.s, .w32⟩) tShift (.const logLanes)
    evalIntRV rv env M tShift = some (t : ℤ) ∧
    evalIntRV rv env M tMod = some ((t : ℤ) % lanes) ∧
    evalIntRV rv env M tDiv = some ((t : ℤ) / lanes) := by
  have htid := evalIntRV_env_tid (rv := rv) (M₀ := M) he
  have hs31 := evalIntRV_shr_s32_of_lt (k := 31) htid (evalIntRV_const rv env M 31) (by decide) (by omega) (by omega)
  have hdiv0 : (t : ℤ) / 2 ^ 31 = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [hdiv0] at hs31
  have hu := evalIntRV_shr_u32 (k := ush) hs31 (evalIntRV_const rv env M ush) (by omega) (by omega) (by omega)
  have hu0 : (0 : ℤ) / 2 ^ ush = 0 := Int.zero_ediv _
  rw [hu0] at hu
  have hshift : evalIntRV rv env M (.app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid)
      (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var .tid) (.const 31)) (.const ush))) = some (t : ℤ) := by
    have h := evalIntRV_add32_exact (bas := .s) htid hu (by omega) (by omega)
    simpa using h
  have hmask : (2 : ℤ) ^ 32 - (lanes : ℤ) = 2 ^ 32 - 2 ^ logLanes := by rw [hpow]; norm_cast
  have hand := evalIntRV_and32_mask_hi (bas := .b) (k := logLanes) hshift
    (by rw [← hmask]; exact evalIntRV_const rv env M (2 ^ 32 - (lanes : ℤ))) (by omega) (by omega) (by omega)
  have hsub := evalIntRV_sub32_exact (bas := .s) htid hand
    (by have := Int.ediv_mul_le (t : ℤ) (by positivity : (2 : ℤ) ^ logLanes ≠ 0); omega)
    (by have := Int.ediv_nonneg (by omega : (0 : ℤ) ≤ t) (by positivity : (0 : ℤ) ≤ 2 ^ logLanes); nlinarith)
  have hsub_eq : (t : ℤ) - (t : ℤ) / 2 ^ logLanes * 2 ^ logLanes = (t : ℤ) % lanes := by
    rw [hpow]; push_cast
    have := Int.emod_add_mul_ediv (t : ℤ) (2 ^ logLanes)
    linarith
  rw [hsub_eq] at hsub
  have hdiv := evalIntRV_shr_s32_of_lt (k := logLanes) hshift (evalIntRV_const rv env M logLanes) (by omega) (by omega) (by omega)
  have hdiv_eq : (t : ℤ) / 2 ^ logLanes = (t : ℤ) / lanes := by rw [hpow]; norm_cast
  rw [hdiv_eq] at hdiv
  exact ⟨hshift, hsub, hdiv⟩

theorem evalIntRV_vl_tid_div_mod16 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} (he : EnvAgrees L cid t env) (ht : t < 256) :
    let t32 := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid)
      (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var .tid) (.const 31)) (.const 28))
    let t33 := SymTerm.app2 (.ibin .sub ⟨.s, .w32⟩) (.var .tid)
      (.app2 (.ibin .and ⟨.b, .w32⟩) t32 (.const 4294967280))
    let t36 := SymTerm.app2 (.shr ⟨.s, .w32⟩) t32 (.const 4)
    evalIntRV rv env M t32 = some (t : ℤ) ∧
    evalIntRV rv env M t33 = some ((t : ℤ) % 16) ∧
    evalIntRV rv env M t36 = some ((t : ℤ) / 16) :=
  evalIntRV_vl_tid_div_mod he ht 16 4 28 rfl rfl (by decide)

theorem evalIntRV_vl_tid_div_mod32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} (he : EnvAgrees L cid t env) (ht : t < 256) :
    let t33 := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid)
      (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var .tid) (.const 31)) (.const 27))
    let t34 := SymTerm.app2 (.ibin .sub ⟨.s, .w32⟩) (.var .tid)
      (.app2 (.ibin .and ⟨.b, .w32⟩) t33 (.const 4294967264))
    let t37 := SymTerm.app2 (.shr ⟨.s, .w32⟩) t33 (.const 5)
    evalIntRV rv env M t33 = some (t : ℤ) ∧
    evalIntRV rv env M t34 = some ((t : ℤ) % 32) ∧
    evalIntRV rv env M t37 = some ((t : ℤ) / 32) :=
  evalIntRV_vl_tid_div_mod he ht 32 5 27 rfl rfl (by decide)

theorem evalIntRV_vl_t84 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {tB : SymTerm}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (b : Fin B)
    (htB : evalIntRV rv env M₀ tB = some (b : ℤ)) :
    let t7 := SymTerm.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 200 .w64)) (.const 0)
    let t8 := SymTerm.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0)
    let t9 := SymTerm.app2 (.mulWide ⟨.s, .w32⟩) tB (.const 4)
    let t10 := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 224 .w64)) t9
    let t11 := SymTerm.app2 (.mulWide ⟨.s, .w32⟩) (.app3 .selp t8 tB (.app1 (.initCell .w32) t10)) (.const 4)
    let t12 := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 200 .w64)) t11
    let t14 := SymTerm.app1 (.initCell .w32) t12
    evalIntRV rv env M₀ (.app3 .selp t7 (.const 0) (.app1 (.cvt true .w32 false .w64 .w64) t14)) =
      some (cuStartOf L M₀ b) := by
  have hbm := evalIntRV_vl_bMem_selp F he b htB
  have ⟨h7_0, _⟩ := evalIntRV_vl_seqlen F he b hbm
  have ⟨_, _, hc0, _⟩ := evalIntRV_vl_cuStart_cuEnd F he b hbm
  have hcu := F.hcu_mem b
  exact evalIntRV_selp_false_int h7_0 (evalIntRV_cvt_s32_64 (ds := false) hc0 hcu.2.2.2.2.1 (by omega))

theorem evalIntRV_vl_bcast_src16 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tDiv : SymTerm} {r : ℤ} {sOff : ℤ} {k : ℕ}
    (hdiv : evalIntRV rv env M tDiv = some r)
    (hr0 : 0 ≤ r) (hr16 : r < 16)
    (hoff : sOff = 2 ^ k) (hk : 10 ≤ k) (hk31 : k < 31) :
    let tAddr := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) tDiv (.const 2)) (.const sOff)
    let tXor := SymTerm.app2 (.ibin .xor ⟨.u, .w32⟩) tAddr (.const sOff)
    let b2 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) tXor (.const 2)) (.const 1)) (.const 4)
    let b3 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) tXor (.const 3)) (.const 1)) (.const 5)
    let b4 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) tXor (.const 4)) (.const 1)) (.const 6)
    let b5 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) tXor (.const 5)) (.const 1)) (.const 7)
    evalIntRV rv env M tAddr = some (r * 4 + sOff) ∧
    evalIntRV rv env M (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) b2 b3) b4) b5) =
      some (r * 16) := by
  subst hoff
  have hk_ge : (1024 : ℤ) ≤ 2 ^ k := by
    have : (2 : ℤ) ^ 10 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    norm_num at this; exact this
  have hk_lt : (2 : ℤ) ^ k < 2 ^ 31 := pow_lt_pow_right₀ (by norm_num) hk31
  have hshl := evalIntRV_shl32_exact (bas := .b) (k := 2) hdiv (evalIntRV_const rv env M 2) (by decide) (by omega) (by omega)
  have haddr := evalIntRV_add32_exact (bas := .s) hshl (evalIntRV_const rv env M (2 ^ k)) (by omega) (by omega)
  have hxor := evalIntRV_xor32_add_pow2 (bas := .u) (k := k) haddr
    (evalIntRV_const rv env M (2 ^ k)) hk31 (by omega) (by omega)
  have hs2 := evalIntRV_shr_u32 (k := 2) hxor (evalIntRV_const rv env M 2) (by decide) (by omega) (by omega)
  have hs3 := evalIntRV_shr_u32 (k := 3) hxor (evalIntRV_const rv env M 3) (by decide) (by omega) (by omega)
  have hs4 := evalIntRV_shr_u32 (k := 4) hxor (evalIntRV_const rv env M 4) (by decide) (by omega) (by omega)
  have hs5 := evalIntRV_shr_u32 (k := 5) hxor (evalIntRV_const rv env M 5) (by decide) (by omega) (by omega)
  have ha2 := evalIntRV_and32_mask_lo (bas := .u) (k := 1) hs2 (evalIntRV_const rv env M 1) (by decide) (by omega) (by omega)
  have ha3 := evalIntRV_and32_mask_lo (bas := .u) (k := 1) hs3 (evalIntRV_const rv env M 1) (by decide) (by omega) (by omega)
  have ha4 := evalIntRV_and32_mask_lo (bas := .u) (k := 1) hs4 (evalIntRV_const rv env M 1) (by decide) (by omega) (by omega)
  have ha5 := evalIntRV_and32_mask_lo (bas := .u) (k := 1) hs5 (evalIntRV_const rv env M 1) (by decide) (by omega) (by omega)
  have hb2 := evalIntRV_shl32_exact (bas := .u) (k := 4) ha2 (evalIntRV_const rv env M 4) (by decide) (by omega) (by omega)
  have hb3 := evalIntRV_shl32_exact (bas := .u) (k := 5) ha3 (evalIntRV_const rv env M 5) (by decide) (by omega) (by omega)
  have hb4 := evalIntRV_shl32_exact (bas := .u) (k := 6) ha4 (evalIntRV_const rv env M 6) (by decide) (by omega) (by omega)
  have hb5 := evalIntRV_shl32_exact (bas := .u) (k := 7) ha5 (evalIntRV_const rv env M 7) (by decide) (by omega) (by omega)
  have hx1 := evalIntRV_xor32_disjoint (bas := .u) (k := 5) hb2 hb3 (by omega) (by omega) (by omega) (by omega)
    ⟨_, by ring⟩ (by omega)
  have hx2 := evalIntRV_xor32_disjoint (bas := .u) (k := 6) hx1 hb4 (by omega) (by omega) (by omega) (by omega)
    ⟨_, by ring⟩ (by omega)
  have hx3 := evalIntRV_xor32_disjoint (bas := .u) (k := 7) hx2 hb5 (by omega) (by omega) (by omega) (by omega)
    ⟨_, by ring⟩ (by omega)
  refine ⟨by simpa using haddr, ?_⟩
  rw [hx3, Option.some.injEq]
  omega

theorem evalIntRV_vl_bcast_src8 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tDiv : SymTerm} {r : ℤ} {sOff : ℤ} {k : ℕ}
    (hdiv : evalIntRV rv env M tDiv = some r)
    (hr0 : 0 ≤ r) (hr8 : r < 8)
    (hoff : sOff = 2 ^ k) (hk : 10 ≤ k) (hk31 : k < 31) :
    let tAddr := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) tDiv (.const 2)) (.const sOff)
    let tXor := SymTerm.app2 (.ibin .xor ⟨.u, .w32⟩) tAddr (.const sOff)
    let b2 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) tXor (.const 2)) (.const 1)) (.const 5)
    let b3 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) tXor (.const 3)) (.const 1)) (.const 6)
    let b4 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) tXor (.const 4)) (.const 1)) (.const 7)
    evalIntRV rv env M tAddr = some (r * 4 + sOff) ∧
    evalIntRV rv env M (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) b2 b3) b4) =
      some (r * 32) := by
  subst hoff
  have hk_ge : (1024 : ℤ) ≤ 2 ^ k := by
    have : (2 : ℤ) ^ 10 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    norm_num at this; exact this
  have hk_lt : (2 : ℤ) ^ k < 2 ^ 31 := pow_lt_pow_right₀ (by norm_num) hk31
  have hshl := evalIntRV_shl32_exact (bas := .b) (k := 2) hdiv (evalIntRV_const rv env M 2) (by decide) (by omega) (by omega)
  have haddr := evalIntRV_add32_exact (bas := .s) hshl (evalIntRV_const rv env M (2 ^ k)) (by omega) (by omega)
  have hxor := evalIntRV_xor32_add_pow2 (bas := .u) (k := k) haddr
    (evalIntRV_const rv env M (2 ^ k)) hk31 (by omega) (by omega)
  have hs2 := evalIntRV_shr_u32 (k := 2) hxor (evalIntRV_const rv env M 2) (by decide) (by omega) (by omega)
  have hs3 := evalIntRV_shr_u32 (k := 3) hxor (evalIntRV_const rv env M 3) (by decide) (by omega) (by omega)
  have hs4 := evalIntRV_shr_u32 (k := 4) hxor (evalIntRV_const rv env M 4) (by decide) (by omega) (by omega)
  have ha2 := evalIntRV_and32_mask_lo (bas := .u) (k := 1) hs2 (evalIntRV_const rv env M 1) (by decide) (by omega) (by omega)
  have ha3 := evalIntRV_and32_mask_lo (bas := .u) (k := 1) hs3 (evalIntRV_const rv env M 1) (by decide) (by omega) (by omega)
  have ha4 := evalIntRV_and32_mask_lo (bas := .u) (k := 1) hs4 (evalIntRV_const rv env M 1) (by decide) (by omega) (by omega)
  have hb2 := evalIntRV_shl32_exact (bas := .u) (k := 5) ha2 (evalIntRV_const rv env M 5) (by decide) (by omega) (by omega)
  have hb3 := evalIntRV_shl32_exact (bas := .u) (k := 6) ha3 (evalIntRV_const rv env M 6) (by decide) (by omega) (by omega)
  have hb4 := evalIntRV_shl32_exact (bas := .u) (k := 7) ha4 (evalIntRV_const rv env M 7) (by decide) (by omega) (by omega)
  have hx1 := evalIntRV_xor32_disjoint (bas := .u) (k := 6) hb2 hb3 (by omega) (by omega) (by omega) (by omega)
    ⟨_, by ring⟩ (by omega)
  have hx2 := evalIntRV_xor32_disjoint (bas := .u) (k := 7) hx1 hb4 (by omega) (by omega) (by omega) (by omega)
    ⟨_, by ring⟩ (by omega)
  refine ⟨by simpa using haddr, ?_⟩
  rw [hx2, Option.some.injEq]
  omega

end Primitives

section CutDrivers

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Any cut line with `isValueCutCall cl.call = false` and `cl.rawHolds = []` holds trivially. -/
theorem vl_cut_trivial_no_holds {E : StructuralSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {cl : CutLineSummary} (hcall : isValueCutCall cl.call = false) (hholds : cl.rawHolds = []) :
    E.CutLineHoldsAtRV L M₀ rv cl := by
  intro _ _ _ _ _ _ _
  refine ⟨?_, ?_⟩
  · intro h; rw [hcall] at h; cases h
  · intro h hm; rw [hholds] at hm; cases hm

/-- Any cut line whose `runs` evaluates to `0` at `(cid, t)` (e.g. scheduler loop when `algo = 0`) is vacuous. -/
theorem vl_cut_vacuous_of_runs0 {E : StructuralSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {cl : CutLineSummary}
    (h0 : ∀ cid t, InGrid L E.ntid cid t → evalIntRV rv (threadEnv L cid t) M₀ cl.runs = some 0) :
    E.CutLineHoldsAtRV L M₀ rv cl := by
  intro _ cid t hg hruns
  exact absurd ((holdsInRV_iff_evalIntRV (h0 cid t hg)).mp hruns) (by decide)

/-- Scalar cut-line helper when `E.loopAt cl.site = none`, `cl.rawVals = [v]`, `cl.rawHolds = [h]`. -/
theorem vl_cut_single {E : StructuralSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {cl : CutLineSummary} {v h : SymTerm}
    (hloop : E.loopAt cl.site = none) (hw : cl.width = .w32)
    (hrv : cl.rawVals = [v]) (hrh : cl.rawHolds = [h])
    (hpf : (∀ cl' ∈ E.cutLines, cl'.site < cl.site →
              E.CutLineBodyHoldsRV L M₀ rv cl' ∧ E.CutValMatchesCutRV L M₀ rv cl') →
      ∀ cid t, InGrid L E.ntid cid t → HoldsInRV rv (threadEnv L cid t) M₀ cl.runs →
        (∃ z, evalIntRV rv (threadEnv L cid t) M₀ v = some z ∧ 0 ≤ z ∧ z < 2 ^ 32) ∧
        HoldsInRV rv (threadEnv L cid t) M₀ h) :
    E.CutLineHoldsAtRV L M₀ rv cl := by
  intro hearl cid t hg hruns iter hit
  rw [hloop] at hit
  have hiter0 : iter = 0 := hit
  subst hiter0
  have ⟨hv, hh⟩ := hpf hearl cid t hg hruns
  refine ⟨fun _ raw hr => ?_, fun r hr => ?_⟩
  · rw [hrv] at hr; simp only [List.mem_singleton] at hr; subst hr
    simpa [hloop, LoopSummary.envAt, hw, Width.bits] using hv
  · rw [hrh] at hr; simp only [List.mem_singleton] at hr; subst hr
    simpa [hloop, LoopSummary.envAt] using hh

/-- From an earlier cut-line `cl' ∈ E.cutLines` with `cl'.site < cl.site`, `cl'.call = cutValue s .w32 ctaE tidE`,
and `E.loopAt cl'.site = none`, extract `evalIntRV ... rawVal = some (rv.cuts s cta tid)` and `rawHolds`. -/
theorem vl_earlier_cut_val {E : StructuralSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {cl cl' : CutLineSummary} {s : ℕ} {ctaE tidE raw : SymTerm} {cta tid : ℤ}
    (hearl : ∀ cl'' ∈ E.cutLines, cl''.site < cl.site →
      E.CutLineBodyHoldsRV L M₀ rv cl'' ∧ E.CutValMatchesCutRV L M₀ rv cl'')
    (hmem : cl' ∈ E.cutLines) (hlt : cl'.site < cl.site)
    (hloop : E.loopAt cl'.site = none)
    (hcall : cl'.call = .app2 (.cutValue s .w32) ctaE tidE)
    (hrv : cl'.rawVals = [raw])
    {cid : Dim3} {t : ℕ} (hg : InGrid L E.ntid cid t)
    (hruns : HoldsInRV rv (threadEnv L cid t) M₀ cl'.runs)
    (hcta : evalIntRV rv (threadEnv L cid t) M₀ ctaE = some cta)
    (htid : evalIntRV rv (threadEnv L cid t) M₀ tidE = some tid) :
    evalIntRV rv (threadEnv L cid t) M₀ raw = some (rv.cuts s cta tid) ∧
    (0 ≤ rv.cuts s cta tid ∧ rv.cuts s cta tid < 2 ^ cl'.width.bits) ∧
    (∀ h ∈ cl'.rawHolds, HoldsInRV rv (threadEnv L cid t) M₀ h) := by
  have ⟨hbody, hmatch⟩ := hearl cl' hmem hlt
  have hhit : LoopSummary.InIterationRV rv (E.loopAt cl'.site) (threadEnv L cid t) M₀ 0 := by
    rw [hloop]; rfl
  have ⟨hval_bd, hholds⟩ := hbody cid t hg hruns 0 hhit
  unfold StructuralSummary.CutValMatchesCutRV at hmatch
  rw [hcall] at hmatch
  have ⟨raw', hr', heq⟩ := hmatch cid t hg hruns 0 hhit cta tid
    (by simpa [hloop, LoopSummary.envAt] using hcta)
    (by simpa [hloop, LoopSummary.envAt] using htid)
  rw [hrv] at hr'; simp only [List.mem_singleton] at hr'; rw [hr'] at heq
  have heq' : evalIntRV rv (threadEnv L cid t) M₀ raw = some (rv.cuts s cta tid) := by
    simpa [hloop, LoopSummary.envAt] using heq
  have ⟨z, hz, hz0, hz32⟩ := hval_bd (by rw [hcall]; rfl) raw (by rw [hrv]; simp)
  have hz' : evalIntRV rv (threadEnv L cid t) M₀ raw = some z := by
    simpa [hloop, LoopSummary.envAt] using hz
  rw [heq', Option.some.injEq] at hz'; subst hz'
  exact ⟨heq', ⟨hz0, hz32⟩, fun h hm => by simpa [hloop, LoopSummary.envAt] using hholds h hm⟩

theorem vl_max_s32_preserve {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb maxS ns : ℤ} {P : Prop} (hmaxS : maxS ≤ 2 ^ 31)
    (ha : evalIntRV rv env M₀ a = some va) (hb : evalIntRV rv env M₀ b = some vb)
    (ha_b : -1 ≤ toSigned .w32 va ∧ toSigned .w32 va < maxS ∧ (P → toSigned .w32 va < ns))
    (hb_b : -1 ≤ toSigned .w32 vb ∧ toSigned .w32 vb < maxS ∧ (P → toSigned .w32 vb < ns)) :
    ∃ r, evalIntRV rv env M₀ (.app2 (.ibin .max ⟨.s, .w32⟩) a b) = some r ∧
      0 ≤ r ∧ r < 2 ^ 32 ∧ -1 ≤ toSigned .w32 r ∧ toSigned .w32 r < maxS ∧ (P → toSigned .w32 r < ns) := by
  have hm := evalIntRV_max_s32 ha hb
  set m := max (toSigned .w32 va) (toSigned .w32 vb)
  have hm_lo : -1 ≤ m := le_trans ha_b.1 (le_max_left _ _)
  have hm_hi : m < maxS := max_lt ha_b.2.1 hb_b.2.1
  have hm_ns : P → m < ns := fun hp => max_lt (ha_b.2.2 hp) (hb_b.2.2 hp)
  have hmod : toSigned .w32 (m % 2 ^ 32) = m := by
    by_cases h0 : 0 ≤ m
    · rw [Int.emod_eq_of_lt h0 (by omega)]; exact toSigned_w32_of_lt (by omega)
    · have hm1 : m = -1 := by omega
      rw [hm1]; decide
  exact ⟨m % 2 ^ 32, hm, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num),
    by rw [hmod]; exact hm_lo, by rw [hmod]; exact hm_hi, fun hp => by rw [hmod]; exact hm_ns hp⟩

/-- 16-lane warp-max XOR tree (`masks 8, 4, 2, 1`) on `cutValue sMvi .w32 ctaTerm`. -/
def vl_wmax16Term (sMvi : ℕ) (ctaTerm : SymTerm) : SymTerm :=
  let pair (x : SymTerm) : SymTerm :=
    .app2 (.ibin .max ⟨.s, .w32⟩) (.app2 (.cutValue sMvi .w32) ctaTerm x)
      (.app2 (.cutValue sMvi .w32) ctaTerm (.app2 (.ibin .xor ⟨.b, .w32⟩) x (.const 8)))
  let quad (x : SymTerm) : SymTerm :=
    .app2 (.ibin .max ⟨.s, .w32⟩) (pair x) (pair (.app2 (.ibin .xor ⟨.b, .w32⟩) x (.const 4)))
  let oct (x : SymTerm) : SymTerm :=
    .app2 (.ibin .max ⟨.s, .w32⟩) (quad x) (quad (.app2 (.ibin .xor ⟨.b, .w32⟩) x (.const 2)))
  .app2 (.ibin .max ⟨.s, .w32⟩) (oct (.var .tid)) (oct (.app2 (.ibin .xor ⟨.b, .w32⟩) (.var .tid) (.const 1)))

/-- 32-lane warp-max XOR tree (`masks 16, 8, 4, 2, 1`) on `cutValue sMvi .w32 ctaTerm`. -/
def vl_wmax32Term (sMvi : ℕ) (ctaTerm : SymTerm) : SymTerm :=
  let pair (x : SymTerm) : SymTerm :=
    .app2 (.ibin .max ⟨.s, .w32⟩) (.app2 (.cutValue sMvi .w32) ctaTerm x)
      (.app2 (.cutValue sMvi .w32) ctaTerm (.app2 (.ibin .xor ⟨.b, .w32⟩) x (.const 16)))
  let quad (x : SymTerm) : SymTerm :=
    .app2 (.ibin .max ⟨.s, .w32⟩) (pair x) (pair (.app2 (.ibin .xor ⟨.b, .w32⟩) x (.const 8)))
  let oct (x : SymTerm) : SymTerm :=
    .app2 (.ibin .max ⟨.s, .w32⟩) (quad x) (quad (.app2 (.ibin .xor ⟨.b, .w32⟩) x (.const 4)))
  let hex (x : SymTerm) : SymTerm :=
    .app2 (.ibin .max ⟨.s, .w32⟩) (oct x) (oct (.app2 (.ibin .xor ⟨.b, .w32⟩) x (.const 2)))
  .app2 (.ibin .max ⟨.s, .w32⟩) (hex (.var .tid)) (hex (.app2 (.ibin .xor ⟨.b, .w32⟩) (.var .tid) (.const 1)))

theorem vl_warp_max16_eval {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t sMvi : ℕ} {ctaTerm : SymTerm} {cta maxS ns : ℤ} {P : Prop}
    (hmaxS : maxS ≤ 2 ^ 31) (he : EnvAgrees L cid t env) (ht : t < 256)
    (hcta : evalIntRV rv env M₀ ctaTerm = some cta)
    (hlane : ∀ t' : ℕ, t' < 256 → t' / 16 = t / 16 →
      -1 ≤ toSigned .w32 (rv.cuts sMvi cta t') ∧ toSigned .w32 (rv.cuts sMvi cta t') < maxS ∧
      (P → toSigned .w32 (rv.cuts sMvi cta t') < ns)) :
    ∃ r, evalIntRV rv env M₀ (vl_wmax16Term sMvi ctaTerm) = some r ∧
      0 ≤ r ∧ r < 2 ^ 32 ∧ -1 ≤ toSigned .w32 r ∧ toSigned .w32 r < maxS ∧ (P → toSigned .w32 r < ns) := by
  have hxor_lt : ∀ a m : ℕ, a < 256 → m < 16 → (a ^^^ m) < 256 ∧ (a ^^^ m) / 16 = a / 16 := by
    intro a m ha hm
    have : ∀ x : Fin 256, ∀ y : Fin 16, (x.val ^^^ y.val) < 256 ∧ (x.val ^^^ y.val) / 16 = x.val / 16 := by decide
    exact this ⟨a, ha⟩ ⟨m, hm⟩
  have hcxor : ∀ (a : SymTerm) (v m : ℕ), v < 256 → m < 16 →
      evalIntRV rv env M₀ a = some (v : ℤ) →
      evalIntRV rv env M₀ (.app2 (.ibin .xor ⟨.b, .w32⟩) a (.const m)) = some ((v ^^^ m : ℕ) : ℤ) := fun a v m hv hm ha => by
    simpa [Int.toNat_natCast] using evalIntRV_xor32 (bas := .b) ha (evalIntRV_const _ _ _ m)
      (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by omega)
  have hpair : ∀ (a : SymTerm) (v : ℕ), v < 256 → v / 16 = t / 16 →
      evalIntRV rv env M₀ a = some (v : ℤ) →
      ∃ r, evalIntRV rv env M₀ (.app2 (.ibin .max ⟨.s, .w32⟩) (.app2 (.cutValue sMvi .w32) ctaTerm a)
        (.app2 (.cutValue sMvi .w32) ctaTerm (.app2 (.ibin .xor ⟨.b, .w32⟩) a (.const 8)))) = some r ∧
        0 ≤ r ∧ r < 2 ^ 32 ∧ -1 ≤ toSigned .w32 r ∧ toSigned .w32 r < maxS ∧ (P → toSigned .w32 r < ns) := by
    intro a v hv hreq ha
    have h8 := hxor_lt v 8 hv (by decide)
    exact vl_max_s32_preserve hmaxS (evalIntRV_cutValue (w := .w32) hcta ha)
      (evalIntRV_cutValue (w := .w32) hcta (hcxor a v 8 hv (by decide) ha))
      (hlane v hv hreq) (hlane (v ^^^ 8) h8.1 (by rw [h8.2, hreq]))
  have hquad : ∀ (a : SymTerm) (v : ℕ), v < 256 → v / 16 = t / 16 →
      evalIntRV rv env M₀ a = some (v : ℤ) →
      ∃ r, evalIntRV rv env M₀ (.app2 (.ibin .max ⟨.s, .w32⟩)
        (.app2 (.ibin .max ⟨.s, .w32⟩) (.app2 (.cutValue sMvi .w32) ctaTerm a)
          (.app2 (.cutValue sMvi .w32) ctaTerm (.app2 (.ibin .xor ⟨.b, .w32⟩) a (.const 8))))
        (.app2 (.ibin .max ⟨.s, .w32⟩) (.app2 (.cutValue sMvi .w32) ctaTerm (.app2 (.ibin .xor ⟨.b, .w32⟩) a (.const 4)))
          (.app2 (.cutValue sMvi .w32) ctaTerm (.app2 (.ibin .xor ⟨.b, .w32⟩) (.app2 (.ibin .xor ⟨.b, .w32⟩) a (.const 4)) (.const 8))))) = some r ∧
        0 ≤ r ∧ r < 2 ^ 32 ∧ -1 ≤ toSigned .w32 r ∧ toSigned .w32 r < maxS ∧ (P → toSigned .w32 r < ns) := by
    intro a v hv hreq ha
    have h4 := hxor_lt v 4 hv (by decide)
    have ⟨r1, hr1, _, _, hb1⟩ := hpair a v hv hreq ha
    have ⟨r2, hr2, _, _, hb2⟩ := hpair _ (v ^^^ 4) h4.1 (by rw [h4.2, hreq]) (hcxor a v 4 hv (by decide) ha)
    exact vl_max_s32_preserve hmaxS hr1 hr2 hb1 hb2
  have hoct : ∀ (a : SymTerm) (v : ℕ), v < 256 → v / 16 = t / 16 →
      evalIntRV rv env M₀ a = some (v : ℤ) →
      ∃ r, evalIntRV rv env M₀ (.app2 (.ibin .max ⟨.s, .w32⟩)
        (.app2 (.ibin .max ⟨.s, .w32⟩)
          (.app2 (.ibin .max ⟨.s, .w32⟩) (.app2 (.cutValue sMvi .w32) ctaTerm a)
            (.app2 (.cutValue sMvi .w32) ctaTerm (.app2 (.ibin .xor ⟨.b, .w32⟩) a (.const 8))))
          (.app2 (.ibin .max ⟨.s, .w32⟩) (.app2 (.cutValue sMvi .w32) ctaTerm (.app2 (.ibin .xor ⟨.b, .w32⟩) a (.const 4)))
            (.app2 (.cutValue sMvi .w32) ctaTerm (.app2 (.ibin .xor ⟨.b, .w32⟩) (.app2 (.ibin .xor ⟨.b, .w32⟩) a (.const 4)) (.const 8)))))
        (.app2 (.ibin .max ⟨.s, .w32⟩)
          (.app2 (.ibin .max ⟨.s, .w32⟩) (.app2 (.cutValue sMvi .w32) ctaTerm (.app2 (.ibin .xor ⟨.b, .w32⟩) a (.const 2)))
            (.app2 (.cutValue sMvi .w32) ctaTerm (.app2 (.ibin .xor ⟨.b, .w32⟩) (.app2 (.ibin .xor ⟨.b, .w32⟩) a (.const 2)) (.const 8))))
          (.app2 (.ibin .max ⟨.s, .w32⟩) (.app2 (.cutValue sMvi .w32) ctaTerm (.app2 (.ibin .xor ⟨.b, .w32⟩) (.app2 (.ibin .xor ⟨.b, .w32⟩) a (.const 2)) (.const 4)))
            (.app2 (.cutValue sMvi .w32) ctaTerm (.app2 (.ibin .xor ⟨.b, .w32⟩) (.app2 (.ibin .xor ⟨.b, .w32⟩) (.app2 (.ibin .xor ⟨.b, .w32⟩) a (.const 2)) (.const 4)) (.const 8)))))) = some r ∧
        0 ≤ r ∧ r < 2 ^ 32 ∧ -1 ≤ toSigned .w32 r ∧ toSigned .w32 r < maxS ∧ (P → toSigned .w32 r < ns) := by
    intro a v hv hreq ha
    have h2 := hxor_lt v 2 hv (by decide)
    have ⟨r1, hr1, _, _, hb1⟩ := hquad a v hv hreq ha
    have ⟨r2, hr2, _, _, hb2⟩ := hquad _ (v ^^^ 2) h2.1 (by rw [h2.2, hreq]) (hcxor a v 2 hv (by decide) ha)
    exact vl_max_s32_preserve hmaxS hr1 hr2 hb1 hb2
  have htid := evalIntRV_env_tid (rv := rv) (M₀ := M₀) he
  have h1 := hxor_lt t 1 ht (by decide)
  have ⟨r1, hr1, _, _, hb1⟩ := hoct (.var .tid) t ht rfl htid
  have ⟨r2, hr2, _, _, hb2⟩ := hoct _ (t ^^^ 1) h1.1 h1.2 (hcxor (.var .tid) t 1 ht (by decide) htid)
  exact vl_max_s32_preserve hmaxS hr1 hr2 hb1 hb2

theorem vl_warp_max32_eval {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t sMvi : ℕ} {ctaTerm : SymTerm} {cta maxS ns : ℤ} {P : Prop}
    (hmaxS : maxS ≤ 2 ^ 31) (he : EnvAgrees L cid t env) (ht : t < 256)
    (hcta : evalIntRV rv env M₀ ctaTerm = some cta)
    (hlane : ∀ t' : ℕ, t' < 256 → t' / 32 = t / 32 →
      -1 ≤ toSigned .w32 (rv.cuts sMvi cta t') ∧ toSigned .w32 (rv.cuts sMvi cta t') < maxS ∧
      (P → toSigned .w32 (rv.cuts sMvi cta t') < ns)) :
    ∃ r, evalIntRV rv env M₀ (vl_wmax32Term sMvi ctaTerm) = some r ∧
      0 ≤ r ∧ r < 2 ^ 32 ∧ -1 ≤ toSigned .w32 r ∧ toSigned .w32 r < maxS ∧ (P → toSigned .w32 r < ns) := by
  have hxor_lt : ∀ a m : ℕ, a < 256 → m < 32 → (a ^^^ m) < 256 ∧ (a ^^^ m) / 32 = a / 32 := by
    intro a m ha hm
    have : ∀ x : Fin 256, ∀ y : Fin 32, (x.val ^^^ y.val) < 256 ∧ (x.val ^^^ y.val) / 32 = x.val / 32 := by decide
    exact this ⟨a, ha⟩ ⟨m, hm⟩
  have hcxor : ∀ (a : SymTerm) (v m : ℕ), v < 256 → m < 32 →
      evalIntRV rv env M₀ a = some (v : ℤ) →
      evalIntRV rv env M₀ (.app2 (.ibin .xor ⟨.b, .w32⟩) a (.const m)) = some ((v ^^^ m : ℕ) : ℤ) := fun a v m hv hm ha => by
    simpa [Int.toNat_natCast] using evalIntRV_xor32 (bas := .b) ha (evalIntRV_const _ _ _ m)
      (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by omega)
  let mkStep (m : ℕ) (f : SymTerm → SymTerm) (a : SymTerm) : SymTerm :=
    .app2 (.ibin .max ⟨.s, .w32⟩) (f a) (f (.app2 (.ibin .xor ⟨.b, .w32⟩) a (.const m)))
  have hlift : ∀ (m : ℕ) (hm : m < 32) (f : SymTerm → SymTerm),
      (∀ (a : SymTerm) (v : ℕ), v < 256 → v / 32 = t / 32 → evalIntRV rv env M₀ a = some (v : ℤ) →
        ∃ r, evalIntRV rv env M₀ (f a) = some r ∧
          0 ≤ r ∧ r < 2 ^ 32 ∧ -1 ≤ toSigned .w32 r ∧ toSigned .w32 r < maxS ∧ (P → toSigned .w32 r < ns)) →
      (∀ (a : SymTerm) (v : ℕ), v < 256 → v / 32 = t / 32 → evalIntRV rv env M₀ a = some (v : ℤ) →
        ∃ r, evalIntRV rv env M₀ (mkStep m f a) = some r ∧
          0 ≤ r ∧ r < 2 ^ 32 ∧ -1 ≤ toSigned .w32 r ∧ toSigned .w32 r < maxS ∧ (P → toSigned .w32 r < ns)) := by
    intro m hm f hf a v hv hreq ha
    have hm' := hxor_lt v m hv hm
    have ⟨r1, hr1, _, _, hb1⟩ := hf a v hv hreq ha
    have ⟨r2, hr2, _, _, hb2⟩ := hf _ (v ^^^ m) hm'.1 (by rw [hm'.2, hreq]) (hcxor a v m hv hm ha)
    exact vl_max_s32_preserve hmaxS hr1 hr2 hb1 hb2
  have h16 : ∀ (a : SymTerm) (v : ℕ), v < 256 → v / 32 = t / 32 → evalIntRV rv env M₀ a = some (v : ℤ) →
      ∃ r, evalIntRV rv env M₀ (.app2 (.ibin .max ⟨.s, .w32⟩) (.app2 (.cutValue sMvi .w32) ctaTerm a)
        (.app2 (.cutValue sMvi .w32) ctaTerm (.app2 (.ibin .xor ⟨.b, .w32⟩) a (.const 16)))) = some r ∧
        0 ≤ r ∧ r < 2 ^ 32 ∧ -1 ≤ toSigned .w32 r ∧ toSigned .w32 r < maxS ∧ (P → toSigned .w32 r < ns) := by
    intro a v hv hreq ha
    have h16' := hxor_lt v 16 hv (by decide)
    exact vl_max_s32_preserve hmaxS (evalIntRV_cutValue (w := .w32) hcta ha)
      (evalIntRV_cutValue (w := .w32) hcta (hcxor a v 16 hv (by decide) ha))
      (hlane v hv hreq) (hlane (v ^^^ 16) h16'.1 (by rw [h16'.2, hreq]))
  have h8 := hlift 8 (by decide) _ h16
  have h4 := hlift 4 (by decide) _ h8
  have h2 := hlift 2 (by decide) _ h4
  have h1 := hlift 1 (by decide) _ h2
  exact h1 (.var .tid) t ht rfl (evalIntRV_env_tid (rv := rv) (M₀ := M₀) he)

theorem vl_noPadding_lse {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit}
    {o : TensorLayout (Outcome (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit)}
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits).Layout = some layout)
    (ho : layout.outputs[1]? = some o)
    (b : Fin B) (h_f : Fin H) (i_f : Fin (seqlen_q b)) :
    ∃ k < 1, o.shape.InShape (bumpLast [(b : ℤ), (h_f : ℤ), (i_f : ℤ)] k) := by
  dsimp only [FlashAttnFwdCombine_spec] at hlay; injection hlay with hlay; subst hlay
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ho; subst ho
  refine ⟨0, by decide, ?_⟩
  simp only [bumpLast, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, add_zero,
    Shape.InShape]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, ?_⟩, trivial⟩
  have heq : (⟨((b : ℤ)).toNat, by omega⟩ : Fin B) = b := Fin.ext (by simp)
  rw [heq]; omega

theorem vl_noPadding_o {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit}
    {o : TensorLayout (Outcome (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit)}
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits).Layout = some layout)
    (ho : layout.outputs[0]? = some o)
    (span : ℕ) (hspan : 0 < span)
    (b : Fin B) (i_f : Fin (seqlen_q b)) (h_f : Fin H) (d_f : Fin Dv) :
    ∃ k < span, o.shape.InShape (bumpLast [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] k) := by
  dsimp only [FlashAttnFwdCombine_spec] at hlay; injection hlay with hlay; subst hlay
  simp only [List.getElem?_cons_zero, Option.some.injEq] at ho; subst ho
  refine ⟨0, hspan, ?_⟩
  simp only [bumpLast, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, add_zero,
    Shape.InShape]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, ?_⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  have heq : (⟨((b : ℤ)).toNat, by omega⟩ : Fin B) = b := Fin.ext (by simp)
  rw [heq]; omega


theorem vl_algo1_cut130 {E : StructuralSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (hA1 : SafeVarlenAlgo1 BM L B H seqlen_q rv) (hntid : E.ntid = 256)
    {cl : CutLineSummary} (hloop : E.loopAt cl.site = none) (hw : cl.width = .w32)
    (hruns : cl.runs = vl_t1273) (hrv : cl.rawVals = [vl_raw130]) (hrh : cl.rawHolds = [.const 1]) :
    E.CutLineHoldsAtRV L M₀ rv cl := by
  apply vl_cut_single hloop hw hrv hrh
  intro _ cid t hg hr
  rw [hruns] at hr
  have hg' : InGrid L 256 cid t := by rw [← hntid]; exact hg
  have he := envAgrees_threadEnv L cid t
  obtain ⟨h27, h42⟩ := holdsInRV_pbin_and_elim hr
  have h1 := evalIntRV_vl_t27_elim F he h27
  have ht := evalIntRV_vl_t42_elim he hg'.2.2.2 h42
  obtain ⟨_, _, _, hev, h0, h31⟩ := evalIntRV_vl_raw130 F hA1 he hg' ht h1
  exact ⟨⟨_, hev, h0, by omega⟩, (holdsInRV_iff_evalIntRV (evalIntRV_const _ _ _ 1)).mpr rfl⟩

theorem vl_algo1_cut133 {E : StructuralSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    (hntid : E.ntid = 256)
    {cl : CutLineSummary} (hloop : E.loopAt cl.site = none) (hw : cl.width = .w32)
    (hruns : cl.runs = vl_t1273) (hrv : cl.rawVals = [vl_raw133]) (hrh : cl.rawHolds = [vl_holds133]) :
    E.CutLineHoldsAtRV L M₀ rv cl := by
  apply vl_cut_single hloop hw hrv hrh
  intro _ cid t hg hr
  rw [hruns] at hr
  have hg' : InGrid L 256 cid t := by rw [← hntid]; exact hg
  have he := envAgrees_threadEnv L cid t
  have ht := evalIntRV_vl_t42_elim he hg'.2.2.2 (holdsInRV_pbin_and_elim hr).2
  have hbal := evalIntRV_vl_ballotTermVar (rv := rv) (M₀ := M₀) he ht 31 (by decide)
  have hpop := evalIntRV_popc_b32 hbal
  set p := ((List.range Width.w32.bits).countP (bitsOf Width.w32 _).testBit : ℕ)
  have hp_le : (p : ℤ) ≤ 32 := popc_w32_le _
  have hraw : evalIntRV rv (threadEnv L cid t) M₀ vl_raw133 = some (p : ℤ) := hpop
  have hs := evalIntRV_signed32_of_lt hraw (Int.natCast_nonneg _) (by omega)
  refine ⟨⟨(p : ℤ), hraw, Int.natCast_nonneg _, by omega⟩, ?_⟩
  exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and_ones
    (evalIntRV_zcmp_true (c := .le) (evalIntRV_const _ _ _ 0) hs (by simp [Cmp.eval]))
    (evalIntRV_zcmp_true (c := .le) hs (evalIntRV_const _ _ _ 32) (by simp [Cmp.eval, hp_le])))).mpr rfl

theorem vl_algo1_cut140 {E : StructuralSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (hA1 : SafeVarlenAlgo1 BM L B H seqlen_q rv) (hntid : E.ntid = 256)
    {cl133 cl : CutLineSummary} (h133_mem : cl133 ∈ E.cutLines) (h133_lt : cl133.site < cl.site)
    (h133_loop : E.loopAt cl133.site = none) (h133_call : cl133.call = .app2 (.cutValue 133 .w32) vl_ctaKey vl_warpBase)
    (h133_runs : cl133.runs = vl_t1273) (h133_rv : cl133.rawVals = [vl_raw133])
    (hloop : E.loopAt cl.site = none) (hw : cl.width = .w32)
    (hruns : cl.runs = vl_runs140) (hrv : cl.rawVals = [vl_raw140]) (hrh : cl.rawHolds = [.const 1]) :
    E.CutLineHoldsAtRV L M₀ rv cl := by
  apply vl_cut_single hloop hw hrv hrh
  intro hearl cid t hg hr
  rw [hruns] at hr
  have hg' : InGrid L 256 cid t := by rw [← hntid]; exact hg
  have he := envAgrees_threadEnv L cid t
  obtain ⟨h27ne, h42⟩ := holdsInRV_pbin_and_elim hr
  obtain ⟨h27, _⟩ := holdsInRV_pbin_and_elim h27ne
  have h1 := evalIntRV_vl_t27_elim F he h27
  have ht := evalIntRV_vl_t42_elim he hg'.2.2.2 h42
  have hwb := evalIntRV_vl_warpBase_lt32 (rv := rv) (M₀ := M₀) he ht
  have hcta : evalIntRV rv (threadEnv L cid t) M₀ vl_ctaKey = some (vlCtaKey cid) := by
    simpa [vl_ctaKey, ctaKeyVal, vlCtaKey] using evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he
  have hr133 : HoldsInRV rv (threadEnv L cid t) M₀ cl133.runs := by
    rw [h133_runs]
    exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and_ones
      (evalIntRV_vl_algo1 F he h1).2.2.1 (evalIntRV_vl_t42_intro he ht))).mpr rfl
  obtain ⟨_, ⟨hc133_0, hc133_32⟩, _⟩ :=
    vl_earlier_cut_val hearl h133_mem h133_lt h133_loop h133_call h133_rv hg hr133 hcta hwb
  have hc133 := evalIntRV_cutValue (s := 133) (w := .w32) hcta hwb
  have hadd := evalIntRV_add32 (bas := .s) hc133 (evalIntRV_const _ _ _ 4294967295)
  have hmod0 : 0 ≤ (rv.cuts 133 (vlCtaKey cid) 0 + 4294967295) % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
  have hmod32 : (rv.cuts 133 (vlCtaKey cid) 0 + 4294967295) % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  have hand := evalIntRV_and32_mask_lo (bas := .u) (k := 5) hadd (evalIntRV_const _ _ _ 31) (by decide) hmod0 hmod32
  set idx := ((rv.cuts 133 (vlCtaKey cid) 0 + 4294967295) % 2 ^ 32) % 2 ^ 5
  have hidx0 : 0 ≤ idx := Int.emod_nonneg _ (by norm_num)
  have hidx32 : idx < 32 := Int.emod_lt_of_pos _ (by norm_num)
  have hadd0 := evalIntRV_add32_exact (bas := .u) hwb hand (by omega) (by omega)
  simp only [zero_add] at hadd0
  obtain ⟨k, _, _, _, _, hoff, _, hp0, _, h121_bd, _⟩ := evalIntRV_vl_algo1_loop54 F hA1 he hg' h1
  have h121 := evalIntRV_cutValue (s := 121) (w := .w32) hcta (evalIntRV_zbin_add hadd0 hoff)
  have ⟨hv0, hv31⟩ := h121_bd idx.toNat (by omega)
  have hidx_eq : ((idx.toNat : ℕ) : ℤ) = idx := Int.toNat_of_nonneg hidx0
  rw [hidx_eq] at hv0 hv31
  exact ⟨⟨_, h121, hv0, by omega⟩, (holdsInRV_iff_evalIntRV (evalIntRV_const _ _ _ 1)).mpr rfl⟩

theorem vl_algo1_cut141 {E : StructuralSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (hA1 : SafeVarlenAlgo1 BM L B H seqlen_q rv) (hntid : E.ntid = 256)
    {cl133 cl : CutLineSummary} (h133_mem : cl133 ∈ E.cutLines) (h133_lt : cl133.site < cl.site)
    (h133_loop : E.loopAt cl133.site = none) (h133_call : cl133.call = .app2 (.cutValue 133 .w32) vl_ctaKey vl_warpBase)
    (h133_runs : cl133.runs = vl_t1273) (h133_rv : cl133.rawVals = [vl_raw133])
    (hloop : E.loopAt cl.site = none) (hw : cl.width = .w32)
    (hruns : cl.runs = vl_t1273) (hrv : cl.rawVals = [vl_raw141])
    (hrh : cl.rawHolds = [.app2 (.zcmp .le) (.const 0) (signed32Term vl_raw141)]) :
    E.CutLineHoldsAtRV L M₀ rv cl := by
  apply vl_cut_single hloop hw hrv hrh
  intro hearl cid t hg hr
  rw [hruns] at hr
  have hg' : InGrid L 256 cid t := by rw [← hntid]; exact hg
  have he := envAgrees_threadEnv L cid t
  obtain ⟨h27, h42⟩ := holdsInRV_pbin_and_elim hr
  have h1 := evalIntRV_vl_t27_elim F he h27
  have ht := evalIntRV_vl_t42_elim he hg'.2.2.2 h42
  have hwb := evalIntRV_vl_warpBase_lt32 (rv := rv) (M₀ := M₀) he ht
  have hcta : evalIntRV rv (threadEnv L cid t) M₀ vl_ctaKey = some (vlCtaKey cid) := by
    simpa [vl_ctaKey, ctaKeyVal, vlCtaKey] using evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he
  have hr133 : HoldsInRV rv (threadEnv L cid t) M₀ cl133.runs := by
    rw [h133_runs]
    exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and_ones
      (evalIntRV_vl_algo1 F he h1).2.2.1 (evalIntRV_vl_t42_intro he ht))).mpr rfl
  obtain ⟨h133_eq, _, _⟩ :=
    vl_earlier_cut_val hearl h133_mem h133_lt h133_loop h133_call h133_rv hg hr133 hcta hwb
  have hbal := evalIntRV_vl_ballotTermVar (rv := rv) (M₀ := M₀) he ht 31 (by decide)
  have hpop := evalIntRV_popc_b32 hbal
  unfold vl_raw133 at h133_eq
  rw [hpop, Option.some.injEq] at h133_eq
  have hp_le : rv.cuts 133 (vlCtaKey cid) 0 ≤ 32 := by rw [← h133_eq]; exact popc_w32_le _
  have hp_0 : 0 ≤ rv.cuts 133 (vlCtaKey cid) 0 := by rw [← h133_eq]; exact Int.natCast_nonneg _
  obtain ⟨k, _, hk1, hkB, hkm1, _, _, _, _, _, _⟩ := evalIntRV_vl_algo1_loop54 F hA1 he hg' h1
  have hB := F.hB_lt
  have hk_add := evalIntRV_add64_exact (bas := .u) hkm1 (evalIntRV_const _ _ _ 1) (by omega) (by omega)
  have hk_sub : evalIntRV rv (threadEnv L cid t) M₀
      (.app2 (.ibin .sub ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) vl_kMinus1 (.const 1)) (.const 1)) =
      some ((k : ℤ) - 1) := by
    have h := evalIntRV_sub64 (bas := .u) hk_add (evalIntRV_const _ _ _ 1)
    rw [h, Option.some.injEq, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hstep := evalIntRV_zbin_mul (evalIntRV_const _ _ _ 32) hk_sub
  have hc133 := evalIntRV_cutValue (s := 133) (w := .w32) hcta hwb
  have hraw : evalIntRV rv (threadEnv L cid t) M₀ vl_raw141 = some (rv.cuts 133 (vlCtaKey cid) 0 + 32 * ((k : ℤ) - 1)) :=
    evalIntRV_add32_exact (bas := .s) hc133 hstep (by omega) (by omega)
  have hs := evalIntRV_signed32_of_lt hraw (by omega) (by omega)
  refine ⟨⟨_, hraw, by omega, by omega⟩, ?_⟩
  exact (holdsInRV_iff_evalIntRV (evalIntRV_zcmp_true (c := .le) (evalIntRV_const _ _ _ 0) hs (by simp [Cmp.eval]; omega))).mpr rfl

theorem toSigned_w32_ne_zero {x : ℤ} (h0 : 0 < x) (hlt : x < 2 ^ 32) : toSigned .w32 x ≠ 0 := by
  unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega

theorem vl_algo1_cut143 {E : StructuralSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (hA1 : SafeVarlenAlgo1 BM L B H seqlen_q rv) (hntid : E.ntid = 256) (hnx : L.nctaid.x < 2 ^ 31)
    {cl130 cl133 cl140 cl : CutLineSummary}
    (h130_mem : cl130 ∈ E.cutLines) (h130_lt : cl130.site < cl.site)
    (h130_loop : E.loopAt cl130.site = none) (h130_call : cl130.call = .app2 (.cutValue 130 .w32) vl_ctaKey (.var .tid))
    (h130_runs : cl130.runs = vl_t1273) (h130_rv : cl130.rawVals = [vl_raw130])
    (h133_mem : cl133 ∈ E.cutLines) (h133_lt : cl133.site < cl.site)
    (h133_loop : E.loopAt cl133.site = none) (h133_call : cl133.call = .app2 (.cutValue 133 .w32) vl_ctaKey vl_warpBase)
    (h133_runs : cl133.runs = vl_t1273) (h133_rv : cl133.rawVals = [vl_raw133])
    (h140_mem : cl140 ∈ E.cutLines) (h140_lt : cl140.site < cl.site)
    (h140_loop : E.loopAt cl140.site = none) (h140_call : cl140.call = .app2 (.cutValue 140 .w32) vl_ctaKey vl_warpBase)
    (h140_runs : cl140.runs = vl_runs140) (h140_rv : cl140.rawVals = [vl_raw140])
    (hloop : E.loopAt cl.site = none) (hw : cl.width = .w32)
    (hruns : cl.runs = vl_t1273) (hrv : cl.rawVals = [vl_raw143])
    (hrh : cl.rawHolds = [.app2 (.zcmp .le) (.const 0) (signed32Term vl_raw143)]) :
    E.CutLineHoldsAtRV L M₀ rv cl := by
  apply vl_cut_single hloop hw hrv hrh
  intro hearl cid t hg hr
  rw [hruns] at hr
  have hg' : InGrid L 256 cid t := by rw [← hntid]; exact hg
  have he := envAgrees_threadEnv L cid t
  obtain ⟨h27, h42⟩ := holdsInRV_pbin_and_elim hr
  have h1 := evalIntRV_vl_t27_elim F he h27
  have ht := evalIntRV_vl_t42_elim he hg'.2.2.2 h42
  have hwb := evalIntRV_vl_warpBase_lt32 (rv := rv) (M₀ := M₀) he ht
  have hcta : evalIntRV rv (threadEnv L cid t) M₀ vl_ctaKey = some (vlCtaKey cid) := by
    simpa [vl_ctaKey, ctaKeyVal, vlCtaKey] using evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he
  obtain ⟨k, htrips, hk1, hkB, _, hoff, hpt, hp0, hpx, h121_bd, h121_mono⟩ := evalIntRV_vl_algo1_loop54 F hA1 he hg' h1
  set prevTot := rv.cuts 54 (vlCtaKey cid) (0 + 18446744073709551616 * ((k : ℤ) - 1))
  have hB := F.hB_lt
  have hcx_lt31 : (cid.x : ℤ) < 2 ^ 31 := by have := hg'.1; omega
  have hcx : evalIntRV rv (threadEnv L cid t) M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := evalIntRV_env_ctaidX he
  have hsub1 := evalIntRV_sub32_exact (bas := .s) hcx hpt (by omega) (by omega)
  have hbal := evalIntRV_vl_ballotTermVar (rv := rv) (M₀ := M₀) he ht 31 (by decide)
  set P : ℕ → Bool := fun j => decide (toSigned .w32 (rv.cuts 130 (vlCtaKey cid) j) ≤ toSigned .w32 (cid.x : ℤ))
  have hm_lt : ballotMaskN P 32 < 2 ^ 32 := ballotMaskN_lt P 32
  by_cases hmz : ballotMaskN P 32 = 0
  · have hbal0 : evalIntRV rv (threadEnv L cid t) M₀ (vl_ballotTermVar 31) = some 0 := by
      rw [hbal, hmz]; rfl
    have heq1 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) (vl_ballotTermVar 31) (.const 0)) = some 1 := by
      simpa [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval] using
        evalIntRV_setp_s32 (c := .eq) hbal0 (evalIntRV_const _ _ _ 0)
    have hsel := evalIntRV_selp_true_int (b := .app2 (.cutValue 140 .w32) vl_ctaKey vl_warpBase) heq1 (evalIntRV_const _ _ _ 0)
    have hraw : evalIntRV rv (threadEnv L cid t) M₀ vl_raw143 = some ((cid.x : ℤ) - prevTot) := by
      have h := evalIntRV_sub32_exact (bas := .s) hsub1 hsel (by omega) (by omega)
      simpa [vl_raw143] using h
    have hs := evalIntRV_signed32_of_lt hraw (by omega) (by omega)
    refine ⟨⟨_, hraw, by omega, by omega⟩, ?_⟩
    exact (holdsInRV_iff_evalIntRV (evalIntRV_zcmp_true (c := .le) (evalIntRV_const _ _ _ 0) hs (by simp [Cmp.eval]; omega))).mpr rfl
  · have h130_lane : ∀ i : ℕ, i < 32 →
        rv.cuts 130 (vlCtaKey cid) i =
          rv.cuts 121 (vlCtaKey cid) ((i : ℤ) + 18446744073709551616 * ((k : ℤ) - 1)) + prevTot := by
      intro i hi
      have hgi : InGrid L E.ntid cid i := by rw [hntid]; exact ⟨hg'.1, hg'.2.1, hg'.2.2.1, by omega⟩
      have hei := envAgrees_threadEnv L cid i
      have hri : HoldsInRV rv (threadEnv L cid i) M₀ cl130.runs := by
        rw [h130_runs]
        exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and_ones
          (evalIntRV_vl_algo1 F hei h1).2.2.1 (evalIntRV_vl_t42_intro hei hi))).mpr rfl
      have hctai : evalIntRV rv (threadEnv L cid i) M₀ vl_ctaKey = some (vlCtaKey cid) := by
        simpa [vl_ctaKey, ctaKeyVal, vlCtaKey] using evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) hei
      obtain ⟨heq_i, _, _⟩ := vl_earlier_cut_val hearl h130_mem h130_lt h130_loop h130_call h130_rv hgi hri hctai
        (evalIntRV_env_tid hei)
      have htr_i := evalIntRV_env_ctaTrips (rv := rv) (M₀ := M₀) hei htrips
      have hkm1_i : evalIntRV rv (threadEnv L cid i) M₀ vl_kMinus1 = some ((k : ℤ) - 1) := by
        unfold vl_kMinus1
        have h := evalIntRV_sub64 (bas := .u) htr_i (evalIntRV_const _ _ _ 1)
        rw [h, Option.some.injEq, Int.emod_eq_of_lt (by omega) (by omega)]
      have hoff_i : evalIntRV rv (threadEnv L cid i) M₀ vl_off64 = some (18446744073709551616 * ((k : ℤ) - 1)) :=
        evalIntRV_zbin_mul (evalIntRV_const _ _ _ 18446744073709551616) hkm1_i
      have hpt_i : evalIntRV rv (threadEnv L cid i) M₀ vl_prevTot = some prevTot :=
        evalIntRV_cutValue (s := 54) (w := .w32) hctai (evalIntRV_zbin_add (evalIntRV_const _ _ _ 0) hoff_i)
      have h121_i := evalIntRV_cutValue (s := 121) (w := .w32) hctai
        (evalIntRV_zbin_add (evalIntRV_env_tid hei) hoff_i)
      have ⟨hv0, hv31⟩ := h121_bd i hi
      have hraw_i : evalIntRV rv (threadEnv L cid i) M₀ vl_raw130 =
          some (rv.cuts 121 (vlCtaKey cid) ((i : ℤ) + 18446744073709551616 * ((k : ℤ) - 1)) + prevTot) :=
        evalIntRV_add32_exact (bas := .s) h121_i hpt_i (by omega) (by omega)
      rw [hraw_i, Option.some.injEq] at heq_i
      exact heq_i.symm
    have hP_iff : ∀ i < 32, P i = true ↔
        rv.cuts 121 (vlCtaKey cid) ((i : ℤ) + 18446744073709551616 * ((k : ℤ) - 1)) + prevTot ≤ (cid.x : ℤ) := by
      intro i hi
      have ⟨hv0, hv31⟩ := h121_bd i hi
      simp only [P, h130_lane i hi, decide_eq_true_eq]
      rw [toSigned_w32_of_lt (by omega), toSigned_w32_of_lt (by omega)]
    have hmono : ∀ i j, i ≤ j → j < 32 → P j = true → P i = true := by
      intro i j hij hj hPj
      rw [hP_iff i (by omega)]
      rw [hP_iff j hj] at hPj
      have := h121_mono i j hij hj
      omega
    have ⟨hp1, hp32, hP_last⟩ := ballot_popc_last_true hmono hmz
    set p : ℕ := (List.range Width.w32.bits).countP (bitsOf Width.w32 (ballotMaskN P 32 : ℤ)).testBit
    have hlast_le : rv.cuts 121 (vlCtaKey cid) ((((p - 1 : ℕ) : ℤ)) + 18446744073709551616 * ((k : ℤ) - 1)) + prevTot ≤ (cid.x : ℤ) :=
      (hP_iff (p - 1) (by omega)).mp hP_last
    have ⟨hlast_0, hlast_31⟩ := h121_bd (p - 1) (by omega)
    have hr133 : HoldsInRV rv (threadEnv L cid t) M₀ cl133.runs := by
      rw [h133_runs]
      exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and_ones
        (evalIntRV_vl_algo1 F he h1).2.2.1 (evalIntRV_vl_t42_intro he ht))).mpr rfl
    obtain ⟨h133_eq, _, _⟩ := vl_earlier_cut_val hearl h133_mem h133_lt h133_loop h133_call h133_rv hg hr133 hcta hwb
    have hpop := evalIntRV_popc_b32 hbal
    unfold vl_raw133 at h133_eq
    rw [hpop, Option.some.injEq] at h133_eq
    have hc133_val : rv.cuts 133 (vlCtaKey cid) 0 = (p : ℤ) := h133_eq.symm
    have hts_ne : toSigned .w32 (ballotMaskN P 32 : ℤ) ≠ 0 :=
      toSigned_w32_ne_zero (by omega) (by exact_mod_cast hm_lt)
    have hbalC := evalIntRV_vl_ballotTermConst (rv := rv) (M₀ := M₀) he 31 (by decide)
    have hcmpC0 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) (vl_ballotTermConst 31) (.const 0)) = some 0 := by
      have h := evalIntRV_setp_s32 (c := .eq) hbalC (evalIntRV_const _ _ _ 0)
      rw [h, Option.some.injEq]
      simp [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval]
      exact hts_ne
    have hr140 : HoldsInRV rv (threadEnv L cid t) M₀ cl140.runs := by
      rw [h140_runs]
      exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and_ones
        (evalIntRV_pbin_and_ones (evalIntRV_vl_algo1 F he h1).2.2.1 (evalIntRV_pnot_zero hcmpC0))
        (evalIntRV_vl_t42_intro he ht))).mpr rfl
    obtain ⟨h140_eq, _, _⟩ := vl_earlier_cut_val hearl h140_mem h140_lt h140_loop h140_call h140_rv hg hr140 hcta hwb
    have hc133 := evalIntRV_cutValue (s := 133) (w := .w32) hcta hwb
    rw [hc133_val] at hc133
    have hadd133 := evalIntRV_add32 (bas := .s) hc133 (evalIntRV_const _ _ _ 4294967295)
    have hmod_eq : ((p : ℤ) + 4294967295) % 2 ^ 32 = (p : ℤ) - 1 := by omega
    rw [hmod_eq] at hadd133
    have hand133 := evalIntRV_and32_mask_lo (bas := .u) (k := 5) hadd133 (evalIntRV_const _ _ _ 31) (by decide) (by omega) (by omega)
    have hmod32 : ((p : ℤ) - 1) % 2 ^ 5 = ((p - 1 : ℕ) : ℤ) := by omega
    rw [hmod32] at hand133
    have hidx0 := evalIntRV_add32_exact (bas := .u) hwb hand133 (by omega) (by omega)
    simp only [zero_add] at hidx0
    have hraw140 : evalIntRV rv (threadEnv L cid t) M₀ vl_raw140 =
        some (rv.cuts 121 (vlCtaKey cid) (((p - 1 : ℕ) : ℤ) + 18446744073709551616 * ((k : ℤ) - 1))) :=
      evalIntRV_cutValue (s := 121) (w := .w32) hcta (evalIntRV_zbin_add hidx0 hoff)
    rw [hraw140, Option.some.injEq] at h140_eq
    have hcmpV0 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) (vl_ballotTermVar 31) (.const 0)) = some 0 := by
      have h := evalIntRV_setp_s32 (c := .eq) hbal (evalIntRV_const _ _ _ 0)
      rw [h, Option.some.injEq]
      simp [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval]
      exact hts_ne
    have hc140 := evalIntRV_cutValue (s := 140) (w := .w32) hcta hwb
    rw [← h140_eq] at hc140
    have hsel := evalIntRV_selp_false_int (a := .const 0) hcmpV0 hc140
    have hraw : evalIntRV rv (threadEnv L cid t) M₀ vl_raw143 =
        some (((cid.x : ℤ) - prevTot) - rv.cuts 121 (vlCtaKey cid) (((p - 1 : ℕ) : ℤ) + 18446744073709551616 * ((k : ℤ) - 1))) := by
      have h := evalIntRV_sub32_exact (bas := .s) hsub1 hsel (by omega) (by omega)
      simpa [vl_raw143] using h
    have hs := evalIntRV_signed32_of_lt hraw (by omega) (by omega)
    refine ⟨⟨_, hraw, by omega, by omega⟩, ?_⟩
    exact (holdsInRV_iff_evalIntRV (evalIntRV_zcmp_true (c := .le) (evalIntRV_const _ _ _ 0) hs (by simp [Cmp.eval]; omega))).mpr rfl


private theorem evalIntRV_env_sharedLoad_M {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} (M₀ : Mem 𝕜)
    {L : Launch 𝕜} {cid : Dim3} {t s p : ℕ} {w : Width} {v : ℤ}
    (he : EnvAgrees L cid t env)
    (h : rv.sharedLoad s p w cid.x cid.y cid.z = some (.int v)) :
    evalIntRV rv env M₀ (.var (.sharedLoad s p w)) = some v :=
  evalIntRV_env_sharedLoad he h

private theorem evalIntRV_env_ctaTrips_M {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} (M₀ : Mem 𝕜)
    {L : Launch 𝕜} {cid : Dim3} {t s : ℕ} {v : ℤ}
    (he : EnvAgrees L cid t env)
    (h : rv.ctaTrips s cid.x = some v) :
    evalIntRV rv env M₀ (.var (.ctaTrips s)) = some v :=
  evalIntRV_env_ctaTrips he h

end CutDrivers

section MemoEvalTactic

/-! Memoized, short-circuiting `O(|DAG|)` evaluator for `evalIntRV rv env M₀ term = some val`. -/

private structure VlEvalEnv where
  rv          : Expr
  env         : Expr
  mem         : Expr
  seedMap     : Std.HashMap Expr (Expr × Expr) := {}
  cutSeeds    : Array (Nat × Expr × Expr × Expr) := #[]
  eqAliases   : Array (Expr × Expr × Expr) := #[]
  memLoads    : Array (Expr × Expr × Expr) := #[]
  spec0       : Array (String × Expr × Expr) := #[]
  spec1       : Array (String × Expr × Expr × Expr) := #[]
  sharedLoads : Array (Nat × Nat × Expr × Expr) := #[]
  ctaTrips    : Array (Nat × Expr × Expr) := #[]
  covers      : Array (Expr × Expr × Expr × Expr × Expr) := #[]
  envAgrees   : Option (Expr × Expr × Expr × Expr) := none
  atIdx       : Option (Expr × Array Expr) := none
  preFacts    : Option Expr := none
  iter0       : Option (Expr × Expr) := none

private structure VlEvalVal where
  val    : Expr
  prf    : Expr
  /-- If `some (u, prfMod)`, then `prfMod : evalIntRV ... = some (u % 2^64)`. -/
  mod64? : Option (Expr × Expr) := none

private abbrev VlEvalM := StateRefT (Std.HashMap Expr VlEvalVal) TacticM

private def mkIntLit (z : Int) : Expr :=
  if z >= 0 then mkIntLitPos z.toNat
  else mkApp3 (mkConst ``Neg.neg [0]) (mkConst ``Int) (mkConst ``Int.instNegInt)
    (mkIntLitPos (-z).toNat)
where
  mkIntLitPos (n : Nat) : Expr :=
    mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``Int) (mkRawNatLit n)
      (mkApp (mkConst ``instOfNat) (mkRawNatLit n))

private def evalStrLit? (e : Expr) : MetaM (Option String) := do
  let w ← whnf e
  match w with
  | .lit (.strVal s) => return some s
  | _ => return none

private def evalNatConst? (e : Expr) : MetaM (Option Nat) := do
  let e ← whnf e
  if let some n := e.rawNatLit? then return some n
  match_expr e with
  | OfNat.ofNat _ n _ => return n.rawNatLit?
  | _ => return none

private partial def evalIntConst? (e : Expr) : MetaM (Option Int) := do
  let e ← instantiateMVars e
  match_expr e with
  | OfNat.ofNat _ n _ => return n.rawNatLit?.map Int.ofNat
  | Neg.neg _ _ x => return (← evalIntConst? x).map (· * (-1))
  | HPow.hPow _ _ _ _ b exp =>
    if let some bv ← evalIntConst? b then
      if let some ev ← evalNatConst? exp then
        if ev <= 64 then return some (bv ^ ev)
    return none
  | _ =>
    let eW ← whnf e
    match_expr eW with
    | Int.ofNat n => return (← evalNatConst? n).map Int.ofNat
    | Int.negSucc n => return (← evalNatConst? n).map fun k => -(Int.ofNat k + 1)
    | _ => return none

/-- Fast linear arithmetic check (`omega`, plus `decide` only on closed props). -/
private def tryProveProp (prop : Expr) : TacticM (Option Expr) := do
  let mvar ← mkFreshExprMVar prop
  let saved ← saveState
  try
    let goals ← Lean.Elab.Tactic.run mvar.mvarId! (do
      if !prop.hasFVar then
        evalTactic (← `(tactic| first | decide | omega))
      else
        evalTactic (← `(tactic| omega)))
    if goals.isEmpty then
      return some (← instantiateMVars mvar)
    else
      restoreState saved
      return none
  catch _ =>
    restoreState saved
    return none

private def tryProvePropHard (prop : Expr) : TacticM (Option Expr) := do
  if let some p ← tryProveProp prop then return some p
  let mvar ← mkFreshExprMVar prop
  let saved ← saveState
  try
    let goals ← Lean.Elab.Tactic.run mvar.mvarId! (do
      evalTactic (← `(tactic| ring_nf; omega)))
    if goals.isEmpty then
      return some (← instantiateMVars mvar)
    else
      restoreState saved
      return none
  catch _ =>
    restoreState saved
    return none

private def provePropOrThrow (msg : String) (prop : Expr) : TacticM Expr := do
  match ← tryProvePropHard prop with
  | some p => return p
  | none => throwError "vl_eval_rv: failed to prove {msg}: {prop}"

private partial def tryProveEq (a b : Expr) (allowRing : Bool := true) : TacticM (Option Expr) := do
  if a == b then return some (← mkEqRefl a)
  if ← withTransparency .reducible (isDefEq a b) then return some (← mkEqRefl a)
  match_expr a with
  | HDiv.hDiv _ _ _ _ a1 a2 =>
    match_expr b with
    | HDiv.hDiv _ _ _ _ b1 b2 =>
      if let some h1 ← tryProveEq a1 b1 allowRing then
        if let some h2 ← tryProveEq a2 b2 allowRing then
          return some (← mkCongr (← mkCongrArg a.appFn!.appFn! h1) h2)
    | _ => pure ()
  | HMod.hMod _ _ _ _ a1 a2 =>
    match_expr b with
    | HMod.hMod _ _ _ _ b1 b2 =>
      if let some h1 ← tryProveEq a1 b1 allowRing then
        if let some h2 ← tryProveEq a2 b2 allowRing then
          return some (← mkCongr (← mkCongrArg a.appFn!.appFn! h1) h2)
    | _ => pure ()
  | _ => pure ()
  let eqTy ← mkEq a b
  let mvar ← mkFreshExprMVar eqTy
  let saved ← saveState
  try
    let goals ← Lean.Elab.Tactic.run mvar.mvarId! (do
      if allowRing then
        evalTactic (← `(tactic| first | omega | (try norm_num); ring1))
      else
        evalTactic (← `(tactic| omega)))
    if goals.isEmpty then
      return some (← instantiateMVars mvar)
    else
      restoreState saved
      return none
  catch _ =>
    restoreState saved
    return none

private def extractBasic (ity : Expr) : MetaM Expr := do
  let ityW ← whnf ity
  match_expr ityW with
  | ITy.mk bas _ => whnf bas
  | _ => throwError "vl_eval_rv: bad ITy {ityW}"

private def extractWidth (ity : Expr) : MetaM Expr := do
  let ityW ← whnf ity
  match_expr ityW with
  | ITy.mk _ w => whnf w
  | _ => throwError "vl_eval_rv: bad ITy {ityW}"

private def mkParamLoadPrf (pfE : Expr) (off : Nat) : MetaM (Option Expr) := do
  let nm? : Option Name := match off with
    | 0 => some ``PreFactsVL.hload_0
    | 8 => some ``PreFactsVL.hload_8
    | 20 => some ``PreFactsVL.hload_20
    | 40 => some ``PreFactsVL.hload_40
    | 48 => some ``PreFactsVL.hload_48
    | 56 => some ``PreFactsVL.hload_56
    | 72 => some ``PreFactsVL.hload_72
    | 80 => some ``PreFactsVL.hload_80
    | 84 => some ``PreFactsVL.hload_84
    | 88 => some ``PreFactsVL.hload_88
    | 96 => some ``PreFactsVL.hload_96
    | 104 => some ``PreFactsVL.hload_104
    | 120 => some ``PreFactsVL.hload_120
    | 128 => some ``PreFactsVL.hload_128
    | 136 => some ``PreFactsVL.hload_136
    | 152 => some ``PreFactsVL.hload_152
    | 160 => some ``PreFactsVL.hload_160
    | 200 => some ``PreFactsVL.hload_200
    | 208 => some ``PreFactsVL.hload_208
    | 216 => some ``PreFactsVL.hload_216
    | 224 => some ``PreFactsVL.hload_224
    | 288 => some ``PreFactsVL.hload_288
    | _ => none
  match nm? with
  | some nm => return some (← mkAppM nm #[pfE])
  | none => return none

private def valOfEvalPrf (prf : Expr) : MetaM Expr := do
  let ty ← instantiateMVars (← inferType prf)
  match_expr ty with
  | Eq _ _ rhs =>
    match_expr rhs with
    | Option.some _ v => return v
    | _ =>
      let rhsW ← whnf rhs
      match_expr rhsW with
      | Option.some _ v => return v
      | _ => throwError "vl_eval_rv: expected some _ in {ty}"
  | _ => throwError "vl_eval_rv: expected Eq in {ty}"

private def decideCmp (cmpE xE yE : Expr) : TacticM (Option (Bool × Expr)) := do
  let cmpApp ← mkAppM ``Cmp.eval #[cmpE, xE, yE]
  let eqTrue ← mkEq cmpApp (mkConst ``Bool.true)
  let eqFalse ← mkEq cmpApp (mkConst ``Bool.false)
  if !cmpApp.hasFVar then
    if let some p ← tryProveProp eqTrue then return some (true, p)
    if let some p ← tryProveProp eqFalse then return some (false, p)
  let propOpt : Option Expr ← do
    let cW ← whnf cmpE
    if cW.isConstOf ``Cmp.eq then pure (some (← mkEq xE yE))
    else if cW.isConstOf ``Cmp.ne then pure (some (← mkAppM ``Ne #[xE, yE]))
    else if cW.isConstOf ``Cmp.lt then pure (some (← mkAppM ``LT.lt #[xE, yE]))
    else if cW.isConstOf ``Cmp.le then pure (some (← mkAppM ``LE.le #[xE, yE]))
    else if cW.isConstOf ``Cmp.gt then pure (some (← mkAppM ``GT.gt #[xE, yE]))
    else if cW.isConstOf ``Cmp.ge then pure (some (← mkAppM ``GE.ge #[xE, yE]))
    else pure none
  if let some prop := propOpt then
    if let some hp ← tryProveProp prop then
      let mvar ← mkFreshExprMVar eqTrue
      let saved ← saveState
      try
        let goals ← Lean.Elab.Tactic.run mvar.mvarId! (do
          evalTactic (← `(tactic| simp only [Cmp.eval, decide_eq_true_eq])))
        if goals.length == 1 then
          goals[0]!.assign hp
          return some (true, ← instantiateMVars mvar)
        else restoreState saved
      catch _ => restoreState saved
    let notProp ← mkAppM ``Not #[prop]
    if let some hnp ← tryProveProp notProp then
      let mvar ← mkFreshExprMVar eqFalse
      let saved ← saveState
      try
        let goals ← Lean.Elab.Tactic.run mvar.mvarId! (do
          evalTactic (← `(tactic| simp only [Cmp.eval, decide_eq_false_iff_not])))
        if goals.length == 1 then
          goals[0]!.assign hnp
          return some (false, ← instantiateMVars mvar)
        else restoreState saved
      catch _ => restoreState saved
  return none

private def tryToSignedId (wE xE : Expr) : TacticM (Option (Expr × Expr)) := do
  let wW ← whnf wE
  if wW.isConstOf ``Width.w32 then
    if let some hlt ← tryProveProp (← mkAppM ``LT.lt #[xE, mkIntLit (2 ^ 31)]) then
      let p ← mkAppM ``toSigned_w32_of_lt #[hlt]
      return some (xE, p)
  else if wW.isConstOf ``Width.w64 then
    if let some hlt ← tryProveProp (← mkAppM ``LT.lt #[xE, mkIntLit (2 ^ 63)]) then
      let p ← mkAppM ``toSigned_w64_of_lt #[hlt]
      return some (xE, p)
  return none

private def pow2Log? (n : Int) : Option Nat :=
  if n <= 0 then none
  else
    let rec go (m acc fuel : Nat) : Option Nat :=
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        if m == 1 then some acc
        else if m % 2 == 0 then go (m / 2) (acc + 1) fuel'
        else none
    go n.toNat 0 65

/-- Lift any `VlEvalVal` to `(u, hasMod64 : HasMod64RV rv env mem term u)` with zero side conditions. -/
private def asHasMod64 (v : VlEvalVal) : MetaM (Expr × Expr) := do
  if let some m := v.mod64? then return m
  let p ← mkAppM ``hasMod64RV_of_eq #[v.prf]
  return (v.val, p)

/-- Wrap an `(u, prfMod : evalIntRV ... = some (u % 2^64))` result lazily (no arithmetic calls). -/
private def finishMod64 (u prfMod : Expr) : MetaM VlEvalVal := do
  let hm ← mkAppM ``hasMod64RV_of_mod #[prfMod]
  return { val := ← valOfEvalPrf prfMod, prf := prfMod, mod64? := some (u, hm) }

/-- Materialize `evalIntRV ... = some u` from `some (u % 2^64)` on demand when `0 ≤ u < 2^64`. -/
private def ensureExact (v : VlEvalVal) : TacticM VlEvalVal := do
  match_expr v.val with
  | HMod.hMod _ _ _ _ uE mE =>
    if (← evalIntConst? mE) == some ((2 : Int) ^ 64) then
      if let some h0 ← tryProvePropHard (← mkAppM ``LE.le #[mkIntLit 0, uE]) then
        if let some h64 ← tryProvePropHard (← mkAppM ``LT.lt #[uE, mkIntLit ((2 : Int) ^ 64)]) then
          let p ← mkAppM ``evalIntRV_from_mod64 #[v.prf, h0, h64]
          let hm ← mkAppM ``hasMod64RV_of_eq #[p]
          return { val := uE, prf := p, mod64? := some (uE, hm) }
    return v
  | _ => return v

private def rewriteEvalRhs (prf eqPrf : Expr) : MetaM Expr := do
  let someCon := mkApp (mkConst ``Option.some [0]) (mkConst ``Int)
  mkEqTrans prf (← mkCongrArg someCon eqPrf)

private def applyEqAlias (ctx : VlEvalEnv) (v : VlEvalVal) : TacticM VlEvalVal := do
  for (pat, rep, hsymm) in ctx.eqAliases do
    if v.val.getAppFn != pat.getAppFn then continue
    if let some heq ← tryProveEq v.val pat false then
      let prf' ← rewriteEvalRhs v.prf (← mkEqTrans heq hsymm)
      return { val := rep, prf := prf' }
  return v

private def isStrideParamOff (off : Nat) : Bool :=
  off == 40 || off == 48 || off == 56 || off == 96 || off == 104 || off == 128 || off == 136 || off == 160

private partial def evalNode (ctx : VlEvalEnv) (term : Expr) : VlEvalM VlEvalVal := do
  if let some r := (← get).get? term then
    return r
  if let some (sv, sp) := ctx.seedMap.get? term then
    let r : VlEvalVal := { val := sv, prf := sp }
    modify (·.insert term r)
    return r
  let termStep ← do
    match_expr term with
    | SymTerm.const _ => pure term
    | SymTerm.var _ => pure term
    | SymTerm.app1 _ _ => pure term
    | SymTerm.app2 _ _ _ => pure term
    | SymTerm.app3 _ _ _ _ => pure term
    | _ =>
      if term.getAppFn.isConst then
        if let some u ← unfoldDefinition? term then pure u
        else whnf term
      else whnf term
  let res0 ← evalBody ctx termStep
  let res ←
    if term == termStep then pure res0
    else do
      let hab ← mkExpectedTypeHint (← mkEqRefl term) (← mkEq term termStep)
      let prf' ← mkAppM ``evalIntRV_symTerm_eq #[hab, res0.prf]
      let mod64'? ← match res0.mod64? with
        | none => pure none
        | some (u, hm) => pure (some (u, ← mkAppM ``hasMod64RV_symTerm_eq #[hab, hm]))
      pure { val := res0.val, prf := prf', mod64? := mod64'? }
  modify (·.insert term res)
  return res

where
  evalBody (ctx : VlEvalEnv) (e : Expr) : VlEvalM VlEvalVal := do
    match_expr e with
    | SymTerm.const zE =>
      let p ← mkAppM ``evalIntRV_const #[ctx.rv, ctx.env, ctx.mem, zE]
      return { val := zE, prf := p }
    | SymTerm.var vE =>
      let vW ← whnf vE
      match_expr vW with
      | Var.tid =>
        let some (he, _, _, _) := ctx.envAgrees | throwError "vl_eval_rv: no EnvAgrees for tid"
        let p ← mkAppOptM ``evalIntRV_env_tid
          #[none, none, none, none, none, none, some ctx.rv, none, none, none, some ctx.env, some ctx.mem, some he]
        return { val := ← valOfEvalPrf p, prf := p }
      | Var.sreg srE =>
        let some (he, _, _, _) := ctx.envAgrees | throwError "vl_eval_rv: no EnvAgrees for sreg {srE}"
        let srW ← whnf srE
        let lem :=
          if srW.isConstOf ``SReg.ctaidX then ``evalIntRV_env_ctaidX
          else if srW.isConstOf ``SReg.ctaidY then ``evalIntRV_env_ctaidY
          else if srW.isConstOf ``SReg.ctaidZ then ``evalIntRV_env_ctaidZ
          else `unknown
        if lem == `unknown then throwError "vl_eval_rv: unsupported sreg {srW}"
        let p ← mkAppOptM lem
          #[none, none, none, none, none, none, some ctx.rv, none, none, none, some ctx.env, some ctx.mem, some he]
        return { val := ← valOfEvalPrf p, prf := p }
      | Var.param offE _ =>
        let some off ← evalNatConst? offE | throwError "vl_eval_rv: non-const param offset {offE}"
        let some pfE := ctx.preFacts | throwError "vl_eval_rv: no PreFactsVL for param {off}"
        let some hload ← mkParamLoadPrf pfE off | throwError "vl_eval_rv: unsupported param offset {off}"
        let p ← do
          if let some (he, _, _, _) := ctx.envAgrees then
            mkAppOptM ``evalIntRV_env_param
              #[none, none, none, none, none, none, some ctx.rv, none, none, none, some ctx.env, some he, some ctx.mem, none, none, none, some hload]
          else if let some (_, _) := ctx.atIdx then
            let idxList ← do
              let eW ← withTransparency .reducible (whnf ctx.env)
              match_expr eW with
              | atIndices _ _ l => pure l
              | _ => throwError "vl_eval_rv: env is not atIndices: {eW}"
            mkAppOptM ``evalIntRV_param_atIndices
              #[none, none, none, none, none, none, some ctx.rv, none, some ctx.mem, some idxList, none, none, none, some hload]
          else throwError "vl_eval_rv: no envAgrees or atIndices for param {off}"
        let val ← valOfEvalPrf p
        if isStrideParamOff off then
          let hm ← mkAppM ``hasMod64RV_of_signed #[p]
          let sv ← mkAppM ``signedBits #[mkConst ``Width.w64, val]
          return { val := val, prf := p, mod64? := some (sv, hm) }
        else if off == 0 || off == 20 || off == 88 then
          let eqNm := if off == 0 then ``PreFactsVL.hB_eq else if off == 20 then ``PreFactsVL.hDv_eq else ``PreFactsVL.hH_eq
          let heq ← mkAppM eqNm #[pfE]
          let p' ← rewriteEvalRhs p heq
          return { val := ← valOfEvalPrf p', prf := p' }
        else
          return { val := val, prf := p }
      | Var.outIndex kE =>
        let some k ← evalNatConst? kE | throwError "vl_eval_rv: non-const outIndex {kE}"
        let some (LE, idxs) := ctx.atIdx | throwError "vl_eval_rv: no atIndices for outIndex {k}"
        if h : k < idxs.size then
          let vE := idxs[k]
          let idxList ← do
            let eW ← withTransparency .reducible (whnf ctx.env)
            match_expr eW with
            | atIndices _ _ l => pure l
            | _ => throwError "vl_eval_rv: env is not atIndices: {eW}"
          let hk ← mkEqRefl (← mkAppM ``Option.some #[vE])
          let p ← mkAppOptM ``evalIntRV_outIndex
            #[none, none, none, none, none, none, some ctx.rv, some LE, some ctx.mem, some idxList, some kE, some vE, some hk]
          return { val := vE, prf := p }
        else throwError "vl_eval_rv: outIndex {k} out of range {idxs.size}"
      | Var.iter dE =>
        let some 0 ← evalNatConst? dE | throwError "vl_eval_rv: unsupported iter depth {dE}"
        let some (iv, ip) := ctx.iter0 | throwError "vl_eval_rv: no iter 0 in context"
        return { val := iv, prf := ip }
      | Var.sharedLoad sE pE _ =>
        let some s ← evalNatConst? sE | throwError "vl_eval_rv: non-const sharedLoad site {sE}"
        let some p ← evalNatConst? pE | throwError "vl_eval_rv: non-const sharedLoad part {pE}"
        let some (he, _, _, _) := ctx.envAgrees | throwError "vl_eval_rv: no EnvAgrees for sharedLoad {s}/{p}"
        for (ss, sp, sv, hsh) in ctx.sharedLoads do
          if ss == s && sp == p then
            let prf ← mkAppM ``evalIntRV_env_sharedLoad_M #[ctx.mem, he, hsh]
            return { val := sv, prf := prf }
        throwError "vl_eval_rv: no matching sharedLoad {s}/{p} in context"
      | Var.ctaTrips sE =>
        let some s ← evalNatConst? sE | throwError "vl_eval_rv: non-const ctaTrips site {sE}"
        let some (he, _, _, _) := ctx.envAgrees | throwError "vl_eval_rv: no EnvAgrees for ctaTrips {s}"
        for (ss, sv, htr) in ctx.ctaTrips do
          if ss == s then
            let prf ← mkAppM ``evalIntRV_env_ctaTrips_M #[ctx.mem, he, htr]
            return { val := sv, prf := prf }
        throwError "vl_eval_rv: no matching ctaTrips {s} in context"
      | _ => throwError "vl_eval_rv: unsupported var {vW}"
    | SymTerm.app1 fn a =>
      let fnW ← whnf fn
      match_expr fnW with
      | Fn1.pnot =>
        let ra ← evalNode ctx a
        if let some 0 ← evalIntConst? ra.val then
          let p ← mkAppM ``evalIntRV_pnot_zero #[ra.prf]
          return { val := mkIntLit 1, prf := p }
        else if let some 1 ← evalIntConst? ra.val then
          let p ← mkAppM ``evalIntRV_pnot_one #[ra.prf]
          return { val := mkIntLit 0, prf := p }
        else
          if let some heq0 ← tryProveEq ra.val (mkIntLit 0) then
            let pa' ← rewriteEvalRhs ra.prf heq0
            let p ← mkAppM ``evalIntRV_pnot_zero #[pa']
            return { val := mkIntLit 1, prf := p }
          else if let some heq1 ← tryProveEq ra.val (mkIntLit 1) then
            let pa' ← rewriteEvalRhs ra.prf heq1
            let p ← mkAppM ``evalIntRV_pnot_one #[pa']
            return { val := mkIntLit 0, prf := p }
          else throwError "vl_eval_rv: pnot on non-0/1 value {ra.val}"
      | Fn1.cvt s1 w1 ds w2 _ =>
        let ra ← evalNode ctx a
        let s1W ← whnf s1; let w1W ← whnf w1; let dsW ← whnf ds; let w2W ← whnf w2
        if s1W.isConstOf ``Bool.true && w1W.isConstOf ``Width.w32 && w2W.isConstOf ``Width.w64 then
          let h0 ← provePropOrThrow "cvt s32->64 ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, ra.val])
          let hlt ← provePropOrThrow "cvt s32->64 < 2^31" (← mkAppM ``LT.lt #[ra.val, mkIntLit (2 ^ 31)])
          let p ← mkAppOptM ``evalIntRV_cvt_s32_64
            #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
              some dsW, some a, some ra.val, some ra.prf, some h0, some hlt]
          return { val := ra.val, prf := p }
        else if s1W.isConstOf ``Bool.false && w1W.isConstOf ``Width.w64 && w2W.isConstOf ``Width.w32 then
          let ra ← ensureExact ra
          let h0 ← provePropOrThrow "cvt u64->u32 ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, ra.val])
          let hlt ← provePropOrThrow "cvt u64->u32 < 2^32" (← mkAppM ``LT.lt #[ra.val, mkIntLit (2 ^ 32)])
          let p ← mkAppM ``evalIntRV_cvt_u64_u32 #[ra.prf, h0, hlt]
          return { val := ra.val, prf := p }
        else throwError "vl_eval_rv: unsupported cvt {fnW}"
      | Fn1.cvtData _ _ _ _ _ _ =>
        let ra ← evalNode ctx a
        let h0 ← provePropOrThrow "cvtData s32->s64 ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, ra.val])
        let hlt ← provePropOrThrow "cvtData s32->s64 < 2^31" (← mkAppM ``LT.lt #[ra.val, mkIntLit (2 ^ 31)])
        let p ← mkAppM ``evalIntRV_cvtData_s32_s64 #[ra.prf, h0, hlt]
        return { val := ra.val, prf := p }
      | Fn1.initCell wE =>
        let wW ← whnf wE
        if !wW.isConstOf ``Width.w32 then throwError "vl_eval_rv: unsupported initCell width {wW}"
        let ra ← ensureExact (← evalNode ctx a)
        for (ptrE, valE, hload) in ctx.memLoads do
          if let some heq ← tryProveEq ra.val ptrE then
            let pa' ← rewriteEvalRhs ra.prf heq
            let h0 ← provePropOrThrow "initCell addr ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, ptrE])
            let p ← mkAppM ``evalIntRV_initCell #[pa', h0, hload]
            return { val := valE, prf := p }
        throwError "vl_eval_rv: no matching MemRead.load for initCell addr {ra.val}"
      | Fn1.specElem nameE _ =>
        let some nm ← evalStrLit? nameE | throwError "vl_eval_rv: non-lit specElem name {nameE}"
        let aW ← whnf a
        match_expr aW with
        | SymTerm.const _ =>
          for (sn, sv, sp) in ctx.spec0 do
            if sn == nm then
              let p ← mkAppM ``evalIntRV_specElem_0 #[sp]
              return { val := sv, prf := p }
          throwError "vl_eval_rv: no spec0 for {nm}"
        | SymTerm.app2 fn2 x _ =>
          if (← whnf fn2).isConstOf ``Fn2.idxCons then
            let rx ← ensureExact (← evalNode ctx x)
            for (sn, idxE, sv, sp) in ctx.spec1 do
              if sn == nm then
                if let some heq ← tryProveEq rx.val idxE then
                  let px' ← rewriteEvalRhs rx.prf heq
                  let envW ← withTransparency .reducible (whnf ctx.env)
                  if envW.isAppOf ``threadEnv then
                    let p ← mkAppM ``evalIntRV_specElem_1_threadEnv #[px', sp]
                    return { val := sv, prf := p }
                  else if envW.isAppOf ``atIndices then
                    let p ← mkAppM ``evalIntRV_specElem_1_atIndices #[px', sp]
                    return { val := sv, prf := p }
            throwError "vl_eval_rv: no matching spec1 for {nm} at {rx.val}"
          else throwError "vl_eval_rv: unsupported specElem {nm} arg {aW}"
        | _ => throwError "vl_eval_rv: unsupported specElem {nm} arg {aW}"
      | Fn1.cover sitesE =>
        let aW ← whnf a
        match_expr aW with
        | SymTerm.app2 fn1 x1 rest1 =>
          if (← whnf fn1).isConstOf ``Fn2.idxCons then
            let r1W ← whnf rest1
            match_expr r1W with
            | SymTerm.app2 fn2 x2 _ =>
              if (← whnf fn2).isConstOf ``Fn2.idxCons then
                let rx1 ← ensureExact (← evalNode ctx x1)
                let rx2 ← ensureExact (← evalNode ctx x2)
                for (csites, va, vb, resE, hcov) in ctx.covers do
                  if ← isDefEq csites sitesE then
                    if let some h1 ← tryProveEq rx1.val va then
                      if let some h2 ← tryProveEq rx2.val vb then
                        let p1 ← rewriteEvalRhs rx1.prf h1
                        let p2 ← rewriteEvalRhs rx2.prf h2
                        let p ← mkAppM ``evalIntRV_cover_2 #[p1, p2, hcov]
                        return { val := resE, prf := p }
                throwError "vl_eval_rv: no matching cover {sitesE} at [{rx1.val}, {rx2.val}]"
              else throwError "vl_eval_rv: unsupported cover rest {r1W}"
            | _ => throwError "vl_eval_rv: unsupported cover rest {r1W}"
          else throwError "vl_eval_rv: unsupported cover arg {aW}"
        | _ => throwError "vl_eval_rv: unsupported cover arg {aW}"
      | _ => throwError "vl_eval_rv: unsupported app1 {fnW}"
    | SymTerm.app2 fn a b =>
      let fnW ← whnf fn
      match_expr fnW with
      | Fn2.pbin op =>
        let opW ← whnf op
        if opW.isConstOf ``PBin.and then
          let ra ← evalNode ctx a
          if let some 0 ← evalIntConst? ra.val then
            let p ← mkAppOptM ``Varlen.evalIntRV_pbin_and_left0
              #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem, some a, some b, some ra.prf]
            return { val := mkIntLit 0, prf := p }
          if let some 1 ← evalIntConst? ra.val then
            let rb ← evalNode ctx b
            if let some 0 ← evalIntConst? rb.val then
              let p ← mkAppOptM ``Varlen.evalIntRV_pbin_and_right0
                #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem, some a, some b, some rb.prf]
              return { val := mkIntLit 0, prf := p }
            else if let some 1 ← evalIntConst? rb.val then
              let p ← mkAppM ``evalIntRV_pbin_and_ones #[ra.prf, rb.prf]
              return { val := mkIntLit 1, prf := p }
            else throwError "vl_eval_rv: pbin.and rhs not 0/1: {rb.val}"
          throwError "vl_eval_rv: pbin.and lhs not 0/1: {ra.val}"
        else if opW.isConstOf ``PBin.or then
          let ra ← evalNode ctx a
          if let some 1 ← evalIntConst? ra.val then
            let p ← mkAppOptM ``evalIntRV_pbin_or_left1
              #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem, some a, some b, some ra.prf]
            return { val := mkIntLit 1, prf := p }
          if let some 0 ← evalIntConst? ra.val then
            let rb ← evalNode ctx b
            if let some 1 ← evalIntConst? rb.val then
              let p ← mkAppOptM ``evalIntRV_pbin_or_right
                #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem, some a, some b, some rb.prf]
              return { val := mkIntLit 1, prf := p }
            else if let some 0 ← evalIntConst? rb.val then
              let p ← mkAppM ``evalIntRV_pbin_or_both0 #[ra.prf, rb.prf]
              return { val := mkIntLit 0, prf := p }
            else throwError "vl_eval_rv: pbin.or rhs not 0/1: {rb.val}"
          throwError "vl_eval_rv: pbin.or lhs not 0/1: {ra.val}"
        else throwError "vl_eval_rv: unsupported pbin {opW}"
      | Fn2.cutValue sE _ =>
        let some s ← evalNatConst? sE | throwError "vl_eval_rv: non-const cutValue site {sE}"
        for (cs, ce, cv, cp) in ctx.cutSeeds do
          if cs == s then
            if ← isDefEq ce e then
              let hab ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e ce)
              let cp' ← mkAppM ``evalIntRV_symTerm_eq #[hab, cp]
              return { val := cv, prf := cp' }
        throwError "vl_eval_rv: unseeded cutValue {s}"
      | Fn2.setp cmpE ity =>
        let ra ← ensureExact (← evalNode ctx a)
        let rb ← ensureExact (← evalNode ctx b)
        let bas ← extractBasic ity
        let w ← extractWidth ity
        if (← whnf cmpE).isConstOf ``Cmp.eq && bas.isConstOf ``Basic.s && w.isConstOf ``Width.w64 then
          if let some 0 ← evalIntConst? rb.val then
            if let some h0 ← tryProveEq ra.val (mkIntLit 0) then
              let p ← mkAppM ``evalIntRV_setp_s64_eq_zero_true #[ra.prf, h0]
              return { val := mkIntLit 1, prf := p }
            if let some hne ← tryProveProp (← mkAppM ``Ne #[ra.val, mkIntLit 0]) then
              if let some h0 ← tryProveProp (← mkAppM ``LE.le #[mkIntLit 0, ra.val]) then
                if let some h64 ← tryProveProp (← mkAppM ``LT.lt #[ra.val, mkIntLit ((2 : Int) ^ 64)]) then
                  let p ← mkAppM ``evalIntRV_setp_s64_eq_zero_false #[ra.prf, h0, h64, hne]
                  return { val := mkIntLit 0, prf := p }
        if bas.isConstOf ``Basic.s then
          let (xS, hxEq?) ← match ← tryToSignedId w ra.val with
            | some (v, eqP) => pure (v, some eqP)
            | none => pure (← mkAppM ``toSigned #[w, ra.val], none)
          let (yS, hyEq?) ← match ← tryToSignedId w rb.val with
            | some (v, eqP) => pure (v, some eqP)
            | none => pure (← mkAppM ``toSigned #[w, rb.val], none)
          let some (resB, hcmp) ← decideCmp cmpE xS yS
            | throwError "vl_eval_rv: cannot decide setp {cmpE} {xS} {yS}"
          let hcmpFull ← do
            let mut cur := hcmp
            if let some hx := hxEq? then
              let eq1 ← withLocalDeclD `z (mkConst ``Int) fun z => do
                let lam ← mkLambdaFVars #[z] (← mkAppM ``Cmp.eval #[cmpE, z, yS])
                mkCongrArg lam hx
              cur ← mkEqTrans eq1 cur
            if let some hy := hyEq? then
              let tsA ← mkAppM ``toSigned #[w, ra.val]
              let eq2 ← withLocalDeclD `z (mkConst ``Int) fun z => do
                let lam ← mkLambdaFVars #[z] (← mkAppM ``Cmp.eval #[cmpE, tsA, z])
                mkCongrArg lam hy
              cur ← mkEqTrans eq2 cur
            pure cur
          let lem :=
            if w.isConstOf ``Width.w32 then (if resB then ``evalIntRV_setp_s32_true else ``evalIntRV_setp_s32_false)
            else (if resB then ``evalIntRV_setp_s64_true else ``evalIntRV_setp_s64_false)
          let p ← mkAppM lem #[ra.prf, rb.prf, hcmpFull]
          return { val := mkIntLit (if resB then 1 else 0), prf := p }
        else
          let some (resB, hcmp) ← decideCmp cmpE ra.val rb.val
            | throwError "vl_eval_rv: cannot decide unsigned setp {cmpE} {ra.val} {rb.val}"
          let lem :=
            if w.isConstOf ``Width.w32 then (if resB then ``evalIntRV_setp_u32_true else ``evalIntRV_setp_u32_false)
            else (if resB then ``evalIntRV_setp_u64_true else ``evalIntRV_setp_u64_false)
          let p ← mkAppM lem #[ra.prf, rb.prf, hcmp]
          return { val := mkIntLit (if resB then 1 else 0), prf := p }
      | Fn2.zcmp cmpE =>
        let ra ← ensureExact (← evalNode ctx a)
        let rb ← ensureExact (← evalNode ctx b)
        let some (resB, hcmp) ← decideCmp cmpE ra.val rb.val
          | throwError "vl_eval_rv: cannot decide zcmp {cmpE} {ra.val} {rb.val}"
        let lem := if resB then ``evalIntRV_zcmp_true else ``evalIntRV_zcmp_false
        let p ← mkAppM lem #[ra.prf, rb.prf, hcmp]
        return { val := mkIntLit (if resB then 1 else 0), prf := p }
      | Fn2.zbin op ty =>
        let ra ← ensureExact (← evalNode ctx a)
        let rb ← ensureExact (← evalNode ctx b)
        let opW ← whnf op
        let tyW ← whnf ty
        if opW.isConstOf ``ZBin.add then
          if tyW.isConstOf ``ZTy.nat then
            let h0a ← provePropOrThrow "zbin.add.nat lhs ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, ra.val])
            let h0b ← provePropOrThrow "zbin.add.nat rhs ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, rb.val])
            let p ← mkAppM ``evalIntRV_zbin_add_nat #[ra.prf, rb.prf, h0a, h0b]
            return { val := ← valOfEvalPrf p, prf := p }
          else
            let p ← mkAppM ``evalIntRV_zbin_add #[ra.prf, rb.prf]
            return { val := ← valOfEvalPrf p, prf := p }
        else if opW.isConstOf ``ZBin.sub then
          let p ← mkAppM ``evalIntRV_zbin_sub #[ra.prf, rb.prf]
          return { val := ← valOfEvalPrf p, prf := p }
        else if opW.isConstOf ``ZBin.mul then
          let p ← mkAppM ``evalIntRV_zbin_mul #[ra.prf, rb.prf]
          return { val := ← valOfEvalPrf p, prf := p }
        else if opW.isConstOf ``ZBin.ediv then
          let p ← mkAppM ``evalIntRV_zbin_ediv #[ra.prf, rb.prf]
          return ← applyEqAlias ctx { val := ← valOfEvalPrf p, prf := p }
        else if opW.isConstOf ``ZBin.emod then
          let p ← mkAppM ``evalIntRV_zbin_emod #[ra.prf, rb.prf]
          return ← applyEqAlias ctx { val := ← valOfEvalPrf p, prf := p }
        else if opW.isConstOf ``ZBin.max then
          let p ← mkAppM ``evalIntRV_zbin_max_int #[ra.prf, rb.prf]
          return { val := ← valOfEvalPrf p, prf := p }
        else if opW.isConstOf ``ZBin.pow then
          let h0a ← provePropOrThrow "zbin.pow lhs ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, ra.val])
          let h0b ← provePropOrThrow "zbin.pow rhs ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, rb.val])
          let p ← mkAppM ``evalIntRV_zbin_pow_nat #[ra.prf, rb.prf, h0a, h0b]
          return { val := ← valOfEvalPrf p, prf := p }
        else throwError "vl_eval_rv: unsupported zbin {opW}"
      | Fn2.mulWide _ =>
        let ra ← evalNode ctx a
        let rb ← evalNode ctx b
        let prod ← mkAppM ``HMul.hMul #[ra.val, rb.val]
        let h31a ← provePropOrThrow "mulWide lhs < 2^31" (← mkAppM ``LT.lt #[ra.val, mkIntLit (2 ^ 31)])
        let h31b ← provePropOrThrow "mulWide rhs < 2^31" (← mkAppM ``LT.lt #[rb.val, mkIntLit (2 ^ 31)])
        let h0p ← provePropOrThrow "mulWide prod ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, prod])
        let h64p ← provePropOrThrow "mulWide prod < 2^64" (← mkAppM ``LT.lt #[prod, mkIntLit ((2 : Int) ^ 64)])
        let p ← mkAppM ``evalIntRV_mulWide_s32_exact #[ra.prf, rb.prf, h31a, h31b, h0p, h64p]
        return { val := prod, prf := p }
      | Fn2.shl ity =>
        let ra ← evalNode ctx a
        let rb ← evalNode ctx b
        let bas ← extractBasic ity
        let w ← extractWidth ity
        let some kv ← evalIntConst? rb.val | throwError "vl_eval_rv: non-const shl {rb.val}"
        let kNat := kv.toNat
        let kE := mkNatLit kNat
        if w.isConstOf ``Width.w32 then
          let hk ← mkDecideProof (← mkAppM ``LE.le #[kE, mkNatLit 32])
          let prod ← mkAppM ``HMul.hMul #[ra.val, ← mkAppM ``HPow.hPow #[mkIntLit 2, kE]]
          let h0 ← provePropOrThrow "shl32 ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, prod])
          let h32 ← provePropOrThrow "shl32 < 2^32" (← mkAppM ``LT.lt #[prod, mkIntLit (2 ^ 32)])
          let p ← mkAppOptM ``evalIntRV_shl32_exact
            #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
              some bas, some a, some b, some ra.val, some kE, some ra.prf, some rb.prf, some hk, some h0, some h32]
          return { val := ← valOfEvalPrf p, prf := p }
        else
          let hk ← mkDecideProof (← mkAppM ``LE.le #[kE, mkNatLit 64])
          let (ua, pa) ← asHasMod64 ra
          let prod ← mkAppM ``HMul.hMul #[ua, ← mkAppM ``HPow.hPow #[mkIntLit 2, kE]]
          let pm ← mkAppOptM ``evalIntRV_shl64_of_hasMod64
            #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
              some bas, some a, some b, some ua, some kE, some pa, some rb.prf, some hk]
          if kNat == 0 then
            let h1 ← mkAppM ``mul_one #[ua]
            let pm' ← mkAppM ``evalIntRV_mod64_congr #[pm, h1]
            let ra' ← ensureExact { val := ← valOfEvalPrf pm', prf := pm' }
            return ra'
          return ← finishMod64 prod pm
      | Fn2.shr ity =>
        let ra ← evalNode ctx a
        let rb ← evalNode ctx b
        let bas ← extractBasic ity
        let w ← extractWidth ity
        let some kv ← evalIntConst? rb.val | throwError "vl_eval_rv: non-const shr {rb.val}"
        let kNat := kv.toNat
        let kE := mkNatLit kNat
        if w.isConstOf ``Width.w32 then
          let hk ← mkDecideProof (← mkAppM ``LE.le #[kE, mkNatLit 32])
          let h0 ← provePropOrThrow "shr32 ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, ra.val])
          let p ← if bas.isConstOf ``Basic.s then
            let h31 ← provePropOrThrow "shr s32 < 2^31" (← mkAppM ``LT.lt #[ra.val, mkIntLit (2 ^ 31)])
            mkAppOptM ``evalIntRV_shr_s32_of_lt
              #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
                some a, some b, some ra.val, some kE, some ra.prf, some rb.prf, some hk, some h0, some h31]
          else
            let h32 ← provePropOrThrow "shr u32 < 2^32" (← mkAppM ``LT.lt #[ra.val, mkIntLit (2 ^ 32)])
            mkAppOptM ``evalIntRV_shr_u32
              #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
                some a, some b, some ra.val, some kE, some ra.prf, some rb.prf, some hk, some h0, some h32]
          let v ← valOfEvalPrf p
          if let some heq0 ← tryProveEq v (mkIntLit 0) then
            return { val := mkIntLit 0, prf := ← rewriteEvalRhs p heq0 }
          return { val := v, prf := p }
        else
          let ra ← ensureExact ra
          let hk ← mkDecideProof (← mkAppM ``LE.le #[kE, mkNatLit 64])
          let h0 ← provePropOrThrow "shr u64 ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, ra.val])
          let h64 ← provePropOrThrow "shr u64 < 2^64" (← mkAppM ``LT.lt #[ra.val, mkIntLit ((2 : Int) ^ 64)])
          let p ← mkAppOptM ``evalIntRV_shr_u64
            #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
              some a, some b, some ra.val, some kE, some ra.prf, some rb.prf, some hk, some h0, some h64]
          let mut res : VlEvalVal := { val := ← valOfEvalPrf p, prf := p }
          match_expr ra.val with
          | HMul.hMul _ _ _ _ yE cE =>
            if (← evalIntConst? cE) == some ((2 : Int) ^ kNat) then
              if let some heq ← tryProveEq res.val yE false then
                res := { val := yE, prf := ← rewriteEvalRhs res.prf heq }
          | _ => pure ()
          return ← applyEqAlias ctx res
      | Fn2.ibin op ity =>
        let ra ← evalNode ctx a
        let rb ← evalNode ctx b
        let opW ← whnf op
        let bas ← extractBasic ity
        let w ← extractWidth ity
        if w.isConstOf ``Width.w32 then
          let ra ← ensureExact ra; let rb ← ensureExact rb
          if opW.isConstOf ``IBin.add then
            let sum ← mkAppM ``HAdd.hAdd #[ra.val, rb.val]
            if let some h0 ← tryProveProp (← mkAppM ``LE.le #[mkIntLit 0, sum]) then
              if let some h32 ← tryProveProp (← mkAppM ``LT.lt #[sum, mkIntLit (2 ^ 32)]) then
                let p ← mkAppOptM ``evalIntRV_add32_exact
                  #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
                    some bas, some a, some b, some ra.val, some rb.val, some ra.prf, some rb.prf, some h0, some h32]
                if (← evalIntConst? rb.val) == some 0 then
                  if let some heq ← tryProveEq sum ra.val then
                    return { val := ra.val, prf := ← rewriteEvalRhs p heq }
                return { val := sum, prf := p }
            let p ← mkAppOptM ``evalIntRV_add32
              #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
                some bas, some a, some b, some ra.val, some rb.val, some ra.prf, some rb.prf]
            let v ← valOfEvalPrf p
            let sub32 ← mkAppM ``HSub.hSub #[sum, mkIntLit (2 ^ 32)]
            if let some heq ← tryProveEq v sub32 then
              return { val := sub32, prf := ← rewriteEvalRhs p heq }
            return { val := v, prf := p }
          else if opW.isConstOf ``IBin.sub then
            let diff ← mkAppM ``HSub.hSub #[ra.val, rb.val]
            if let some h0 ← tryProveProp (← mkAppM ``LE.le #[mkIntLit 0, diff]) then
              if let some h32 ← tryProveProp (← mkAppM ``LT.lt #[diff, mkIntLit (2 ^ 32)]) then
                let p ← mkAppOptM ``evalIntRV_sub32_exact
                  #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
                    some bas, some a, some b, some ra.val, some rb.val, some ra.prf, some rb.prf, some h0, some h32]
                -- Simplify `x - x / 2^k * 2^k` to `x % (2^k)` (emitted by `tid - (tid & ~15)` / `~31`).
                match_expr rb.val with
                | HMul.hMul _ _ _ _ qE mE =>
                  match_expr qE with
                  | HDiv.hDiv _ _ _ _ xE mE' =>
                    if mE == mE' then
                      if let some mv ← evalIntConst? mE then
                        let modE ← mkAppM ``HMod.hMod #[xE, mkIntLit mv]
                        if let some heq ← tryProveEq diff modE then
                          return { val := modE, prf := ← rewriteEvalRhs p heq }
                  | _ => pure ()
                | _ => pure ()
                return ← applyEqAlias ctx { val := diff, prf := p }
            let p ← mkAppOptM ``evalIntRV_sub32
              #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
                some bas, some a, some b, some ra.val, some rb.val, some ra.prf, some rb.prf]
            return { val := ← valOfEvalPrf p, prf := p }
          else if opW.isConstOf ``IBin.mulLo then
            let prod ← mkAppM ``HMul.hMul #[ra.val, rb.val]
            if let some h0 ← tryProveProp (← mkAppM ``LE.le #[mkIntLit 0, prod]) then
              if let some h32 ← tryProveProp (← mkAppM ``LT.lt #[prod, mkIntLit (2 ^ 32)]) then
                let p ← mkAppOptM ``evalIntRV_mulLo32_exact
                  #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
                    some bas, some a, some b, some ra.val, some rb.val, some ra.prf, some rb.prf, some h0, some h32]
                return { val := prod, prf := p }
            let p ← mkAppOptM ``evalIntRV_mulLo32
              #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
                some bas, some a, some b, some ra.val, some rb.val, some ra.prf, some rb.prf]
            return { val := ← valOfEvalPrf p, prf := p }
          else if opW.isConstOf ``IBin.and then
            let some mv ← evalIntConst? rb.val | throwError "vl_eval_rv: non-const and32 mask {rb.val}"
            let h0 ← provePropOrThrow "and32 ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, ra.val])
            let h32 ← provePropOrThrow "and32 < 2^32" (← mkAppM ``LT.lt #[ra.val, mkIntLit (2 ^ 32)])
            if let some k := pow2Log? (mv + 1) then
              let kE := mkNatLit k
              let hk ← mkDecideProof (← mkAppM ``LE.le #[kE, mkNatLit 32])
              let p ← mkAppOptM ``evalIntRV_and32_mask_lo
                #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
                  some bas, some a, some b, some ra.val, some kE, some ra.prf, some rb.prf, some hk, some h0, some h32]
              return { val := ← valOfEvalPrf p, prf := p }
            else if let some k := pow2Log? ((2 : Int) ^ 32 - mv) then
              let kE := mkNatLit k
              let hk ← mkDecideProof (← mkAppM ``LE.le #[kE, mkNatLit 32])
              let p ← mkAppOptM ``evalIntRV_and32_mask_hi
                #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
                  some bas, some a, some b, some ra.val, some kE, some ra.prf, some rb.prf, some hk, some h0, some h32]
              return { val := ← valOfEvalPrf p, prf := p }
            else throwError "vl_eval_rv: unsupported and32 mask {mv}"
          else throwError "vl_eval_rv: unsupported ibin32 {opW}"
        else -- w64
          if opW.isConstOf ``IBin.add then
            let (ua, pa) ← asHasMod64 ra
            let (ub, pb) ← asHasMod64 rb
            let sum ← mkAppM ``HAdd.hAdd #[ua, ub]
            let pm ← mkAppOptM ``evalIntRV_add64_of_hasMod64
              #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
                some bas, some a, some b, some ua, some ub, some pa, some pb]
            return ← finishMod64 sum pm
          else if opW.isConstOf ``IBin.sub then
            let (ua, pa) ← asHasMod64 ra
            let (ub, pb) ← asHasMod64 rb
            let diff ← mkAppM ``HSub.hSub #[ua, ub]
            let pm ← mkAppOptM ``evalIntRV_sub64_of_hasMod64
              #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
                some bas, some a, some b, some ua, some ub, some pa, some pb]
            return ← finishMod64 diff pm
          else if opW.isConstOf ``IBin.mulLo then
            let (ua, pa) ← asHasMod64 ra
            let (ub, pb) ← asHasMod64 rb
            let prod ← mkAppM ``HMul.hMul #[ua, ub]
            let pm ← mkAppOptM ``evalIntRV_mulLo64_of_hasMod64
              #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
                some bas, some a, some b, some ua, some ub, some pa, some pb]
            return ← finishMod64 prod pm
          else if opW.isConstOf ``IBin.div then
            let ra ← ensureExact ra; let rb ← ensureExact rb
            let h0a ← provePropOrThrow "div64 lhs ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, ra.val])
            let h0b ← provePropOrThrow "div64 rhs > 0" (← mkAppM ``LT.lt #[mkIntLit 0, rb.val])
            if bas.isConstOf ``Basic.s then
              let h63a ← provePropOrThrow "div s64 lhs < 2^63" (← mkAppM ``LT.lt #[ra.val, mkIntLit ((2 : Int) ^ 63)])
              let h63b ← provePropOrThrow "div s64 rhs < 2^63" (← mkAppM ``LT.lt #[rb.val, mkIntLit ((2 : Int) ^ 63)])
              let p ← mkAppM ``evalIntRV_div_s64 #[ra.prf, rb.prf, h0a, h63a, h0b, h63b]
              return ← applyEqAlias ctx { val := ← valOfEvalPrf p, prf := p }
            else
              let h64a ← provePropOrThrow "div u64 lhs < 2^64" (← mkAppM ``LT.lt #[ra.val, mkIntLit ((2 : Int) ^ 64)])
              let p ← mkAppM ``evalIntRV_div_u64 #[ra.prf, rb.prf, h0a, h64a, h0b]
              return ← applyEqAlias ctx { val := ← valOfEvalPrf p, prf := p }
          else if opW.isConstOf ``IBin.rem then
            let ra ← ensureExact ra; let rb ← ensureExact rb
            let h0a ← provePropOrThrow "rem64 lhs ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, ra.val])
            let h0b ← provePropOrThrow "rem64 rhs > 0" (← mkAppM ``LT.lt #[mkIntLit 0, rb.val])
            if bas.isConstOf ``Basic.s then
              let h63a ← provePropOrThrow "rem s64 lhs < 2^63" (← mkAppM ``LT.lt #[ra.val, mkIntLit ((2 : Int) ^ 63)])
              let h63b ← provePropOrThrow "rem s64 rhs < 2^63" (← mkAppM ``LT.lt #[rb.val, mkIntLit ((2 : Int) ^ 63)])
              let p ← mkAppM ``evalIntRV_rem_s64 #[ra.prf, rb.prf, h0a, h63a, h0b, h63b]
              return ← applyEqAlias ctx { val := ← valOfEvalPrf p, prf := p }
            else
              let h64b ← provePropOrThrow "rem u64 rhs < 2^64" (← mkAppM ``LT.lt #[rb.val, mkIntLit ((2 : Int) ^ 64)])
              let p ← mkAppM ``evalIntRV_rem_u64 #[ra.prf, rb.prf, h0a, h0b, h64b]
              return ← applyEqAlias ctx { val := ← valOfEvalPrf p, prf := p }
          else if opW.isConstOf ``IBin.and then
            let ra ← ensureExact ra; let rb ← ensureExact rb
            let some mv ← evalIntConst? rb.val | throwError "vl_eval_rv: non-const and64 mask {rb.val}"
            let some k := pow2Log? (mv + 1) | throwError "vl_eval_rv: unsupported and64 mask {mv}"
            let kE := mkNatLit k
            let hk ← mkDecideProof (← mkAppM ``LE.le #[kE, mkNatLit 64])
            let h0 ← provePropOrThrow "and64 ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, ra.val])
            let h64 ← provePropOrThrow "and64 < 2^64" (← mkAppM ``LT.lt #[ra.val, mkIntLit ((2 : Int) ^ 64)])
            let p ← mkAppOptM ``evalIntRV_and64_mask_lo
              #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
                some bas, some a, some b, some ra.val, some kE, some ra.prf, some rb.prf, some hk, some h0, some h64]
            let powE ← mkAppM ``HPow.hPow #[mkIntLit 2, kE]
            if let some hlt ← tryProveProp (← mkAppM ``LT.lt #[ra.val, powE]) then
              let heq ← mkAppM ``Int.emod_eq_of_lt #[h0, hlt]
              return { val := ra.val, prf := ← rewriteEvalRhs p heq }
            return { val := ← valOfEvalPrf p, prf := p }
          else if opW.isConstOf ``IBin.or then
            let ra ← ensureExact ra; let rb ← ensureExact rb
            if let some 0 ← evalIntConst? ra.val then
              let h0 ← provePropOrThrow "or64 rhs ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, rb.val])
              let h64 ← provePropOrThrow "or64 rhs < 2^64" (← mkAppM ``LT.lt #[rb.val, mkIntLit ((2 : Int) ^ 64)])
              let p ← mkAppOptM ``evalIntRV_or64_zero_left
                #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
                  some bas, some a, some b, some rb.val, some ra.prf, some rb.prf, some h0, some h64]
              return { val := rb.val, prf := p }
            else if let some 0 ← evalIntConst? rb.val then
              let h0 ← provePropOrThrow "or64 lhs ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, ra.val])
              let h64 ← provePropOrThrow "or64 lhs < 2^64" (← mkAppM ``LT.lt #[ra.val, mkIntLit ((2 : Int) ^ 64)])
              let p ← mkAppOptM ``evalIntRV_or64_zero_right
                #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
                  some bas, some a, some b, some ra.val, some ra.prf, some rb.prf, some h0, some h64]
              return { val := ra.val, prf := p }
            else
              let h0a ← provePropOrThrow "or64 lhs ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, ra.val])
              let h0b ← provePropOrThrow "or64 rhs ≥ 0" (← mkAppM ``LE.le #[mkIntLit 0, rb.val])
              let h64b ← provePropOrThrow "or64 rhs < 2^64" (← mkAppM ``LT.lt #[rb.val, mkIntLit ((2 : Int) ^ 64)])
              let sum ← mkAppM ``HAdd.hAdd #[ra.val, rb.val]
              let hsum ← provePropOrThrow "or64 sum < 2^64" (← mkAppM ``LT.lt #[sum, mkIntLit ((2 : Int) ^ 64)])
              for k in [4, 5] do
                let kE := mkNatLit k
                let powE := mkIntLit ((2 : Int) ^ k)
                if let some hxk ← tryProveProp (← mkAppM ``LT.lt #[ra.val, powE]) then
                  if let some hdvd ← tryProveProp (← mkAppM ``Dvd.dvd #[powE, rb.val]) then
                    let p ← mkAppOptM ``evalIntRV_or64_disjoint
                      #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
                        some bas, some a, some b, some ra.val, some rb.val, some kE,
                        some ra.prf, some rb.prf, some h0a, some hxk, some h0b, some h64b, some hdvd, some hsum]
                    return { val := sum, prf := p }
              throwError "vl_eval_rv: unsupported or64 {ra.val} | {rb.val}"
          else throwError "vl_eval_rv: unsupported ibin64 {opW}"
      | _ => throwError "vl_eval_rv: unsupported app2 {fnW}"
    | SymTerm.app3 fn c a b =>
      let fnW ← whnf fn
      if !fnW.isConstOf ``Fn3.selp then throwError "vl_eval_rv: unsupported app3 {fnW}"
      let rc ← evalNode ctx c
      if let some 1 ← evalIntConst? rc.val then
        let ra ← evalNode ctx a
        let p ← mkAppOptM ``evalIntRV_selp_true_int
          #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
            some c, some a, some b, some ra.val, some rc.prf, some ra.prf]
        return { val := ra.val, prf := p }
      else if let some 0 ← evalIntConst? rc.val then
        let rb ← evalNode ctx b
        let p ← mkAppOptM ``evalIntRV_selp_false_int
          #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
            some c, some a, some b, some rb.val, some rc.prf, some rb.prf]
        return { val := rb.val, prf := p }
      else if let some heq1 ← tryProveEq rc.val (mkIntLit 1) then
        let rc' ← rewriteEvalRhs rc.prf heq1
        let ra ← evalNode ctx a
        let p ← mkAppOptM ``evalIntRV_selp_true_int
          #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
            some c, some a, some b, some ra.val, some rc', some ra.prf]
        return { val := ra.val, prf := p }
      else if let some heq0 ← tryProveEq rc.val (mkIntLit 0) then
        let rc' ← rewriteEvalRhs rc.prf heq0
        let rb ← evalNode ctx b
        let p ← mkAppOptM ``evalIntRV_selp_false_int
          #[none, none, none, none, none, none, some ctx.rv, some ctx.env, some ctx.mem,
            some c, some a, some b, some rb.val, some rc', some rb.prf]
        return { val := rb.val, prf := p }
      else throwError "vl_eval_rv: selp cond not 0/1: {rc.val}"
    | _ => throwError "vl_eval_rv: cannot evaluate {e}"

private partial def collectListElems (e : Expr) : MetaM (Option (Array Expr)) := do
  let rec go (cur : Expr) (acc : Array Expr) : MetaM (Option (Array Expr)) := do
    let w ← whnf cur
    match_expr w with
    | List.nil _ => return some acc
    | List.cons _ hd tl => go tl (acc.push hd)
    | _ => return none
  go e #[]

private def buildEvalEnv (rvE envE memE : Expr) : MetaM VlEvalEnv := do
  let mut ctx : VlEvalEnv := { rv := rvE, env := envE, mem := memE }
  let envW ← withTransparency .reducible (whnf envE)
  match_expr envW with
  | atIndices _ baseE idxListE =>
    let baseW ← withTransparency .reducible (whnf baseE)
    match_expr baseW with
    | launchEnv _ L =>
      if let some elems ← collectListElems idxListE then
        ctx := { ctx with atIdx := some (L, elems) }
    | _ => pure ()
  | _ => pure ()
  let lctx ← getLCtx
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOf ``PreFactsVL then
      ctx := { ctx with preFacts := some d.toExpr }
    else if ty.isAppOf ``EnvAgrees then
      let args := ty.getAppArgs
      if args.size >= 5 && (← isDefEq args.back! envE) then
        let n := args.size
        ctx := { ctx with envAgrees := some (d.toExpr, args[n - 4]!, args[n - 3]!, args[n - 2]!) }
    else match_expr ty with
    | Eq _ lhs rhs =>
      if lhs.isAppOf ``evalIntRV then
        let args := lhs.getAppArgs
        let n := args.size
        if n >= 4 && (← isDefEq args[n - 4]! rvE) && (← isDefEq args[n - 3]! envE) && (← isDefEq args[n - 2]! memE) then
          match_expr rhs with
          | Option.some _ v =>
            let tE := args[n - 1]!
            ctx := { ctx with seedMap := ctx.seedMap.insert tE (v, d.toExpr) }
            let tW ← whnf tE
            match_expr tW with
            | SymTerm.var vvar =>
              let vw ← whnf vvar
              match_expr vw with
              | Var.iter dE =>
                if (← evalNatConst? dE) == some 0 then
                  ctx := { ctx with iter0 := some (v, d.toExpr) }
              | _ => pure ()
            | SymTerm.app2 fn _ _ =>
              let fnW ← whnf fn
              match_expr fnW with
              | Fn2.cutValue sE _ =>
                if let some s ← evalNatConst? sE then
                  ctx := { ctx with cutSeeds := ctx.cutSeeds.push (s, tE, v, d.toExpr) }
              | _ => pure ()
            | _ => pure ()
          | _ => pure ()
      else if lhs.isAppOf ``MemRead.load then
        let args := lhs.getAppArgs
        let n := args.size
        if n >= 3 && (← isDefEq args[n - 3]! memE) && (← isDefEq args[n - 1]! (mkConst ``Width.w32)) then
          match_expr rhs with
          | Option.some _ valE =>
            match_expr valE with
            | Val.int _ vE =>
              let addrNatE := args[n - 2]!
              match_expr addrNatE with
              | Int.toNat ptrE =>
                ctx := { ctx with memLoads := ctx.memLoads.push (ptrE, vE, d.toExpr) }
              | _ => pure ()
            | _ => pure ()
          | _ => pure ()
      else if lhs.isAppOf ``RunVal.spec then
        let args := lhs.getAppArgs
        let n := args.size
        if n >= 3 && (← isDefEq args[n - 3]! rvE) then
          if let some nm ← evalStrLit? args[n - 2]! then
            match_expr rhs with
            | Option.some _ valE =>
              match_expr valE with
              | Val.int _ vE =>
                if let some idxs ← collectListElems args[n - 1]! then
                  if idxs.isEmpty then
                    ctx := { ctx with spec0 := ctx.spec0.push (nm, vE, d.toExpr) }
                  else if idxs.size == 1 then
                    ctx := { ctx with spec1 := ctx.spec1.push (nm, idxs[0]!, vE, d.toExpr) }
              | _ => pure ()
            | _ => pure ()
      else if lhs.isAppOf ``RunVal.sharedLoad then
        let args := lhs.getAppArgs
        let n := args.size
        if n >= 7 && (← isDefEq args[n - 7]! rvE) then
          if let some s ← evalNatConst? args[n - 6]! then
            if let some p ← evalNatConst? args[n - 5]! then
              match_expr rhs with
              | Option.some _ valE =>
                match_expr valE with
                | Val.int _ vE =>
                  ctx := { ctx with sharedLoads := ctx.sharedLoads.push (s, p, vE, d.toExpr) }
                | _ => pure ()
              | _ => pure ()
      else if lhs.isAppOf ``RunVal.ctaTrips then
        let args := lhs.getAppArgs
        let n := args.size
        if n >= 3 && (← isDefEq args[n - 3]! rvE) then
          if let some s ← evalNatConst? args[n - 2]! then
            match_expr rhs with
            | Option.some _ vE =>
              ctx := { ctx with ctaTrips := ctx.ctaTrips.push (s, vE, d.toExpr) }
            | _ => pure ()
      else if lhs.isAppOf ``RunVal.cover then
        let args := lhs.getAppArgs
        let n := args.size
        if n >= 3 && (← isDefEq args[n - 3]! rvE) then
          match_expr rhs with
          | Option.some _ resE =>
            if let some idxs ← collectListElems args[n - 1]! then
              if idxs.size == 2 then
                ctx := { ctx with covers := ctx.covers.push (args[n - 2]!, idxs[0]!, idxs[1]!, resE, d.toExpr) }
          | _ => pure ()
      else if (← inferType lhs).isConstOf ``Int then
        if lhs.isAppOf ``HDiv.hDiv || lhs.isAppOf ``HMod.hMod || lhs.isAppOf ``HSub.hSub then
          ctx := { ctx with eqAliases := ctx.eqAliases.push (lhs, rhs, d.toExpr) }
        else if rhs.isAppOf ``HDiv.hDiv || rhs.isAppOf ``HMod.hMod || rhs.isAppOf ``HSub.hSub then
          let hsymm ← mkEqSymm d.toExpr
          ctx := { ctx with eqAliases := ctx.eqAliases.push (rhs, lhs, hsymm) }
    | _ => pure ()
  return ctx

/-- Prove `evalIntRV rv env M₀ term = some rhs` (or `HoldsInRV rv env M₀ term`) by memoized
short-circuiting DAG evaluation. -/
elab "vl_eval_rv" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    let (rvE, envE, memE, termE, rhsE, isHolds) ← do
      if tgt.isAppOf ``PtxSem.Symbolic.Reconstruct.StructuralCert.HoldsInRV then
        let args := tgt.getAppArgs
        let n := args.size
        pure (args[n - 4]!, args[n - 3]!, args[n - 2]!, args[n - 1]!, mkIntLit 1, true)
      else match_expr tgt with
      | Eq _ lhs rhs =>
        let lhs := lhs.consumeMData
        if lhs.isAppOf ``PtxSem.Symbolic.Reconstruct.StructuralCert.evalIntRV then
          let args := lhs.getAppArgs
          let n := args.size
          match_expr rhs.consumeMData with
          | Option.some _ v => pure (args[n - 4]!, args[n - 3]!, args[n - 2]!, args[n - 1]!, v, false)
          | _ => throwError "vl_eval_rv: expected `some _`, got {rhs}"
        else throwError "vl_eval_rv: expected `evalIntRV` or `HoldsInRV`, got {lhs}"
      | _ => throwError "vl_eval_rv: expected `evalIntRV _ _ _ _ = some _` or `HoldsInRV`, got {tgt}"
    let ctx ← buildEvalEnv rvE envE memE
    let (res, _) ← (evalNode ctx termE).run {}
    let evalPrf ← do
      if ← withTransparency .reducible (isDefEq res.val rhsE) then pure res.prf
      else if let some eqPrf ← tryProveEq res.val rhsE then
        rewriteEvalRhs res.prf eqPrf
      else
        -- Try matching `u % 2^64 = target % 2^64` via `u = target` or `u % 2^64 = target`
        let handled ← do
          match_expr res.val with
          | HMod.hMod _ _ _ _ uE m1 =>
            if (← evalIntConst? m1) == some ((2 : Int) ^ 64) then
              match_expr rhsE with
              | HMod.hMod _ _ _ _ tgtE m2 =>
                if (← evalIntConst? m2) == some ((2 : Int) ^ 64) then
                  if let some eqU ← tryProveEq uE tgtE then
                    pure (some (← mkAppM ``evalIntRV_mod64_congr #[res.prf, eqU]))
                  else pure none
                else pure none
              | _ =>
                if let some eqU ← tryProveEq uE rhsE then
                  if let some h0 ← tryProveProp (← mkAppM ``LE.le #[mkIntLit 0, rhsE]) then
                    if let some h64 ← tryProveProp (← mkAppM ``LT.lt #[rhsE, mkIntLit ((2 : Int) ^ 64)]) then
                      let pm ← mkAppM ``evalIntRV_mod64_congr #[res.prf, eqU]
                      pure (some (← mkAppM ``evalIntRV_from_mod64 #[pm, h0, h64]))
                    else pure none
                  else pure none
                else pure none
            else pure none
          | _ => pure none
        match handled with
        | some p => pure p
        | none => throwError "vl_eval_rv: evaluated to {res.val}, failed to equate with {rhsE}"
    if isHolds then
      let hiff ← mkAppM ``holdsInRV_iff_evalIntRV #[evalPrf]
      let fin ← mkAppM ``Iff.mpr #[hiff, ← mkEqRefl (mkIntLit 1)]
      g.assign fin
    else
      g.assign evalPrf
    replaceMainGoal []

end MemoEvalTactic

section ReqParamsTactic

theorem isIntParam_of_read_guard {E : StructuralSummary} {off : Nat} {w : Width} {i : Nat}
    (hi : i < E.reads.length) (hu : usesParamAsInt off w true (E.reads[i]'hi).guard = true) :
    E.isIntParam off w = true := by
  unfold StructuralSummary.isIntParam
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]
  exact Or.inl (Or.inl (Or.inl (List.any_eq_true.mpr ⟨E.reads[i]'hi, List.getElem_mem hi, by simp [hu]⟩)))

theorem isIntParam_of_read_addr {E : StructuralSummary} {off : Nat} {w : Width} {i : Nat}
    (hi : i < E.reads.length) (hu : usesParamAsInt off w true (E.reads[i]'hi).addr = true) :
    E.isIntParam off w = true := by
  unfold StructuralSummary.isIntParam
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]
  exact Or.inl (Or.inl (Or.inl (List.any_eq_true.mpr ⟨E.reads[i]'hi, List.getElem_mem hi, by simp [hu]⟩)))

theorem isIntParam_of_write_guard {E : StructuralSummary} {off : Nat} {w : Width} {i : Nat}
    (hi : i < E.writes.length) (hu : usesParamAsInt off w true (E.writes[i]'hi).guard = true) :
    E.isIntParam off w = true := by
  unfold StructuralSummary.isIntParam
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]
  exact Or.inl (Or.inl (Or.inr (List.any_eq_true.mpr ⟨E.writes[i]'hi, List.getElem_mem hi, by simp [hu]⟩)))

theorem isIntParam_of_write_addr {E : StructuralSummary} {off : Nat} {w : Width} {i : Nat}
    (hi : i < E.writes.length) (hu : usesParamAsInt off w true (E.writes[i]'hi).addr = true) :
    E.isIntParam off w = true := by
  unfold StructuralSummary.isIntParam
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]
  exact Or.inl (Or.inl (Or.inr (List.any_eq_true.mpr ⟨E.writes[i]'hi, List.getElem_mem hi, by simp [hu]⟩)))

theorem isIntParam_of_cutLine_runs {E : StructuralSummary} {off : Nat} {w : Width} {i : Nat}
    (hi : i < E.cutLines.length) (hu : usesParamAsInt off w true (E.cutLines[i]'hi).runs = true) :
    E.isIntParam off w = true := by
  unfold StructuralSummary.isIntParam
  rw [Bool.or_eq_true, Bool.or_eq_true]
  exact Or.inl (Or.inr (List.any_eq_true.mpr ⟨E.cutLines[i]'hi, List.getElem_mem hi, by simp [hu]⟩))

theorem isIntParam_of_cutLine_rawVal {E : StructuralSummary} {off : Nat} {w : Width} {i j : Nat}
    (hi : i < E.cutLines.length) (hj : j < (E.cutLines[i]'hi).rawVals.length)
    (hu : usesParamAsInt off w true ((E.cutLines[i]'hi).rawVals[j]'hj) = true) :
    E.isIntParam off w = true := by
  unfold StructuralSummary.isIntParam
  rw [Bool.or_eq_true, Bool.or_eq_true]
  refine Or.inl (Or.inr (List.any_eq_true.mpr ⟨E.cutLines[i]'hi, List.getElem_mem hi, ?_⟩))
  rw [Bool.or_eq_true, Bool.or_eq_true]
  exact Or.inl (Or.inr (List.any_eq_true.mpr ⟨_, List.getElem_mem hj, hu⟩))

theorem isIntParam_of_cutFact {E : StructuralSummary} {off : Nat} {w : Width} {i : Nat}
    (hi : i < E.cutFacts.length) (hu : usesParamAsInt off w true (E.cutFacts[i]'hi) = true) :
    E.isIntParam off w = true := by
  unfold StructuralSummary.isIntParam
  rw [Bool.or_eq_true]
  exact Or.inr (List.any_eq_true.mpr ⟨E.cutFacts[i]'hi, List.getElem_mem hi, hu⟩)

theorem usesParamAsInt_var_self (off : Nat) (w : Width) :
    usesParamAsInt off w true (.var (.param off w)) = true := by
  simp [usesParamAsInt]

theorem usesParamAsInt_app1_eq {off : Nat} {w : Width} {asInt asInt' : Bool} {f : Fn1} {a : SymTerm}
    (heq : usesParamAsInt off w asInt (.app1 f a) = usesParamAsInt off w asInt' a)
    (ha : usesParamAsInt off w asInt' a = true) :
    usesParamAsInt off w asInt (.app1 f a) = true := heq.trans ha

theorem usesParamAsInt_app2_left_eq {off : Nat} {w : Width} {asInt asInt' : Bool} {f : Fn2} {a b : SymTerm}
    (heq : usesParamAsInt off w asInt (.app2 f a b) =
      (usesParamAsInt off w asInt' a || usesParamAsInt off w asInt' b))
    (ha : usesParamAsInt off w asInt' a = true) :
    usesParamAsInt off w asInt (.app2 f a b) = true := by rw [heq, ha]; rfl

theorem usesParamAsInt_app2_right_eq {off : Nat} {w : Width} {asInt asInt' : Bool} {f : Fn2} {a b : SymTerm}
    (heq : usesParamAsInt off w asInt (.app2 f a b) =
      (usesParamAsInt off w asInt' a || usesParamAsInt off w asInt' b))
    (hb : usesParamAsInt off w asInt' b = true) :
    usesParamAsInt off w asInt (.app2 f a b) = true := by rw [heq, hb, Bool.or_true]

theorem usesParamAsInt_app3_a_eq {off : Nat} {w : Width} {asInt bInt cInt : Bool} {f : Fn3} {a b c : SymTerm}
    (heq : usesParamAsInt off w asInt (.app3 f a b c) =
      (usesParamAsInt off w true a || usesParamAsInt off w bInt b || usesParamAsInt off w cInt c))
    (ha : usesParamAsInt off w true a = true) :
    usesParamAsInt off w asInt (.app3 f a b c) = true := by rw [heq, ha]; rfl

theorem usesParamAsInt_app3_b_eq {off : Nat} {w : Width} {asInt bInt cInt : Bool} {f : Fn3} {a b c : SymTerm}
    (heq : usesParamAsInt off w asInt (.app3 f a b c) =
      (usesParamAsInt off w true a || usesParamAsInt off w bInt b || usesParamAsInt off w cInt c))
    (hb : usesParamAsInt off w bInt b = true) :
    usesParamAsInt off w asInt (.app3 f a b c) = true := by rw [heq, hb, Bool.or_true]; rfl

theorem usesParamAsInt_app3_c_eq {off : Nat} {w : Width} {asInt bInt cInt : Bool} {f : Fn3} {a b c : SymTerm}
    (heq : usesParamAsInt off w asInt (.app3 f a b c) =
      (usesParamAsInt off w true a || usesParamAsInt off w bInt b || usesParamAsInt off w cInt c))
    (hc : usesParamAsInt off w cInt c = true) :
    usesParamAsInt off w asInt (.app3 f a b c) = true := by rw [heq, hc, Bool.or_true]

theorem forall_mem_cons_of {α : Type} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ (a :: l), P x := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | h; exact ha; exact hl x h

theorem forall_mem_nil_of {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := by
  intro _ h; cases h

theorem mem_of_getElem_eq {α : Type} {l : List α} {x : α} {i : Nat}
    (hi : i < l.length) (heq : l[i]'hi = x) : x ∈ l :=
  heq ▸ List.getElem_mem hi

private partial def unfoldSymOne (e : Expr) : MetaM Expr := do
  match_expr e with
  | SymTerm.const _ => return e
  | SymTerm.var _ => return e
  | SymTerm.app1 _ _ => return e
  | SymTerm.app2 _ _ _ => return e
  | SymTerm.app3 _ _ _ _ => return e
  | _ =>
    if let some e' ← unfoldDefinition? e then
      unfoldSymOne e'
    else
      whnf e

private partial def findUsesParamPath (offE wE : Expr) (off : Nat) (wName : Name)
    (visited : IO.Ref (Std.HashSet Expr)) (t : Expr) : MetaM (Option Expr) := do
  if (← visited.get).contains t then return none
  visited.modify (·.insert t)
  let tw ← unfoldSymOne t
  match_expr tw with
  | SymTerm.var v =>
    let vw ← whnf v
    match_expr vw with
    | Var.param oE w'E =>
      let oW ← whnf oE
      let w'W ← whnf w'E
      if (← evalNatConst? oW) == some off && w'W.isConstOf wName then
        return some (← mkAppM ``usesParamAsInt_var_self #[offE, wE])
      else return none
    | _ => return none
  | SymTerm.app1 f a =>
    let fW ← whnf f
    let isIntChild : Bool :=
      match_expr fW with
      | Fn1.fun1 _ => false
      | Fn1.cvtFromF8x2 _ => false
      | Fn1.real _ => false
      | Fn1.roundInt _ => false
      | Fn1.decodeFloat _ => false
      | Fn1.cvtData _ _ _ st _ _ =>
        -- conservatively only descend when st is `.int ..`
        st.isAppOf ``SrcType.int
      | _ => true
    if !isIntChild then return none
    if let some pa ← findUsesParamPath offE wE off wName visited a then
      let lhs ← mkAppM ``usesParamAsInt #[offE, wE, mkConst ``Bool.true, t]
      let rhs ← mkAppM ``usesParamAsInt #[offE, wE, mkConst ``Bool.true, a]
      if ← isDefEq lhs rhs then
        let heq ← mkEqRefl rhs
        return some (← mkAppOptM ``usesParamAsInt_app1_eq
          #[some offE, some wE, some (mkConst ``Bool.true), some (mkConst ``Bool.true), some f, some a, some heq, some pa])
    return none
  | SymTerm.app2 f a b =>
    let fW ← whnf f
    let isIntChild : Bool :=
      match_expr fW with
      | Fn2.fbin _ _ => false
      | Fn2.fsetp _ _ _ _ => false
      | Fn2.cvtPack _ => false
      | Fn2.cvtToF8x2 _ => false
      | Fn2.mmaAcc => false
      | Fn2.mmaSum => false
      | Fn2.real _ => false
      | Fn2.realCmp _ => false
      | Fn2.initElem _ _ => false
      | _ => true
    if !isIntChild then return none
    if let some pa ← findUsesParamPath offE wE off wName visited a then
      let ua ← mkAppM ``usesParamAsInt #[offE, wE, mkConst ``Bool.true, a]
      let ub ← mkAppM ``usesParamAsInt #[offE, wE, mkConst ``Bool.true, b]
      let rhs ← mkAppM ``or #[ua, ub]
      let heq ← mkEqRefl rhs
      return some (← mkAppOptM ``usesParamAsInt_app2_left_eq
        #[some offE, some wE, some (mkConst ``Bool.true), some (mkConst ``Bool.true), some f, some a, some b, some heq, some pa])
    if let some pb ← findUsesParamPath offE wE off wName visited b then
      let ua ← mkAppM ``usesParamAsInt #[offE, wE, mkConst ``Bool.true, a]
      let ub ← mkAppM ``usesParamAsInt #[offE, wE, mkConst ``Bool.true, b]
      let rhs ← mkAppM ``or #[ua, ub]
      let heq ← mkEqRefl rhs
      return some (← mkAppOptM ``usesParamAsInt_app2_right_eq
        #[some offE, some wE, some (mkConst ``Bool.true), some (mkConst ``Bool.true), some f, some a, some b, some heq, some pb])
    return none
  | SymTerm.app3 f a b c =>
    let fW ← whnf f
    let isFfma : Bool :=
      match_expr fW with
      | Fn3.ffma _ _ _ => true
      | Fn3.ffmaMix _ _ _ _ => true
      | _ => false
    if isFfma then return none
    if let some pa ← findUsesParamPath offE wE off wName visited a then
      let ua ← mkAppM ``usesParamAsInt #[offE, wE, mkConst ``Bool.true, a]
      let ub ← mkAppM ``usesParamAsInt #[offE, wE, mkConst ``Bool.true, b]
      let uc ← mkAppM ``usesParamAsInt #[offE, wE, mkConst ``Bool.true, c]
      let rhs ← mkAppM ``or #[← mkAppM ``or #[ua, ub], uc]
      let heq ← mkEqRefl rhs
      return some (← mkAppOptM ``usesParamAsInt_app3_a_eq
        #[some offE, some wE, some (mkConst ``Bool.true), some (mkConst ``Bool.true), some (mkConst ``Bool.true),
          some f, some a, some b, some c, some heq, some pa])
    if let some pb ← findUsesParamPath offE wE off wName visited b then
      let ua ← mkAppM ``usesParamAsInt #[offE, wE, mkConst ``Bool.true, a]
      let ub ← mkAppM ``usesParamAsInt #[offE, wE, mkConst ``Bool.true, b]
      let uc ← mkAppM ``usesParamAsInt #[offE, wE, mkConst ``Bool.true, c]
      let rhs ← mkAppM ``or #[← mkAppM ``or #[ua, ub], uc]
      let heq ← mkEqRefl rhs
      return some (← mkAppOptM ``usesParamAsInt_app3_b_eq
        #[some offE, some wE, some (mkConst ``Bool.true), some (mkConst ``Bool.true), some (mkConst ``Bool.true),
          some f, some a, some b, some c, some heq, some pb])
    if let some pc ← findUsesParamPath offE wE off wName visited c then
      let ua ← mkAppM ``usesParamAsInt #[offE, wE, mkConst ``Bool.true, a]
      let ub ← mkAppM ``usesParamAsInt #[offE, wE, mkConst ``Bool.true, b]
      let uc ← mkAppM ``usesParamAsInt #[offE, wE, mkConst ``Bool.true, c]
      let rhs ← mkAppM ``or #[← mkAppM ``or #[ua, ub], uc]
      let heq ← mkEqRefl rhs
      return some (← mkAppOptM ``usesParamAsInt_app3_c_eq
        #[some offE, some wE, some (mkConst ``Bool.true), some (mkConst ``Bool.true), some (mkConst ``Bool.true),
          some f, some a, some b, some c, some heq, some pc])
    return none
  | _ => return none

private partial def collectListExprs (e : Expr) : MetaM (Array Expr) := do
  let mut acc : Array Expr := #[]
  let mut cur := e
  while true do
    let cw ← whnf cur
    match_expr cw with
    | List.cons _ hd tl =>
      acc := acc.push hd
      cur := tl
    | List.nil _ => break
    | _ => break
  return acc

private def mkLtProof (i len : Nat) (lenE : Expr) : MetaM Expr := do
  let diff := len - i
  let hEq ← mkEqRefl (mkNatLit diff)
  mkAppOptM ``Nat.lt_of_sub_eq_succ #[some lenE, some (mkNatLit i), some (mkNatLit (diff - 1)), some hEq]

/-- Fast O(|DAG|) proof of `∀ p ∈ reqParamsVL, p ∈ summary.params ∧ summary.isIntParam p.1 p.2 = true`. -/
elab "vl_prove_req_params" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    -- Extract reqList and summaryE from goal: ∀ p ∈ reqList, p ∈ E.params ∧ E.isIntParam p.1 p.2 = true
    let (reqListE, sumE) ← do
      match tgt with
      | .forallE _ _ (.forallE _ memTy body _) _ =>
        let mArgs := memTy.getAppArgs
        let reqL := mArgs[mArgs.size - 2]!
        match_expr body with
        | And lhs _ =>
          let lArgs := lhs.getAppArgs
          let paramsE := lArgs[lArgs.size - 2]!
          pure (reqL, paramsE.getAppArgs.back!)
        | _ => throwError "vl_prove_req_params: expected And in goal body"
      | _ => throwError "vl_prove_req_params: expected ∀ p ∈ _, _"
    let sumVal ← whnf sumE
    let sumArgs := sumVal.getAppArgs
    -- StructuralSummary.mk: ntid, params, writes, reads, cutLines, cutFacts
    let paramsArr ← collectListExprs sumArgs[1]!
    let writesArr ← collectListExprs sumArgs[2]!
    let readsArr ← collectListExprs sumArgs[3]!
    let cutLinesArr ← collectListExprs sumArgs[4]!
    let cutFactsArr ← collectListExprs sumArgs[5]!
    -- Build candidate witness pool (small terms first: cutLines[0..17], reads, writes, cutFacts)
    let mut cands : Array (Name × Nat × Nat × Nat × Expr) := #[]
    for i in [:readsArr.size] do
      let rW ← whnf readsArr[i]!
      let rA := rW.getAppArgs
      cands := cands.push (``isIntParam_of_read_guard, i, 0, 0, rA[1]!)
      cands := cands.push (``isIntParam_of_read_addr, i, 0, 0, rA[2]!)
    for i in [:writesArr.size] do
      let wW ← whnf writesArr[i]!
      let wA := wW.getAppArgs
      cands := cands.push (``isIntParam_of_write_guard, i, 0, 0, wA[1]!)
      cands := cands.push (``isIntParam_of_write_addr, i, 0, 0, wA[2]!)
    for i in [:Nat.min 18 cutLinesArr.size] do
      let cW ← whnf cutLinesArr[i]!
      let cA := cW.getAppArgs
      cands := cands.push (``isIntParam_of_cutLine_runs, i, 0, 0, cA[3]!)
      let rvs ← collectListExprs cA[4]!
      for j in [:rvs.size] do
        cands := cands.push (``isIntParam_of_cutLine_rawVal, i, j, rvs.size, rvs[j]!)
    for i in [:cutFactsArr.size] do
      cands := cands.push (``isIntParam_of_cutFact, i, 0, 0, cutFactsArr[i]!)
    -- Map (off, wName) -> index in paramsArr
    let mut paramIdx : Std.HashMap (Nat × Name) Nat := {}
    for i in [:paramsArr.size] do
      let pW ← whnf paramsArr[i]!
      match_expr pW with
      | Prod.mk _ _ oE wE =>
        if let some o ← evalNatConst? (← whnf oE) then
          if let some wNm := (← whnf wE).constName? then
            paramIdx := paramIdx.insert (o, wNm) i
      | _ => pure ()
    let reqArr ← collectListExprs reqListE
    let sumParamsE ← mkAppM ``StructuralSummary.params #[sumE]
    let sumParamsLenE ← mkAppM ``List.length #[sumParamsE]
    let sumReadsLenE ← mkAppM ``List.length #[← mkAppM ``StructuralSummary.reads #[sumE]]
    let sumWritesLenE ← mkAppM ``List.length #[← mkAppM ``StructuralSummary.writes #[sumE]]
    let sumCLsLenE ← mkAppM ``List.length #[← mkAppM ``StructuralSummary.cutLines #[sumE]]
    let sumCFsLenE ← mkAppM ``List.length #[← mkAppM ``StructuralSummary.cutFacts #[sumE]]
    let mut elemPrfs : Array Expr := #[]
    for pE in reqArr do
      let pW ← whnf pE
      let (offE, wE) ← match_expr pW with
        | Prod.mk _ _ o w => pure (o, w)
        | _ => throwError "vl_prove_req_params: bad req pair {pW}"
      let some off ← evalNatConst? (← whnf offE) | throwError "vl_prove_req_params: bad off {offE}"
      let some wNm := (← whnf wE).constName? | throwError "vl_prove_req_params: bad width {wE}"
      let some pIdx := paramIdx.get? (off, wNm)
        | throwError "vl_prove_req_params: ({off}, {wNm}) not in summary.params"
      let hiP ← mkLtProof pIdx paramsArr.size sumParamsLenE
      let hmem ← mkAppOptM ``mem_of_getElem_eq
        #[none, some sumParamsE, some pE, some (mkNatLit pIdx), some hiP, some (← mkEqRefl pE)]
      let mut hInt? : Option Expr := none
      for (lemNm, i, j, rvsLen, termE) in cands do
        let vis ← IO.mkRef ({} : Std.HashSet Expr)
        if let some hu ← findUsesParamPath offE wE off wNm vis termE then
          let hInt ←
            if lemNm == ``isIntParam_of_read_guard || lemNm == ``isIntParam_of_read_addr then
              let hi ← mkLtProof i readsArr.size sumReadsLenE
              mkAppOptM lemNm #[some sumE, some offE, some wE, some (mkNatLit i), some hi, some hu]
            else if lemNm == ``isIntParam_of_write_guard || lemNm == ``isIntParam_of_write_addr then
              let hi ← mkLtProof i writesArr.size sumWritesLenE
              mkAppOptM lemNm #[some sumE, some offE, some wE, some (mkNatLit i), some hi, some hu]
            else if lemNm == ``isIntParam_of_cutLine_runs then
              let hi ← mkLtProof i cutLinesArr.size sumCLsLenE
              mkAppOptM lemNm #[some sumE, some offE, some wE, some (mkNatLit i), some hi, some hu]
            else if lemNm == ``isIntParam_of_cutLine_rawVal then
              let hi ← mkLtProof i cutLinesArr.size sumCLsLenE
              let clE ← mkAppOptM ``GetElem.getElem
                #[none, none, none, none, none, some (← mkAppM ``StructuralSummary.cutLines #[sumE]),
                  some (mkNatLit i), some hi]
              let rvsLenE ← mkAppM ``List.length #[← mkAppM ``CutLineSummary.rawVals #[clE]]
              let hj ← mkLtProof j rvsLen rvsLenE
              mkAppOptM lemNm #[some sumE, some offE, some wE, some (mkNatLit i), some (mkNatLit j), some hi, some hj, some hu]
            else
              let hi ← mkLtProof i cutFactsArr.size sumCFsLenE
              mkAppOptM lemNm #[some sumE, some offE, some wE, some (mkNatLit i), some hi, some hu]
          hInt? := some hInt
          break
      let some hInt := hInt? | throwError "vl_prove_req_params: no witness for ({off}, {wNm})"
      elemPrfs := elemPrfs.push (← mkAppM ``And.intro #[hmem, hInt])
    -- Assemble ∀ p ∈ reqArr, P p from elemPrfs
    let predLam ← do
      match tgt with
      | .forallE nm ty (.forallE _ _ body _) _ => pure (Expr.lam nm ty (body.lowerLooseBVars 1 1) .default)
      | _ => throwError "vl_prove_req_params: bad tgt"
    let mut prf ← mkAppOptM ``forall_mem_nil_of #[none, some predLam]
    for idx in [:elemPrfs.size] do
      let k := elemPrfs.size - 1 - idx
      prf ← mkAppOptM ``forall_mem_cons_of #[none, some predLam, some reqArr[k]!, none, some elemPrfs[k]!, some prf]
    g.assign prf
    replaceMainGoal []

end ReqParamsTactic

end FA_3.FlashAttnFwdCombine.VarlenDriver
