import DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.Internal.Structural.Summary
import Reconstruct.StructuralReplay
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Standalone, Release-Clean Structural Proof for `sm90_fp8_mqa_logits` (`eaf9e9d8fe`)

Pure `ProofCore`-only (zero `Check`, zero `ErrorBound`, zero SMT/cvc5, zero `sorryAx`,
zero `native_decide`) formal structural proof grounded directly in the real PTX-emitted
`DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.Structural.Summary`
(`BLOCK_Q = 2`, `BLOCK_KV = 256`, `kNumHeads = 64`, `kHeadDim = 128`, `kNumSMs = 132`,
`ntid = 640`, `sm90`, 16 writes, 38 reads, 0 unlifted reads, 0 cutLines, 0 cutFacts).

## Safe Domain & Partial-Write Semantics
1. `SafeMqaLaunch sz`:
   - `sz.Skv % 4 = 0` (`SafeFromKvScalesOverread` matching `Disproof/Disproof.lean`: eliminates
     the verified `tensor_map_kv_scales` 16-byte-aligned TMA overread past `kv_sf`).
   - `sz.Sq * 64 < 2 ^ 31` (`sz.Sq < 2 ^ 25`) and `sz.Skv < 2 ^ 31`: signed 32-bit TMA 2D
     coordinate bounds for `tensor_map_q` (`extent = (128, Sq * 64)`), `tensor_map_kv`, and
     `tensor_map_kv_scales`.
2. Partial-write semantics (`sm90_fp8_mqa_logits.lean:15,41-51`):
   - Row `i` writes columns `c` with `cu_seq_len_k_start[i] + c < cu_seq_len_k_end[i]`
     (`active_elements_written_under`) and leaves every inactive column untouched
     (`inactive_elements_unwritten`).
   - When `Sq` is odd, the last Q-block's second row (`row = Sq`) lands in the host's
     `BLOCK_Q`-aligned `logits` allocation (`allocated := ((Sq + 1) / 2 * 2) * stride_logits`,
     disjoint from every in-shape output element).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option maxHeartbeats 1600000
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_mqa_logits
open _ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4_

namespace DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.Structural

section Main

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 1. Safe Domain & Pure Arithmetic Helpers -/

/-- Exact safe launch domain for `sm90_fp8_mqa_logits` (`eaf9e9d8fe`):
1. `sz.Skv % 4 = 0` (`SafeFromKvScalesOverread` from `Disproof/Disproof.lean`): makes
   `tensor_map_kv_scales`'s aligned extent `((Skv + 3) / 4 * 4, 1)` equal `(Skv, 1)`.
2. `sz.Sq * 64 < 2 ^ 31` and `sz.Skv < 2 ^ 31`: signed 32-bit TMA coordinate bounds. -/
def SafeMqaLaunch (sz : Sizes) : Prop :=
  sz.Skv % 4 = 0 ∧ sz.Sq * 64 < 2 ^ 31 ∧ sz.Skv < 2 ^ 31

/-- Active output element predicate from `sm90_fp8_mqa_logits_spec.f_machine` (`mqaLogits`):
query row `r` writes column `c` iff `ks[r] + c < ke[r]`. -/
def ActiveMqaElem {Sq H D Skv L : ℕ} (inp : MqaLogitsIn 𝕜 Sq H D Skv)
    (r : Fin Sq) (c : Fin L) : Prop :=
  inp.cu_seq_len_k_start r + c.val < inp.cu_seq_len_k_end r

private theorem nat_and_4294967292 (x : Nat) (hx : x < 2 ^ 32) :
    x &&& 4294967292 = x / 4 * 4 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hR : (x / 4 * 4).testBit i = if i < 2 then false else x.testBit i := by
    have h1 : x / 4 * 4 = 2 ^ 2 * (x / 4) + 0 := by omega
    rw [h1, Nat.testBit_two_pow_mul_add _ (by decide : 0 < 2 ^ 2)]
    by_cases hi2 : i < 2
    · simp [hi2]
    · simp only [hi2, ↓reduceIte]
      rw [show (4 : Nat) = 2 ^ 2 by decide, Nat.testBit_div_two_pow, show i - 2 + 2 = i by omega]
  rw [hR]
  by_cases hi2 : i < 2
  · have hm : (4294967292 : Nat).testBit i = false := by interval_cases i <;> decide
    simp [hi2, hm]
  · by_cases hi32 : i < 32
    · have hm : (4294967292 : Nat).testBit i = true := by
        rw [show (4294967292 : Nat) = 2 ^ 2 * (2 ^ 30 - 1) + 0 by decide,
          Nat.testBit_two_pow_mul_add _ (by decide : 0 < 2 ^ 2)]
        simp only [hi2, ↓reduceIte, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      simp [hi2, hm]
    · have hxb : x.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ i)))
      simp [hi2, hxb]

private theorem nat_and_4294967264 (x : Nat) (hx : x < 2 ^ 32) :
    x &&& 4294967264 = x / 32 * 32 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hR : (x / 32 * 32).testBit i = if i < 5 then false else x.testBit i := by
    have h1 : x / 32 * 32 = 2 ^ 5 * (x / 32) + 0 := by omega
    rw [h1, Nat.testBit_two_pow_mul_add _ (by decide : 0 < 2 ^ 5)]
    by_cases hi5 : i < 5
    · simp [hi5]
    · simp only [hi5, ↓reduceIte]
      rw [show (32 : Nat) = 2 ^ 5 by decide, Nat.testBit_div_two_pow, show i - 5 + 5 = i by omega]
  rw [hR]
  by_cases hi5 : i < 5
  · have hm : (4294967264 : Nat).testBit i = false := by interval_cases i <;> decide
    simp [hi5, hm]
  · by_cases hi32 : i < 32
    · have hm : (4294967264 : Nat).testBit i = true := by
        rw [show (4294967264 : Nat) = 2 ^ 5 * (2 ^ 27 - 1) + 0 by decide,
          Nat.testBit_two_pow_mul_add _ (by decide : 0 < 2 ^ 5)]
        simp only [hi5, ↓reduceIte, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      simp [hi5, hm]
    · have hxb : x.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ i)))
      simp [hi5, hxb]

private theorem nat_and_480 (x : Nat) (hx : x < 512) (hd : x % 32 = 0) :
    x &&& 480 = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi5 : i < 5
  · have hxb : x.testBit i = false := by
      have h1 : x = 2 ^ 5 * (x / 32) + 0 := by omega
      rw [h1, Nat.testBit_two_pow_mul_add _ (by decide : 0 < 2 ^ 5)]
      simp [hi5]
    simp [hxb]
  · by_cases hi9 : i < 9
    · have hm : (480 : Nat).testBit i = true := by interval_cases i <;> decide
      simp [hm]
    · have hxb : x.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ i)))
      simp [hxb]

private theorem nat_or_1_even (x : Nat) : (2 * x) ||| 1 = 2 * x + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have h1 : 2 * x = 2 ^ 1 * x + 0 := by omega
  have h2 : 2 * x + 1 = 2 ^ 1 * x + 1 := by omega
  rw [h2, h1, Nat.testBit_two_pow_mul_add _ (by decide : 0 < 2 ^ 1),
    Nat.testBit_two_pow_mul_add _ (by decide : 1 < 2 ^ 1)]
  cases i with
  | zero => simp
  | succ i' =>
    have h1b : (1 : Nat).testBit (i' + 1) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ i' + 1)))
    simp [h1b]

private theorem nat_and_3 (n : Nat) : n &&& 3 = n % 4 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 2

private theorem nat_and_31 (n : Nat) : n &&& 31 = n % 32 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 5

private theorem bumpLast_zero_local : ∀ (xs : List ℤ), bumpLast xs 0 = xs
  | [] => rfl
  | [x] => by simp [bumpLast]
  | x :: y :: rest => by simp [bumpLast, bumpLast_zero_local (y :: rest)]

private theorem int_add_mod_left (a b m : ℤ) : (a % m + b) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
private theorem int_add_mod_right (a b m : ℤ) : (a + b % m) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
private theorem int_sub_mod_left (a b m : ℤ) : (a % m - b) % m = (a - b) % m := by
  rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
private theorem int_mul_mod_left (a b m : ℤ) : (a % m * b) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
private theorem int_mul_mod_right (a b m : ℤ) : (a * (b % m)) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem evalInt_eq_one_of_holdsIn {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {p : SymTerm}
    (h : HoldsIn env M₀ p) : evalInt env M₀ p = some 1 := by
  dsimp only [HoldsIn] at h; simp [evalInt, h]

private theorem evalInt_pbin_and_intro {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm}
    (ha : evalInt env M₀ a = some 1) (hb : evalInt env M₀ b = some 1) :
    evalInt env M₀ (.app2 (.pbin .and) a b) = some 1 := by
  rw [evalInt_pbin_and ha hb]; rfl

private theorem evalInt_pbin_or_zero {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm}
    (ha : evalInt env M₀ a = some 0) (hb : evalInt env M₀ b = some 0) :
    evalInt env M₀ (.app2 (.pbin .or) a b) = some 0 := by
  rw [evalInt_pbin_or ha hb]; rfl

private theorem evalInt_pnot_zero {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm}
    (ha : evalInt env M₀ a = some 0) :
    evalInt env M₀ (.app1 .pnot a) = some 1 := by
  rw [evalInt_pnot ha]; rfl

private theorem evalInt_pbin_or_elim_ne_one {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm}
    {za zb : ℤ} (h : HoldsIn env M₀ (.app1 .pnot (.app2 (.pbin .or) a b)))
    (ha : evalInt env M₀ a = some za) (hb : evalInt env M₀ b = some zb) :
    za ≠ 1 ∧ zb ≠ 1 := by
  have h1 := evalInt_eq_one_of_holdsIn h
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha,
    evalVal_of_evalInt hb, Option.bind_some, Fn2.evalVal, Fn2.isData, Fn2.eval,
    Fn1.evalVal, Fn1.isData, Fn1.eval, Bool.false_eq_true, ↓reduceIte,
    Option.map_some, Option.some.injEq] at h1
  constructor <;> (intro heq; simp [heq] at h1)

private theorem ity_read_mod_32 (bas : Basic) (x : ℤ) :
    ITy.read ⟨bas, .w32⟩ x % 2 ^ 32 = x % 2 ^ 32 := by
  cases bas <;> simp only [ITy.read, toSigned, Width.bits, reduceCtorEq, ↓reduceIte]
  · split_ifs <;> omega

private theorem ity_read_mod_64 (bas : Basic) (x : ℤ) :
    ITy.read ⟨bas, .w64⟩ x % 2 ^ 64 = x % 2 ^ 64 := by
  cases bas <;> simp only [ITy.read, toSigned, Width.bits, reduceCtorEq, ↓reduceIte]
  · split_ifs <;> omega

private theorem evalInt_add32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb) :
    evalInt env M₀ (.app2 (.ibin .add ⟨bas, .w32⟩) a b) = some ((va + vb) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.add_emod, ity_read_mod_32, ity_read_mod_32, ← Int.add_emod]

private theorem evalInt_sub32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb) :
    evalInt env M₀ (.app2 (.ibin .sub ⟨bas, .w32⟩) a b) = some ((va - vb) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.sub_emod, ity_read_mod_32, ity_read_mod_32, ← Int.sub_emod]

private theorem evalInt_mulLo32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb) :
    evalInt env M₀ (.app2 (.ibin .mulLo ⟨bas, .w32⟩) a b) = some ((va * vb) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.mul_emod, ity_read_mod_32, ity_read_mod_32, ← Int.mul_emod]

private theorem evalInt_add64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb) :
    evalInt env M₀ (.app2 (.ibin .add ⟨bas, .w64⟩) a b) = some ((va + vb) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.add_emod, ity_read_mod_64, ity_read_mod_64, ← Int.add_emod]

private theorem evalInt_sub64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb) :
    evalInt env M₀ (.app2 (.ibin .sub ⟨bas, .w64⟩) a b) = some ((va - vb) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.sub_emod, ity_read_mod_64, ity_read_mod_64, ← Int.sub_emod]

private theorem evalInt_mulLo64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb) :
    evalInt env M₀ (.app2 (.ibin .mulLo ⟨bas, .w64⟩) a b) = some ((va * vb) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.mul_emod, ity_read_mod_64, ity_read_mod_64, ← Int.mul_emod]

private theorem evalInt_shl32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic}
    {a : SymTerm} {va : ℤ} {k : ℤ} (hk : 0 ≤ k ∧ k < 32)
    (ha : evalInt env M₀ a = some va) :
    evalInt env M₀ (.app2 (.shl ⟨bas, .w32⟩) a (.const k)) = some ((va * 2 ^ k.toNat) % 2 ^ 32) := by
  have h1 : ¬ (k < 0 ∨ (32 : ℕ) ≤ k) := by omega
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Fn2.eval, Width.bits, Bool.false_eq_true, ↓reduceIte, h1,
    Option.map_some, Option.some.injEq, Nat.min_eq_left (by omega : k.toNat ≤ 32)]

private theorem evalInt_shr32_u {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {va : ℕ} {k : ℤ} (hk : 0 ≤ k ∧ k < 32)
    (ha : evalInt env M₀ a = some (va : ℤ)) :
    evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) a (.const k)) = some (((va / 2 ^ k.toNat : ℕ) : ℤ) % 2 ^ 32) := by
  have h1 : ¬ (k < 0 ∨ (32 : ℕ) ≤ k) := by omega
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Width.bits, Bool.false_eq_true, reduceCtorEq,
    ↓reduceIte, h1, Option.map_some, Option.some.injEq, Nat.min_eq_left (by omega : k.toNat ≤ 32)]
  norm_cast

private theorem evalInt_shl64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic}
    {a : SymTerm} {va : ℤ} {k : ℤ} (hk : 0 ≤ k ∧ k < 64)
    (ha : evalInt env M₀ a = some va) :
    evalInt env M₀ (.app2 (.shl ⟨bas, .w64⟩) a (.const k)) = some ((va * 2 ^ k.toNat) % 2 ^ 64) := by
  have h1 : ¬ (k < 0 ∨ (64 : ℕ) ≤ k) := by omega
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Fn2.eval, Width.bits, Bool.false_eq_true, ↓reduceIte, h1,
    Option.map_some, Option.some.injEq, Nat.min_eq_left (by omega : k.toNat ≤ 64)]

private theorem evalInt_mulWide_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ)) :
    evalInt env M₀ (.app2 (.mulWide ⟨.u, .w32⟩) a b) = some (((va * vb : ℕ) : ℤ) % 2 ^ 64) := by
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha,
    evalVal_of_evalInt hb, Option.bind_some, Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read,
    Width.bits, Bool.false_eq_true, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
  push_cast; rfl

private theorem evalInt_and32_b {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) a b) = some ((va &&& vb : ℕ) : ℤ) := by
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha,
    evalVal_of_evalInt hb, Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    bitsOf, Width.bits, reduceCtorEq, ↓reduceIte,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hva : (va : ℤ) < 2 ^ 32),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hvb : (vb : ℤ) < 2 ^ 32),
    Int.toNat_natCast, Option.map_some, Option.some.injEq]
  have hlt : va &&& vb < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left hva
  norm_cast; exact Nat.mod_eq_of_lt hlt

private theorem evalInt_or32_b {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .or ⟨.b, .w32⟩) a b) = some ((va ||| vb : ℕ) : ℤ) := by
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha,
    evalVal_of_evalInt hb, Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    bitsOf, Width.bits, reduceCtorEq, ↓reduceIte,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hva : (va : ℤ) < 2 ^ 32),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hvb : (vb : ℤ) < 2 ^ 32),
    Int.toNat_natCast, Option.map_some, Option.some.injEq]
  have hlt : va ||| vb < 2 ^ 32 := Nat.or_lt_two_pow hva hvb
  norm_cast; exact Nat.mod_eq_of_lt hlt

private theorem evalInt_min_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .min ⟨.u, .w32⟩) a b) = some ((min va vb : ℕ) : ℤ) := by
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha,
    evalVal_of_evalInt hb, Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
  have hlt : min va vb < 2 ^ 32 := lt_of_le_of_lt (Nat.min_le_left _ _) hva
  rw [show min (va : ℤ) (vb : ℤ) = ((min va vb : ℕ) : ℤ) by omega]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_max_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .max ⟨.u, .w32⟩) a b) = some ((max va vb : ℕ) : ℤ) := by
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha,
    evalVal_of_evalInt hb, Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
  have hlt : max va vb < 2 ^ 32 := max_lt hva hvb
  rw [show max (va : ℤ) (vb : ℤ) = ((max va vb : ℕ) : ℤ) by omega]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_cvt_u32_u64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {va : ℤ} (ha : evalInt env M₀ a = some va) (hlo : 0 ≤ va) (hhi : va < 2 ^ 32) :
    evalInt env M₀ (.app1 (.cvt false .w32 false .w64 .w64) a) = some va := by
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  omega

private theorem evalInt_cvt_u64_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {va : ℤ} (ha : evalInt env M₀ a = some va) (hlo : 0 ≤ va) (hhi : va < 2 ^ 32) :
    evalInt env M₀ (.app1 (.cvt false .w64 false .w32 .w32) a) = some va := by
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  omega

private theorem evalInt_cvt_s32_u64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {va : ℤ} (ha : evalInt env M₀ a = some va) (hlo : 0 ≤ va) (hhi : va < 2 ^ 31) :
    evalInt env M₀ (.app1 (.cvt true .w32 false .w64 .w64) a) = some va := by
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Fn1.eval, Width.bits, toSigned, Bool.false_eq_true, false_and,
    ↓reduceIte, Option.map_some, Option.some.injEq]
  split_ifs <;> omega

private theorem evalInt_div_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 2 ^ 32) (hpos : 0 < vb ∧ vb < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩) a b) = some ((va / vb : ℕ) : ℤ) := by
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha,
    evalVal_of_evalInt hb, Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Width.bits, reduceCtorEq, show (vb : ℤ) ≠ 0 by omega, false_and, false_or, and_false, or_false,
    ↓reduceIte, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), Option.map_some, Option.some.injEq]
  have hlt : va / vb < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hva
  norm_cast; exact Nat.mod_eq_of_lt hlt

private theorem evalInt_rem_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 2 ^ 32) (hpos : 0 < vb ∧ vb < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) a b) = some ((va % vb : ℕ) : ℤ) := by
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha,
    evalVal_of_evalInt hb, Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Width.bits, reduceCtorEq, show (vb : ℤ) ≠ 0 by omega, false_and, false_or, and_false, or_false,
    ↓reduceIte, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), Option.map_some, Option.some.injEq]
  have hlt : va % vb < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hva
  norm_cast; exact Nat.mod_eq_of_lt hlt

private theorem evalInt_div_u64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 2 ^ 64) (hpos : 0 < vb ∧ vb < 2 ^ 64) :
    evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) a b) = some ((va / vb : ℕ) : ℤ) := by
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha,
    evalVal_of_evalInt hb, Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Width.bits, reduceCtorEq, show (vb : ℤ) ≠ 0 by omega, false_and, false_or, and_false, or_false,
    ↓reduceIte, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), Option.map_some, Option.some.injEq]
  have hlt : va / vb < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hva
  norm_cast; exact Nat.mod_eq_of_lt hlt

private theorem evalInt_div_s64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some (va % 2 ^ 64)) (hb : evalInt env M₀ b = some vb)
    (hva_lo : -(2 ^ 63) ≤ va) (hva_hi : va < 2 ^ 63) (hvb_pos : 0 < vb) (hvb_hi : vb < 2 ^ 63) :
    evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) a b) = some ((va.tdiv vb) % 2 ^ 64) := by
  have hsb : toSigned .w64 vb = vb := toSigned_eq_self (w := .w64) (by omega) (by simp [Width.bits]; omega)
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha,
    evalVal_of_evalInt hb, Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    ↓reduceIte, toSigned_w64_emod_eq_self hva_lo hva_hi, hsb,
    show vb ≠ 0 by omega, show ¬ (vb = -1) by omega, Width.bits, Option.map_some, and_false, or_false]

private theorem evalInt_rem_s64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hva_lo : 0 ≤ va) (hva_hi : va < 2 ^ 63) (hvb_pos : 0 < vb) (hvb_hi : vb < 2 ^ 63) :
    evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) a b) = some (va % vb) := by
  have hsa : toSigned .w64 va = va := toSigned_eq_self (w := .w64) hva_lo (by simp [Width.bits]; omega)
  have hsb : toSigned .w64 vb = vb := toSigned_eq_self (w := .w64) (by omega) (by simp [Width.bits]; omega)
  have hr_lo : 0 ≤ va % vb := Int.emod_nonneg va (by omega)
  have hr_hi : va % vb < 2 ^ 64 := lt_of_lt_of_le (Int.emod_lt_of_pos va hvb_pos) (by omega)
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha,
    evalVal_of_evalInt hb, Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    reduceCtorEq, ↓reduceIte, hsa, hsb, show vb ≠ 0 by omega, show ¬ (vb = -1) by omega,
    Width.bits, Option.map_some, and_false, or_false, Int.tmod_eq_emod_of_nonneg hva_lo]
  rw [Int.emod_eq_of_lt hr_lo hr_hi]

private theorem evalInt_max_s64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some (va % 2 ^ 64)) (hb : evalInt env M₀ b = some (vb % 2 ^ 64))
    (hva_lo : -(2 ^ 63) ≤ va) (hva_hi : va < 2 ^ 63)
    (hvb_lo : -(2 ^ 63) ≤ vb) (hvb_hi : vb < 2 ^ 63) :
    evalInt env M₀ (.app2 (.ibin .max ⟨.s, .w64⟩) a b) = some ((max va vb) % 2 ^ 64) := by
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha,
    evalVal_of_evalInt hb, Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    ↓reduceIte, toSigned_w64_emod_eq_self hva_lo hva_hi, toSigned_w64_emod_eq_self hvb_lo hvb_hi,
    Width.bits, Option.map_some]

private theorem evalInt_initCell_w32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {addr : ℕ} {v : ℤ}
    (ha : evalInt env M₀ a = some (addr : ℤ))
    (hld : M₀.load addr .w32 = some (.int v)) :
    evalInt env M₀ (.app1 (.initCell .w32) a) = some v := by
  simp [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha, Fn1.evalVal,
    Int.toNat_natCast, hld]

private theorem evalInt_setp_s64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hva_lo : 0 ≤ va) (hva_hi : va < 2 ^ 63) (hvb_lo : 0 ≤ vb) (hvb_hi : vb < 2 ^ 63) :
    evalInt env M₀ (.app2 (.setp c ⟨.s, .w64⟩) a b) =
      some (if c.eval va vb then 1 else 0) := by
  have hsa : toSigned .w64 va = va := toSigned_eq_self (w := .w64) hva_lo (by simp [Width.bits]; omega)
  have hsb : toSigned .w64 vb = vb := toSigned_eq_self (w := .w64) hvb_lo (by simp [Width.bits]; omega)
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha,
    evalVal_of_evalInt hb, Option.bind_some, Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read,
    Width.bits, Bool.false_eq_true, ↓reduceIte, hsa, hsb, Option.map_some]

private theorem evalInt_setp_b64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb) :
    evalInt env M₀ (.app2 (.setp c ⟨.b, .w64⟩) a b) =
      some (if c.eval va vb then 1 else 0) := by
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha,
    evalVal_of_evalInt hb, Option.bind_some, Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read,
    Width.bits, Bool.false_eq_true, reduceCtorEq, ↓reduceIte, Option.map_some]

private theorem evalInt_setp_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb) :
    evalInt env M₀ (.app2 (.setp c ⟨.u, .w32⟩) a b) =
      some (if c.eval va vb then 1 else 0) := by
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha,
    evalVal_of_evalInt hb, Option.bind_some, Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read,
    Width.bits, Bool.false_eq_true, reduceCtorEq, ↓reduceIte, Option.map_some]

private theorem evalInt_setp_s32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb)
    (hva_lo : 0 ≤ va) (hva_hi : va < 2 ^ 31) (hvb_lo : 0 ≤ vb) (hvb_hi : vb < 2 ^ 31) :
    evalInt env M₀ (.app2 (.setp c ⟨.s, .w32⟩) a b) =
      some (if c.eval va vb then 1 else 0) := by
  have hsa : toSigned .w32 va = va := toSigned_eq_self (w := .w32) hva_lo (by simp [Width.bits]; omega)
  have hsb : toSigned .w32 vb = vb := toSigned_eq_self (w := .w32) hvb_lo (by simp [Width.bits]; omega)
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha,
    evalVal_of_evalInt hb, Option.bind_some, Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read,
    Width.bits, Bool.false_eq_true, ↓reduceIte, hsa, hsb, Option.map_some]

private theorem eval_tma_2d_addr {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a_base a_str a_x a_y : SymTerm} {base str x y : ℕ} {eb : ℕ}
    (hbase : evalInt env M₀ a_base = some (base : ℤ))
    (hstr : evalInt env M₀ a_str = some (str : ℤ))
    (heb_pos : 0 < eb ∧ eb < 2 ^ 64) (heb_dvd : str % eb = 0)
    (hstr_lt : str < 2 ^ 40) (hbase_lt : base < 2 ^ 64)
    (hx_lt : x < 2 ^ 31) (hy_lt : y < 2 ^ 31)
    (hx : evalInt env M₀ a_x = some (x : ℤ))
    (hy : evalInt env M₀ a_y = some (y : ℤ)) :
    evalInt env M₀
      (.app2 (.ibin .add ⟨.u, .w64⟩)
        (.app2 (.ibin .add ⟨.u, .w64⟩) a_base
          (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) a_x) (.const (eb : ℤ))))
        (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) a_y)
          (.app2 (.ibin .mulLo ⟨.u, .w64⟩)
            (.app2 (.ibin .div ⟨.u, .w64⟩) a_str (.const (eb : ℤ)))
            (.const (eb : ℤ))))) =
      some (((base : ℤ) + ((y : ℤ) * (str / eb : ℕ) + x) * eb) % 2 ^ 64) := by
  have hx64 := evalInt_cvt_s32_u64 hx (Int.natCast_nonneg _) (by exact_mod_cast hx_lt)
  have hy64 := evalInt_cvt_s32_u64 hy (Int.natCast_nonneg _) (by exact_mod_cast hy_lt)
  have hdiv := evalInt_div_u64 hstr (evalInt_const env M₀ (eb : ℤ)) (by omega) heb_pos
  have hmul_eb := evalInt_mulLo64 (bas := .u) hdiv (evalInt_const env M₀ (eb : ℤ))
  have hmul_x := evalInt_mulLo64 (bas := .u) hx64 (evalInt_const env M₀ (eb : ℤ))
  have hadd1 := evalInt_add64 (bas := .u) hbase hmul_x
  have hmul_y := evalInt_mulLo64 (bas := .u) hy64 hmul_eb
  have hadd2 := evalInt_add64 (bas := .u) hadd1 hmul_y
  rw [hadd2, Option.some.injEq]
  rw [Int.add_emod, Int.emod_emod, Int.add_emod (base : ℤ), Int.emod_emod, ← Int.add_emod (base : ℤ),
    Int.emod_emod, Int.mul_emod (y : ℤ), Int.emod_emod, ← Int.mul_emod (y : ℤ), ← Int.add_emod]
  congr 1; ring

/-! ## 2. Launch Contract, View Forms, Cuts Hold & Output Places -/

private theorem summary_ntid : summary.ntid = 640 := rfl
private theorem summary_params :
    summary.params = [(0, .w32), (16, .w64), (24, .w64), (4, .w32), (32, .w64), (8, .w32)] := rfl

theorem launch_fits_of_cuda {L : Launch 𝕜} (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  refine summary.launchFits_of_cuda (S := memSpec (𝕜 := 𝕜)) summary_ntid ?_ hL
  intro p hp
  rw [summary_params] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"seq_len", _, 0, .int .w32 false, params[0], rfl,
      by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"cu_seq_len_k_start", _, 0, .pointer (.int .w32 false), params[3], rfl,
      by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"cu_seq_len_k_end", _, 0, .pointer (.int .w32 false), params[4], rfl,
      by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"seq_len_kv", _, 0, .int .w32 false, params[1], rfl,
      by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"logits", _, 0, .pointer (.float .fp32), params[5], rfl,
      by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"stride_logits", _, 0, .int .w32 false, params[2], rfl,
      by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩

theorem view_forms : HasViewFormsOfLayout (memSpec (𝕜 := 𝕜)) := by
  dsimp only [HasViewFormsOfLayout, memSpec, MemSpec.of]
  intro sz layout hlay
  rcases sz with ⟨Sq, H, D, Skv, L⟩
  dsimp only [sm90_fp8_mqa_logits_spec] at hlay
  cases hlay
  refine ⟨?_, ?_⟩
  · intro view hv
    dsimp only at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    dsimp only at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv
    refine ⟨rfl, ?_⟩
    simp only [Spec.TensorLayout.of, Spec.TensorLayout.withAllocation, Spec.TensorLayout.withBuffer,
      Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox, Option.all, Tolerance.MetByEqual,
      List.all, Tolerance.elementMetByEqual]
    norm_num

theorem cuts_hold :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : (memSpec (𝕜 := 𝕜)).Sizes)
      (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAt L M₀ cuts cl := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ cl hcl
  cases hcl

/-- `output_places` holds directly because `logits`'s `f_layout = i * stride_logits + c` depends
only on kernel parameters (`logits`, `stride_logits`), reading no cells of `M₀`/`M₁`. -/
theorem output_places : summary.NestedBoxOutputPlaces (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ M₁ sz s i cuts _ _ _ _ _ _ _ _ _ layout hlay view hv f_layout hfl idx
  rcases sz with ⟨Sq, H, D, Skv, L_s⟩
  dsimp only [memSpec, MemSpec.of, sm90_fp8_mqa_logits_spec] at hlay
  cases hlay
  cases hv with
  | head =>
    dsimp only [Spec.TensorLayout.of, Spec.TensorLayout.withAllocation] at hfl
    injection hfl with hfl_eq
    subst hfl_eq
    rcases idx with ⟨ir, ic, ⟨⟩⟩
    rfl
  | tail _ h => cases h

/-! ## 3. Precondition Extraction -/

private def pBase (L : Launch 𝕜) (off : Addr) : Nat := (paramInt L off .w64).toNat
private def pU32 (L : Launch 𝕜) (off : Addr) : Nat := (paramInt L off .w32).toNat

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (i : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv) : Prop where
  hH : sz.H = 64
  hD : sz.D = 128
  hValid : MqaLogitsIn.Valid sz.L i
  hSq_lt : sz.Sq < 2 ^ 32
  hSkv_lt : sz.Skv < 2 ^ 32
  hStr_lt : pU32 L 8 < 2 ^ 32
  hL_le_str : sz.L ≤ pU32 L 8
  hload_0 : L.param.load 0 .w32 = some (.int (sz.Sq : ℤ))
  hint_0 : MemRead.intAt? L.param 0 .w32 = some (sz.Sq : ℤ)
  hload_4 : L.param.load 4 .w32 = some (.int (sz.Skv : ℤ))
  hint_4 : MemRead.intAt? L.param 4 .w32 = some (sz.Skv : ℤ)
  hload_8 : L.param.load 8 .w32 = some (.int (pU32 L 8 : ℤ))
  hint_8 : MemRead.intAt? L.param 8 .w32 = some (pU32 L 8 : ℤ)
  hload_16 : L.param.load 16 .w64 = some (.int (pBase L 16 : ℤ))
  hint_16 : MemRead.intAt? L.param 16 .w64 = some (pBase L 16 : ℤ)
  hb16_lt : pBase L 16 < 2 ^ 64
  hload_24 : L.param.load 24 .w64 = some (.int (pBase L 24 : ℤ))
  hint_24 : MemRead.intAt? L.param 24 .w64 = some (pBase L 24 : ℤ)
  hb24_lt : pBase L 24 < 2 ^ 64
  hload_32 : L.param.load 32 .w64 = some (.int (pBase L 32 : ℤ))
  hint_32 : MemRead.intAt? L.param 32 .w64 = some (pBase L 32 : ℤ)
  hb32_lt : pBase L 32 < 2 ^ 64
  hgx : L.nctaid.x = 132
  hgy : L.nctaid.y = 1
  hgz : L.nctaid.z = 1
  hks : ∀ r : Fin sz.Sq,
    pBase L 16 + r.val * 4 + 4 ≤ 2 ^ 64 ∧
    M₀.load (pBase L 16 + r.val * 4) .w32 = some (.int (i.cu_seq_len_k_start r : ℤ))
  hke : ∀ r : Fin sz.Sq,
    pBase L 24 + r.val * 4 + 4 ≤ 2 ^ 64 ∧
    M₀.load (pBase L 24 + r.val * 4) .w32 = some (.int (i.cu_seq_len_k_end r : ℤ))
  hlogits_buf : ∀ c : ℕ, c < (sz.Sq + 1) / 2 * 2 * pU32 L 8 →
    pBase L 32 + c * 4 + 4 ≤ 2 ^ 64
  hmq : 0 < sz.Sq → ∃ mq : TensorMap, L.tmaps 64 = some mq ∧ mq.elem = .w8 ∧ mq.dims = [128, sz.Sq * 64] ∧
    mq.wellFormed = true ∧ mq.base < 2 ^ 64 ∧ ∃ sq : Nat, mq.strides = [sq] ∧ sq % 16 = 0 ∧ sq < 2 ^ 40
  hmw : 0 < sz.Sq → ∃ mw : TensorMap, L.tmaps 448 = some mw ∧ mw.elem = .w32 ∧ mw.dims = [64, sz.Sq] ∧
    mw.wellFormed = true ∧ mw.base < 2 ^ 64 ∧ ∃ sw : Nat, mw.strides = [sw] ∧ sw % 16 = 0 ∧ sw < 2 ^ 40
  hmkv : ∃ mkv : TensorMap, L.tmaps 192 = some mkv ∧ mkv.elem = .w8 ∧ mkv.dims = [128, sz.Skv] ∧
    mkv.wellFormed = true ∧ mkv.base < 2 ^ 64
  hmkvs : ∃ mkvs : TensorMap, L.tmaps 320 = some mkvs ∧ mkvs.elem = .w32 ∧
    mkvs.dims = [(sz.Skv + 3) / 4 * 4, 1] ∧ mkvs.wellFormed = true ∧ mkvs.base < 2 ^ 64

private theorem tma_wellFormed_stride_facts {m : TensorMap} (hwf : m.wellFormed = true) :
    m.strides.length + 1 = m.dims.length ∧ ∀ s ∈ m.strides, s % 16 = 0 ∧ s < 2 ^ 40 := by
  dsimp only [TensorMap.wellFormed] at hwf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hwf
  exact ⟨hwf.1.1.1.1.1.2, fun s hs => hwf.1.2 s hs⟩

private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hT : TmaMapsFit L)
    (hM : MemIntFits M₀)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    PreFacts L M₀ sz i := by
  have hp0 := hL.intParam_facts (off := 0) (w := .w32) (by rw [summary_params]; decide) (by decide)
  have hp4 := hL.intParam_facts (off := 4) (w := .w32) (by rw [summary_params]; decide) (by decide)
  have hp8 := hL.intParam_facts (off := 8) (w := .w32) (by rw [summary_params]; decide) (by decide)
  have hp16 := hL.intParam_facts (off := 16) (w := .w64) (by rw [summary_params]; decide) (by decide)
  have hp24 := hL.intParam_facts (off := 24) (w := .w64) (by rw [summary_params]; decide) (by decide)
  have hp32 := hL.intParam_facts (off := 32) (w := .w64) (by rw [summary_params]; decide) (by decide)
  obtain ⟨hld0, hint0, hlo0, hhi0⟩ := hp0
  obtain ⟨hld4, hint4, hlo4, hhi4⟩ := hp4
  obtain ⟨hld8, hint8, hlo8, hhi8⟩ := hp8
  obtain ⟨hld16, hint16, hlo16, hhi16⟩ := hp16
  obtain ⟨hld24, hint24, hlo24, hhi24⟩ := hp24
  obtain ⟨hld32, hint32, hlo32, hhi32⟩ := hp32
  simp only [Width.bits] at hhi0 hhi4 hhi8 hhi16 hhi24 hhi32
  have hpre_orig := hpre
  dsimp only [memSpec, MemSpec.of] at s i
  rcases sz with ⟨Sq, H, D, Skv, L_s⟩
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_fp8_mqa_logits_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨⟨⟨hValid, _, _⟩, _, _, _⟩, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, _, _, hks_in, hke_in, _, hSq_in, hSkv_in, hH_in, hD_in, _, hLstr_in, _, hGrid_in, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hH_in hD_in hGrid_in
  have hH_eq : H = 64 := by omega
  have hD_eq : D = 128 := by omega
  have hgx : L.nctaid.x = 132 := by omega
  have hgy : L.nctaid.y = 1 := by omega
  have hgz : L.nctaid.z = 1 := by omega
  have hSq_eq : (Sq : ℤ) = paramInt L 0 .w32 := by
    have h := hSq_in PUnit.unit
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint0] at h
    exact h.symm
  have hSkv_eq : (Skv : ℤ) = paramInt L 4 .w32 := by
    have h := hSkv_in PUnit.unit
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint4] at h
    exact h.symm
  have hstr_eq : (pU32 L 8 : ℤ) = paramInt L 8 .w32 := Int.toNat_of_nonneg hlo8
  have hb16_eq : (pBase L 16 : ℤ) = paramInt L 16 .w64 := Int.toNat_of_nonneg hlo16
  have hb24_eq : (pBase L 24 : ℤ) = paramInt L 24 .w64 := Int.toNat_of_nonneg hlo24
  have hb32_eq : (pBase L 32 : ℤ) = paramInt L 32 .w64 := Int.toNat_of_nonneg hlo32
  have hL_le_str : L_s ≤ pU32 L 8 := by
    have h := hLstr_in PUnit.unit
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint8] at h
    omega
  dsimp only [memSpec, MemSpec.of] at hSp
  obtain ⟨_, _, _, _, _, hall⟩ := hSp
  have ⟨hmem, _, _, htmaps, _, _, houtbuf⟩ := hall { Sq, H, D, Skv, L := L_s } s i hpre_orig
  have hks : ∀ r : Fin Sq,
      pBase L 16 + r.val * 4 + 4 ≤ 2 ^ 64 ∧
      M₀.load (pBase L 16 + r.val * 4) .w32 = some (.int (i.cu_seq_len_k_start r : ℤ)) := by
    intro r
    have hv := hks_in ⟨r, ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint16] at hv
    have hm := (hmem _ rfl).1
    dsimp only [sm90_fp8_mqa_logits_spec] at hm
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hm
    have hmr := hm.2.2.2.2.2.1 _ rfl ⟨r, ⟨⟩⟩ (pBase L 16 + (r.val : ℤ) * 4) (.int .w32 false) .w32 (by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint16, ← hb16_eq]) rfl
    simp only [Width.bytes] at hmr
    obtain ⟨h_lo, h_hi⟩ := hmr
    have h_addr : (pBase L 16 + (r.val : ℤ) * 4).toNat = pBase L 16 + r.val * 4 := by omega
    have h_bound : pBase L 16 + r.val * 4 + 4 ≤ 2 ^ 64 := by omega
    refine ⟨h_bound, ?_⟩
    cases hld : M₀.load (pBase L 16 + r.val * 4) .w32 with
    | none =>
      rw [← hb16_eq, h_addr] at hv
      simp [MemRead.intAt?, hld] at hv
    | some val =>
      cases val with
      | num _ | pair _ _ =>
        rw [← hb16_eq, h_addr] at hv
        simp [MemRead.intAt?, hld] at hv
      | int z =>
        rw [← hb16_eq, h_addr] at hv
        simp only [MemRead.intAt?, hld, Option.bind_some, SrcValue.Same, Option.map_some,
          Option.some.injEq, SrcValue.int.injEq] at hv
        have hz_eq : z = (i.cu_seq_len_k_start r : ℤ) := by
          rcases hv with ⟨_, h1⟩ | ⟨_, _, hne, _⟩
          · exact h1
          · cases hne
        rw [hz_eq]
  have hke : ∀ r : Fin Sq,
      pBase L 24 + r.val * 4 + 4 ≤ 2 ^ 64 ∧
      M₀.load (pBase L 24 + r.val * 4) .w32 = some (.int (i.cu_seq_len_k_end r : ℤ)) := by
    intro r
    have hv := hke_in ⟨r, ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint24] at hv
    have hm := (hmem _ rfl).1
    dsimp only [sm90_fp8_mqa_logits_spec] at hm
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hm
    have hmr := hm.2.2.2.2.2.2.1 _ rfl ⟨r, ⟨⟩⟩ (pBase L 24 + (r.val : ℤ) * 4) (.int .w32 false) .w32 (by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint24, ← hb24_eq]) rfl
    simp only [Width.bytes] at hmr
    obtain ⟨h_lo, h_hi⟩ := hmr
    have h_addr : (pBase L 24 + (r.val : ℤ) * 4).toNat = pBase L 24 + r.val * 4 := by omega
    have h_bound : pBase L 24 + r.val * 4 + 4 ≤ 2 ^ 64 := by omega
    refine ⟨h_bound, ?_⟩
    cases hld : M₀.load (pBase L 24 + r.val * 4) .w32 with
    | none =>
      rw [← hb24_eq, h_addr] at hv
      simp [MemRead.intAt?, hld] at hv
    | some val =>
      cases val with
      | num _ | pair _ _ =>
        rw [← hb24_eq, h_addr] at hv
        simp [MemRead.intAt?, hld] at hv
      | int z =>
        rw [← hb24_eq, h_addr] at hv
        simp only [MemRead.intAt?, hld, Option.bind_some, SrcValue.Same, Option.map_some,
          Option.some.injEq, SrcValue.int.injEq] at hv
        have hz_eq : z = (i.cu_seq_len_k_end r : ℤ) := by
          rcases hv with ⟨_, h1⟩ | ⟨_, _, hne, _⟩
          · exact h1
          · cases hne
        rw [hz_eq]
  have hlogits_buf : ∀ c : ℕ, c < (Sq + 1) / 2 * 2 * pU32 L 8 →
      pBase L 32 + c * 4 + 4 ≤ 2 ^ 64 := by
    intro c hc
    have hob := houtbuf _ rfl
    dsimp only [sm90_fp8_mqa_logits_spec] at hob
    have hcell := (hob 0 _ rfl).1 (pBase L 32 + (c : ℤ) * 4) .w32 (Or.inr ⟨pBase L 32, .float .fp32,
      ((Sq + 1) / 2 * 2 * pU32 L 8 : ℕ), ?_, rfl, (c : ℤ), Int.natCast_nonneg _,
      by exact_mod_cast hc, rfl⟩)
    · simp only [Width.bytes] at hcell; omega
    · dsimp only [Spec.TensorLayout.allocation, Spec.TensorLayout.withAllocation, Spec.TensorLayout.of]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.Lowering.eval, Spec.Lowering.intOp, SrcValue.add, SrcValue.sub, SrcValue.mul, SrcValue.toInt,
        hint0, hint8, hint32, ← hSq_eq, ← hstr_eq, ← hb32_eq]
      congr 1
      have hdiv : ((Sq : ℤ) + 2 - 1).tdiv 2 = ((Sq + 1) / 2 : ℕ) := by
        rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
      rw [hdiv]; push_cast; rfl
  obtain ⟨ht_in, _⟩ := htmaps _ rfl
  dsimp only [sm90_fp8_mqa_logits_spec] at ht_in
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_in
  rcases ht_in with ⟨hq_map, _, hkv_map, hkvs_map, hw_map, _⟩
  have hmq : 0 < Sq → ∃ mq : TensorMap, L.tmaps 64 = some mq ∧ mq.elem = .w8 ∧ mq.dims = [128, Sq * 64] ∧
      mq.wellFormed = true ∧ mq.base < 2 ^ 64 ∧ ∃ sq : Nat, mq.strides = [sq] ∧ sq % 16 = 0 ∧ sq < 2 ^ 40 := by
    intro hSq_pos
    have hv := hq_map.1 _ rfl ⟨⟨0, hSq_pos⟩, ⟨0, show 0 < H by omega⟩, ⟨0, show 0 < D by omega⟩, ⟨⟩⟩ "tensor_map_q" rfl
      _ 0 (.float .e4m3fn) rfl (params[6]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mq, hmq_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : mq.dims = [128, Sq * 64] := by
      cases hd0 : mq.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds =>
        cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 =>
          cases ds2 with
          | nil =>
            rw [hd0] at hext'
            dsimp only [List.map, Spec.Lowering.eval] at hext'
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
              SrcValue.mul, SrcValue.toInt, Option.bind_some, hint0, ← hSq_eq] at hext'
            cases hext'; rfl
          | cons _ _ => simp [hd0] at hext'
    have hmwf := hT 64 mq hmq_eq
    obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmwf.1
    rw [hdims] at hslen
    have hsq : ∃ sq : Nat, mq.strides = [sq] ∧ sq % 16 = 0 ∧ sq < 2 ^ 40 := by
      cases hs : mq.strides with
      | nil => simp [hs] at hslen
      | cons sq ss =>
        cases ss with
        | nil => exact ⟨sq, rfl, hsf sq (by simp [hs])⟩
        | cons _ _ => simp [hs] at hslen
    exact ⟨mq, hmq_eq, (Option.some.inj helem).symm, hdims, hmwf.1, hmwf.2.1, hsq⟩
  have hmw : 0 < Sq → ∃ mw : TensorMap, L.tmaps 448 = some mw ∧ mw.elem = .w32 ∧ mw.dims = [64, Sq] ∧
      mw.wellFormed = true ∧ mw.base < 2 ^ 64 ∧ ∃ sw : Nat, mw.strides = [sw] ∧ sw % 16 = 0 ∧ sw < 2 ^ 40 := by
    intro hSq_pos
    have hv := hw_map.1 _ rfl ⟨⟨0, hSq_pos⟩, ⟨0, show 0 < H by omega⟩, ⟨⟩⟩ "tensor_map_weights" rfl
      _ 0 (.float .fp32) rfl (params[9]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mw, hmw_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : mw.dims = [64, Sq] := by
      cases hd0 : mw.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds =>
        cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 =>
          cases ds2 with
          | nil =>
            rw [hd0] at hext'
            dsimp only [List.map, Spec.Lowering.eval] at hext'
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
              SrcValue.toInt, Option.bind_some, hint0, ← hSq_eq] at hext'
            cases hext'; rfl
          | cons _ _ => simp [hd0] at hext'
    have hmwf := hT 448 mw hmw_eq
    obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmwf.1
    rw [hdims] at hslen
    have hsw : ∃ sw : Nat, mw.strides = [sw] ∧ sw % 16 = 0 ∧ sw < 2 ^ 40 := by
      cases hs : mw.strides with
      | nil => simp [hs] at hslen
      | cons sw ss =>
        cases ss with
        | nil => exact ⟨sw, rfl, hsf sw (by simp [hs])⟩
        | cons _ _ => simp [hs] at hslen
    exact ⟨mw, hmw_eq, (Option.some.inj helem).symm, hdims, hmwf.1, hmwf.2.1, hsw⟩
  have hmkv : ∃ mkv : TensorMap, L.tmaps 192 = some mkv ∧ mkv.elem = .w8 ∧ mkv.dims = [128, Skv] ∧
      mkv.wellFormed = true ∧ mkv.base < 2 ^ 64 := by
    have hv := hkv_map.1 _ rfl PUnit.unit "tensor_map_kv" rfl
      _ 0 (.float .e4m3fn) rfl (params[7]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mkv, hmkv_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : mkv.dims = [128, Skv] := by
      cases hd0 : mkv.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds =>
        cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 =>
          cases ds2 with
          | nil =>
            rw [hd0] at hext'
            dsimp only [List.map, Spec.Lowering.eval] at hext'
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
              SrcValue.toInt, Option.bind_some, hint4, ← hSkv_eq] at hext'
            cases hext'; rfl
          | cons _ _ => simp [hd0] at hext'
    have hmwf := hT 192 mkv hmkv_eq
    exact ⟨mkv, hmkv_eq, (Option.some.inj helem).symm, hdims, hmwf.1, hmwf.2.1⟩
  have hmkvs : ∃ mkvs : TensorMap, L.tmaps 320 = some mkvs ∧ mkvs.elem = .w32 ∧
      mkvs.dims = [(Skv + 3) / 4 * 4, 1] ∧ mkvs.wellFormed = true ∧ mkvs.base < 2 ^ 64 := by
    have hv := hkvs_map.1 _ rfl PUnit.unit "tensor_map_kv_scales" rfl
      _ 0 (.float .fp32) rfl (params[8]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mkvs, hmkvs_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : mkvs.dims = [(Skv + 3) / 4 * 4, 1] := by
      cases hd0 : mkvs.dims with
      | nil => simp [hd0] at hext'
      | cons d0 ds =>
        cases ds with
        | nil => simp [hd0] at hext'
        | cons d1 ds2 =>
          cases ds2 with
          | nil =>
            rw [hd0] at hext'
            simp only [List.map, Spec.Lowering.eval, Spec.Lowering.intOp, SrcValue.add, SrcValue.mul,
              SrcValue.toInt, Option.bind_some, List.bind_eq_flatMap, List.flatMap_cons,
              List.flatMap_nil, List.pure_def, List.append_nil] at hext'
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
              Spec.Lowering.eval, Spec.Lowering.intOp, SrcValue.add, SrcValue.mul, SrcValue.toInt,
              Option.bind_some, hint4, ← hSkv_eq] at hext'
            have hdiv : ((Skv : ℤ) + 3).tdiv 4 = ((Skv + 3) / 4 : ℕ) := by
              rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
            rw [hdiv] at hext'
            have hnorm : ((Skv + 3) / 4 : ℕ) * (4 : ℤ) = (((Skv + 3) / 4 * 4 : ℕ) : ℤ) := by push_cast; ring
            rw [hnorm] at hext'
            cases hext'; rfl
          | cons _ _ => simp [hd0] at hext'
    have hmwf := hT 320 mkvs hmkvs_eq
    exact ⟨mkvs, hmkvs_eq, (Option.some.inj helem).symm, hdims, hmwf.1, hmwf.2.1⟩
  exact ⟨hH_eq, hD_eq, hValid, by dsimp only; omega, by dsimp only; omega, by omega, hL_le_str,
    by rw [hSq_eq]; exact hld0, by rw [hSq_eq]; exact hint0,
    by rw [hSkv_eq]; exact hld4, by rw [hSkv_eq]; exact hint4,
    by rw [hstr_eq]; exact hld8, by rw [hstr_eq]; exact hint8,
    by rw [hb16_eq]; exact hld16, by rw [hb16_eq]; exact hint16, by omega,
    by rw [hb24_eq]; exact hld24, by rw [hb24_eq]; exact hint24, by omega,
    by rw [hb32_eq]; exact hld32, by rw [hb32_eq]; exact hint32, by omega,
    hgx, hgy, hgz, hks, hke, hlogits_buf, hmq, hmw, hmkv, hmkvs⟩

/-! ## 4. Shared Outer Q-Block & Inner KV-Block Loop Evaluation -/

private theorem eval_outer_q_loop {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv}
    (F : PreFacts L M₀ sz i) {env : Var → Option (Val 𝕜)} {cx : ℕ}
    (hcx_lt : cx < 132)
    (hp0 : env (.param 0 .w32) = some (.int (sz.Sq : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int (cx : ℤ))) :
    let nQ := ((sz.Sq + 1) % 2 ^ 32) / 2
    let trips := (if cx < nQ then (nQ - cx - 1) / 132 else 0) + 1
    evalInt env M₀ t0 = some (nQ : ℤ) ∧
    evalInt env M₀ t1 = some (if cx < nQ then 1 else 0) ∧
    evalInt env M₀ t55 = some (trips : ℤ) ∧
    HoldsIn env M₀ t56 := by
  dsimp only
  set nQ : ℕ := ((sz.Sq + 1) % 2 ^ 32) / 2
  have hnQ_lt : nQ < 2 ^ 31 := by dsimp [nQ]; omega
  have hp0_e : evalInt env M₀ (.var (.param 0 .w32)) = some (sz.Sq : ℤ) := by simp [evalInt, SymTerm.evalVal, hp0]
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cx : ℤ) := by simp [evalInt, SymTerm.evalVal, hcx]
  have ht0 : evalInt env M₀ t0 = some (nQ : ℤ) := by
    dsimp only [t0]
    have hadd := evalInt_add32 (bas := .s) hp0_e (evalInt_const env M₀ 1)
    have hadd' : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 0 .w32)) (.const 1)) =
        some ((((sz.Sq + 1) % 2 ^ 32 : ℕ) : ℤ)) := by
      rw [hadd, Option.some.injEq]; push_cast; omega
    rw [evalInt_shr32_u (k := 1) (by decide) hadd', Option.some.injEq]
    dsimp [nQ]; omega
  have ht1 : evalInt env M₀ t1 = some (if cx < nQ then 1 else 0) := by
    dsimp only [t1]
    rw [evalInt_pnot (evalInt_setp_u32 (c := .ge) hcx_e ht0), Option.some.injEq]
    simp only [Cmp.eval, decide_eq_true_eq]
    split_ifs <;> omega
  have ht52 : evalInt env M₀ t52 = some ((cx + 132 : ℕ) : ℤ) := by
    dsimp only [t52]
    have ha := evalInt_add32 (bas := .s) hcx_e (evalInt_const env M₀ 132)
    rw [show ((cx : ℤ) + 132) % 2 ^ 32 = ((cx + 132 : ℕ) : ℤ) by omega] at ha
    exact evalInt_cvt_u32_u64 ha (Int.natCast_nonneg _) (by omega)
  have ht0_64 := evalInt_cvt_u32_u64 ht0 (Int.natCast_nonneg _) (by omega)
  have ht53 : evalInt env M₀ t53 = some (((nQ : ℤ) - (cx : ℤ) - 1) % 2 ^ 64) := by
    dsimp only [t53]
    have hs := evalInt_sub64 (bas := .s) ht0_64 ht52
    have ha := evalInt_add64 (bas := .s) hs (evalInt_const env M₀ 131)
    rw [ha, Option.some.injEq]
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; push_cast; ring
  have hdiff_lo : -(2 ^ 63 : ℤ) ≤ (nQ : ℤ) - (cx : ℤ) - 1 := by omega
  have hdiff_hi : (nQ : ℤ) - (cx : ℤ) - 1 < 2 ^ 63 := by omega
  have hdiv53 := evalInt_div_s64 ht53 (evalInt_const env M₀ 132) hdiff_lo hdiff_hi (by decide) (by decide)
  set dVal : ℤ := ((nQ : ℤ) - (cx : ℤ) - 1).tdiv 132
  have hdVal_eq : dVal = if 0 ≤ (nQ : ℤ) - (cx : ℤ) - 1
      then ((nQ : ℤ) - (cx : ℤ) - 1) / 132
      else -(-((nQ : ℤ) - (cx : ℤ) - 1) / 132) := by
    dsimp [dVal]
    by_cases hnn : 0 ≤ (nQ : ℤ) - (cx : ℤ) - 1
    · rw [if_pos hnn, Int.tdiv_eq_ediv_of_nonneg hnn]
    · rw [if_neg hnn]
      have hneg := Int.neg_tdiv ((nQ : ℤ) - (cx : ℤ) - 1) 132
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ -((nQ : ℤ) - (cx : ℤ) - 1))] at hneg
      linarith
  have hdVal_lo : -(2 ^ 63 : ℤ) ≤ dVal := by rw [hdVal_eq]; split_ifs <;> omega
  have hdVal_hi : dVal < 2 ^ 63 := by rw [hdVal_eq]; split_ifs <;> omega
  have hmax_eq : max (0 : ℤ) dVal = ((if cx < nQ then (nQ - cx - 1) / 132 else 0 : ℕ) : ℤ) := by
    rw [hdVal_eq]; split_ifs <;> omega
  have ht54 : evalInt env M₀ t54 = some (((if cx < nQ then (nQ - cx - 1) / 132 else 0 : ℕ) : ℤ)) := by
    dsimp only [t54]
    have h0 : evalInt env M₀ (.const 0) = some ((0 : ℤ) % 2 ^ 64) := rfl
    rw [evalInt_max_s64 h0 hdiv53 (by decide) (by decide) hdVal_lo hdVal_hi, hmax_eq, Option.some.injEq]
    split_ifs <;> omega
  have ht55 : evalInt env M₀ t55 = some (((if cx < nQ then (nQ - cx - 1) / 132 else 0) + 1 : ℕ) : ℤ) := by
    dsimp only [t55]
    rw [evalInt_add64 (bas := .s) ht54 (evalInt_const env M₀ 1), Option.some.injEq]
    split_ifs <;> omega
  have ht56 : HoldsIn env M₀ t56 := by
    apply evalVal_of_evalInt
    dsimp only [t56]
    have hmul := evalInt_mulLo64 (bas := .s) (evalInt_const env M₀ 132) ht54
    have hadd := evalInt_add64 (bas := .s) ht52 hmul
    set mVal : ℕ := if cx < nQ then (nQ - cx - 1) / 132 else 0
    have hmVal_hi : 132 * mVal ≤ nQ := by dsimp [mVal]; split_ifs <;> omega
    have hadd' : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t52
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 132) t54)) = some ((cx + 132 + 132 * mVal : ℕ) : ℤ) := by
      rw [hadd, Option.some.injEq]; omega
    rw [evalInt_setp_s64 (c := .le) hadd' (evalInt_const env M₀ 4294967295)
      (Int.natCast_nonneg _) (by omega) (by decide) (by decide), Option.some.injEq]
    simp only [Cmp.eval, decide_eq_true_eq]
    split_ifs <;> omega
  exact ⟨ht0, ht1, ht55, ht56⟩

private structure InnerState (sz : Sizes) (i : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv) (cx iter0 : ℕ) where
  hSq_pos : 0 < sz.Sq
  hSq_ne : sz.Sq < 2 ^ 32 - 1
  hq_lt : cx + iter0 * 132 < (sz.Sq + 1) / 2
  hr0_lt : (cx + iter0 * 132) * 2 < sz.Sq
  hr1_le : (cx + iter0 * 132) * 2 + 1 ≤ sz.Sq

private theorem eval_inner_kv_setup {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv}
    (F : PreFacts L M₀ sz i) {env : Var → Option (Val 𝕜)} {cx iter0 : ℕ}
    (hcx_lt : cx < 132)
    (hp0 : env (.param 0 .w32) = some (.int (sz.Sq : ℤ)))
    (hp4 : env (.param 4 .w32) = some (.int (sz.Skv : ℤ)))
    (hp16 : env (.param 16 .w64) = some (.int (pBase L 16 : ℤ)))
    (hp24 : env (.param 24 .w64) = some (.int (pBase L 24 : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int (cx : ℤ)))
    (hit0 : env (.iter 0) = some (.int (iter0 : ℤ)))
    (hgd_t1 : HoldsIn env M₀ t1)
    (hit0_lt : iter0 < (if cx < ((sz.Sq + 1) % 2 ^ 32) / 2 then (((sz.Sq + 1) % 2 ^ 32) / 2 - cx - 1) / 132 else 0) + 1) :
    let qBlk := cx + iter0 * 132
    let r0 := qBlk * 2
    let r1 := qBlk * 2 + 1
    let r1c := min r1 (sz.Sq - 1)
    let ks0 : ℕ := i.cu_seq_len_k_start ⟨r0, by
      have h0 := eval_outer_q_loop F hcx_lt hp0 hcx
      have h1 := evalInt_eq_one_of_holdsIn hgd_t1
      rw [h0.2.1, Option.some.injEq] at h1
      have hlt : cx < ((sz.Sq + 1) % 2 ^ 32) / 2 := by
        by_contra hc; simp only [hc, ↓reduceIte] at h1; omega
      have := F.hSq_lt; simp only [hlt, ↓reduceIte] at hit0_lt; omega⟩
    let ks1 : ℕ := i.cu_seq_len_k_start ⟨r1c, by
      have h0 := eval_outer_q_loop F hcx_lt hp0 hcx
      have h1 := evalInt_eq_one_of_holdsIn hgd_t1
      rw [h0.2.1, Option.some.injEq] at h1
      have hlt : cx < ((sz.Sq + 1) % 2 ^ 32) / 2 := by
        by_contra hc; simp only [hc, ↓reduceIte] at h1; omega
      have := F.hSq_lt; dsimp [r1c]; omega⟩
    let ke0 : ℕ := i.cu_seq_len_k_end ⟨r0, by
      have h0 := eval_outer_q_loop F hcx_lt hp0 hcx
      have h1 := evalInt_eq_one_of_holdsIn hgd_t1
      rw [h0.2.1, Option.some.injEq] at h1
      have hlt : cx < ((sz.Sq + 1) % 2 ^ 32) / 2 := by
        by_contra hc; simp only [hc, ↓reduceIte] at h1; omega
      have := F.hSq_lt; simp only [hlt, ↓reduceIte] at hit0_lt; omega⟩
    let ke1 : ℕ := i.cu_seq_len_k_end ⟨r1c, by
      have h0 := eval_outer_q_loop F hcx_lt hp0 hcx
      have h1 := evalInt_eq_one_of_holdsIn hgd_t1
      rw [h0.2.1, Option.some.injEq] at h1
      have hlt : cx < ((sz.Sq + 1) % 2 ^ 32) / 2 := by
        by_contra hc; simp only [hc, ↓reduceIte] at h1; omega
      have := F.hSq_lt; dsimp [r1c]; omega⟩
    let kStartAl : ℕ := (min ks0 ks1) / 4 * 4
    let kEndMax : ℕ := max ke0 ke1
    let nKV : ℕ := ((255 + kEndMax - kStartAl) % 2 ^ 32) / 256
    InnerState sz i cx iter0 ∧
    evalInt env M₀ t2 = some (qBlk : ℤ) ∧
    evalInt env M₀ t3 = some (r0 : ℤ) ∧
    evalInt env M₀ t5 = some (r0 : ℤ) ∧
    evalInt env M₀ t9 = some (r1 : ℤ) ∧
    evalInt env M₀ t10 = some (r1c : ℤ) ∧
    evalInt env M₀ t7 = some ((pBase L 16 + r0 * 4 : ℕ) : ℤ) ∧
    evalInt env M₀ t12 = some ((pBase L 16 + r1c * 4 : ℕ) : ℤ) ∧
    evalInt env M₀ t16 = some ((pBase L 24 + r0 * 4 : ℕ) : ℤ) ∧
    evalInt env M₀ t18 = some ((pBase L 24 + r1c * 4 : ℕ) : ℤ) ∧
    evalInt env M₀ t8 = some (ks0 : ℤ) ∧
    evalInt env M₀ t13 = some (ks1 : ℤ) ∧
    evalInt env M₀ t14 = some ((min ks0 ks1 : ℕ) : ℤ) ∧
    evalInt env M₀ t15 = some (kStartAl : ℤ) ∧
    evalInt env M₀ t17 = some (ke0 : ℤ) ∧
    evalInt env M₀ t19 = some (ke1 : ℤ) ∧
    evalInt env M₀ t20 = some (kEndMax : ℤ) ∧
    evalInt env M₀ t21 = some (nKV : ℤ) ∧
    evalInt env M₀ t22 = some (if nKV = 0 then 0 else 1) ∧
    evalInt env M₀ t23 = some (ks0 : ℤ) ∧
    evalInt env M₀ t24 = some (ks0 : ℤ) ∧
    evalInt env M₀ t353 = some (ks1 : ℤ) ∧
    evalInt env M₀ t354 = some (ks1 : ℤ) ∧
    evalInt env M₀ t48 = some (nKV : ℤ) ∧
    (nKV ≠ 0 → HoldsIn env M₀ t51) := by
  dsimp only
  have hout := eval_outer_q_loop F hcx_lt hp0 hcx
  have h1 := evalInt_eq_one_of_holdsIn hgd_t1
  rw [hout.2.1, Option.some.injEq] at h1
  have hcx_lt_nQ : cx < ((sz.Sq + 1) % 2 ^ 32) / 2 := by
    by_contra hc; simp only [hc, ↓reduceIte] at h1; omega
  have hSq_lt := F.hSq_lt
  have hSq_pos : 0 < sz.Sq := by omega
  have hSq_ne : sz.Sq < 2 ^ 32 - 1 := by omega
  have hnQ_eq : ((sz.Sq + 1) % 2 ^ 32) / 2 = (sz.Sq + 1) / 2 := by omega
  rw [hnQ_eq] at hcx_lt_nQ
  have hq_lt : cx + iter0 * 132 < (sz.Sq + 1) / 2 := by
    simp only [hnQ_eq, hcx_lt_nQ, ↓reduceIte] at hit0_lt; omega
  have hr0_lt : (cx + iter0 * 132) * 2 < sz.Sq := by omega
  have hr1_le : (cx + iter0 * 132) * 2 + 1 ≤ sz.Sq := by omega
  have hSt : InnerState sz i cx iter0 := ⟨hSq_pos, hSq_ne, hq_lt, hr0_lt, hr1_le⟩
  set qBlk := cx + iter0 * 132
  set r0 := qBlk * 2
  set r1 := qBlk * 2 + 1
  set r1c := min r1 (sz.Sq - 1)
  have hr1c_lt : r1c < sz.Sq := by dsimp [r1c]; omega
  set ks0 : ℕ := i.cu_seq_len_k_start ⟨r0, hr0_lt⟩
  set ks1 : ℕ := i.cu_seq_len_k_start ⟨r1c, hr1c_lt⟩
  set ke0 : ℕ := i.cu_seq_len_k_end ⟨r0, hr0_lt⟩
  set ke1 : ℕ := i.cu_seq_len_k_end ⟨r1c, hr1c_lt⟩
  have hv0 := F.hValid ⟨r0, hr0_lt⟩
  have hv1 := F.hValid ⟨r1c, hr1c_lt⟩
  have hSkv_lt := F.hSkv_lt
  have hks0_le : ks0 ≤ ke0 := hv0.1
  have hke0_le : ke0 ≤ sz.Skv := hv0.2.1
  have hks1_le : ks1 ≤ ke1 := hv1.1
  have hke1_le : ke1 ≤ sz.Skv := hv1.2.1
  set kStartAl : ℕ := (min ks0 ks1) / 4 * 4
  set kEndMax : ℕ := max ke0 ke1
  set nKV : ℕ := ((255 + kEndMax - kStartAl) % 2 ^ 32) / 256
  have hp0_e : evalInt env M₀ (.var (.param 0 .w32)) = some (sz.Sq : ℤ) := by simp [evalInt, SymTerm.evalVal, hp0]
  have hp4_e : evalInt env M₀ (.var (.param 4 .w32)) = some (sz.Skv : ℤ) := by simp [evalInt, SymTerm.evalVal, hp4]
  have hp16_e : evalInt env M₀ (.var (.param 16 .w64)) = some (pBase L 16 : ℤ) := by simp [evalInt, SymTerm.evalVal, hp16]
  have hp24_e : evalInt env M₀ (.var (.param 24 .w64)) = some (pBase L 24 : ℤ) := by simp [evalInt, SymTerm.evalVal, hp24]
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cx : ℤ) := by simp [evalInt, SymTerm.evalVal, hcx]
  have hit0_e : evalInt env M₀ (.var (.iter 0)) = some (iter0 : ℤ) := by simp [evalInt, SymTerm.evalVal, hit0]
  have ht2 : evalInt env M₀ t2 = some (qBlk : ℤ) := by
    dsimp only [t2]
    have hm := evalInt_mulLo32 (bas := .s) hit0_e (evalInt_const env M₀ 132)
    rw [evalInt_add32 (bas := .s) hcx_e hm, Option.some.injEq]
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; dsimp [qBlk]; omega
  have ht3 : evalInt env M₀ t3 = some (r0 : ℤ) := by
    dsimp only [t3]
    rw [evalInt_shl32 (k := 1) (by decide) ht2, Option.some.injEq]
    dsimp [r0]; omega
  have ht4 : evalInt env M₀ t4 = some ((sz.Sq - 1 : ℕ) : ℤ) := by
    dsimp only [t4]
    rw [evalInt_add32 (bas := .s) hp0_e (evalInt_const env M₀ 4294967295), Option.some.injEq]; omega
  have ht5 : evalInt env M₀ t5 = some (r0 : ℤ) := by
    dsimp only [t5]
    rw [evalInt_min_u32 ht3 ht4 (by omega) (by omega), Option.some.injEq]; omega
  have ht9 : evalInt env M₀ t9 = some (r1 : ℤ) := by
    dsimp only [t9]
    rw [evalInt_or32_b ht3 (evalInt_const env M₀ 1) (by omega) (by decide), Option.some.injEq]
    dsimp [r1, r0]
    have h1 := nat_or_1_even qBlk
    rw [show qBlk * 2 = 2 * qBlk by omega, h1]; omega
  have ht10 : evalInt env M₀ t10 = some (r1c : ℤ) := by
    dsimp only [t10]
    rw [evalInt_min_u32 ht9 ht4 (by omega) (by omega), Option.some.injEq]
  have ht6 : evalInt env M₀ t6 = some ((r0 * 4 : ℕ) : ℤ) := by
    dsimp only [t6]
    rw [evalInt_mulWide_u32 ht5 (show evalInt env M₀ (.const 4) = some ((4 : ℕ) : ℤ) from rfl), Option.some.injEq]; omega
  have ht11 : evalInt env M₀ t11 = some ((r1c * 4 : ℕ) : ℤ) := by
    dsimp only [t11]
    rw [evalInt_mulWide_u32 ht10 (show evalInt env M₀ (.const 4) = some ((4 : ℕ) : ℤ) from rfl), Option.some.injEq]; omega
  obtain ⟨hks0_bd, hks0_ld⟩ := F.hks ⟨r0, hr0_lt⟩
  obtain ⟨hks1_bd, hks1_ld⟩ := F.hks ⟨r1c, hr1c_lt⟩
  obtain ⟨hke0_bd, hke0_ld⟩ := F.hke ⟨r0, hr0_lt⟩
  obtain ⟨hke1_bd, hke1_ld⟩ := F.hke ⟨r1c, hr1c_lt⟩
  dsimp only at hks0_bd hks1_bd hke0_bd hke1_bd
  change M₀.load (pBase L 16 + r0 * 4) .w32 = some (.int (ks0 : ℤ)) at hks0_ld
  change M₀.load (pBase L 16 + r1c * 4) .w32 = some (.int (ks1 : ℤ)) at hks1_ld
  change M₀.load (pBase L 24 + r0 * 4) .w32 = some (.int (ke0 : ℤ)) at hke0_ld
  change M₀.load (pBase L 24 + r1c * 4) .w32 = some (.int (ke1 : ℤ)) at hke1_ld
  have hks0_lt : ks0 < 2 ^ 32 := lt_of_le_of_lt (le_trans hks0_le hke0_le) hSkv_lt
  have hks1_lt : ks1 < 2 ^ 32 := lt_of_le_of_lt (le_trans hks1_le hke1_le) hSkv_lt
  have hke0_lt : ke0 < 2 ^ 32 := lt_of_le_of_lt hke0_le hSkv_lt
  have hke1_lt : ke1 < 2 ^ 32 := lt_of_le_of_lt hke1_le hSkv_lt
  have ht7 : evalInt env M₀ t7 = some ((pBase L 16 + r0 * 4 : ℕ) : ℤ) := by
    dsimp only [t7]; rw [evalInt_add64 (bas := .s) hp16_e ht6, Option.some.injEq]; omega
  have ht12 : evalInt env M₀ t12 = some ((pBase L 16 + r1c * 4 : ℕ) : ℤ) := by
    dsimp only [t12]; rw [evalInt_add64 (bas := .s) hp16_e ht11, Option.some.injEq]; omega
  have ht16 : evalInt env M₀ t16 = some ((pBase L 24 + r0 * 4 : ℕ) : ℤ) := by
    dsimp only [t16]; rw [evalInt_add64 (bas := .s) hp24_e ht6, Option.some.injEq]; omega
  have ht18 : evalInt env M₀ t18 = some ((pBase L 24 + r1c * 4 : ℕ) : ℤ) := by
    dsimp only [t18]; rw [evalInt_add64 (bas := .s) hp24_e ht11, Option.some.injEq]; omega
  have ht8 : evalInt env M₀ t8 = some (ks0 : ℤ) := evalInt_initCell_w32 ht7 hks0_ld
  have ht13 : evalInt env M₀ t13 = some (ks1 : ℤ) := evalInt_initCell_w32 ht12 hks1_ld
  have ht17 : evalInt env M₀ t17 = some (ke0 : ℤ) := evalInt_initCell_w32 ht16 hke0_ld
  have ht19 : evalInt env M₀ t19 = some (ke1 : ℤ) := evalInt_initCell_w32 ht18 hke1_ld
  have ht14 : evalInt env M₀ t14 = some ((min ks0 ks1 : ℕ) : ℤ) := by
    dsimp only [t14]
    have hm1 := evalInt_min_u32 ht8 hp4_e hks0_lt hSkv_lt
    rw [show min ks0 sz.Skv = ks0 by omega] at hm1
    exact evalInt_min_u32 hm1 ht13 hks0_lt hks1_lt
  have ht15 : evalInt env M₀ t15 = some (kStartAl : ℤ) := by
    dsimp only [t15]
    rw [evalInt_and32_b ht14 (show evalInt env M₀ (.const 4294967292) = some ((4294967292 : ℕ) : ℤ) from rfl) (by omega) (by decide), Option.some.injEq]
    rw [nat_and_4294967292 (min ks0 ks1) (by omega)]
  have ht20 : evalInt env M₀ t20 = some (kEndMax : ℤ) := by
    dsimp only [t20]
    have hm0 := evalInt_min_u32 ht17 hp4_e hke0_lt hSkv_lt
    have hm1 := evalInt_min_u32 ht19 hp4_e hke1_lt hSkv_lt
    rw [show min ke0 sz.Skv = ke0 by omega] at hm0
    rw [show min ke1 sz.Skv = ke1 by omega] at hm1
    exact evalInt_max_u32 hm0 hm1 hke0_lt hke1_lt
  have ht21 : evalInt env M₀ t21 = some (nKV : ℤ) := by
    dsimp only [t21]
    have hs := evalInt_sub32 (bas := .s) (evalInt_const env M₀ 255) ht15
    have ha := evalInt_add32 (bas := .s) hs ht20
    have ha' : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
        (.app2 (.ibin .sub ⟨.s, .w32⟩) (.const 255) t15) t20) =
        some (((255 + kEndMax - kStartAl) % 2 ^ 32 : ℕ) : ℤ) := by
      rw [ha, Option.some.injEq]
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      have : kStartAl ≤ kEndMax := by dsimp [kStartAl, kEndMax]; omega
      omega
    rw [evalInt_shr32_u (k := 8) (by decide) ha', Option.some.injEq]
    dsimp [nKV]; omega
  have ht22 : evalInt env M₀ t22 = some (if nKV = 0 then 0 else 1) := by
    dsimp only [t22]
    rw [evalInt_pnot (evalInt_setp_s32 (c := .eq) ht21 (evalInt_const env M₀ 0)
      (Int.natCast_nonneg _) (by dsimp [nKV]; omega) (by decide) (by decide)), Option.some.injEq]
    simp only [Cmp.eval, decide_eq_true_eq]
    split_ifs <;> omega
  have ht23 : evalInt env M₀ t23 = some (ks0 : ℤ) :=
    evalInt_cvt_u32_u64 ht8 (Int.natCast_nonneg _) (by omega)
  have ht24 : evalInt env M₀ t24 = some (ks0 : ℤ) :=
    evalInt_cvt_u64_u32 ht23 (Int.natCast_nonneg _) (by omega)
  have ht353 : evalInt env M₀ t353 = some (ks1 : ℤ) :=
    evalInt_cvt_u32_u64 ht13 (Int.natCast_nonneg _) (by omega)
  have ht354 : evalInt env M₀ t354 = some (ks1 : ℤ) :=
    evalInt_cvt_u64_u32 ht353 (Int.natCast_nonneg _) (by omega)
  have hnKV_lt : nKV < 2 ^ 24 := by dsimp [nKV]; omega
  have ht46 : evalInt env M₀ t46 = some (nKV : ℤ) :=
    evalInt_cvt_u32_u64 ht21 (Int.natCast_nonneg _) (by omega)
  have ht47 : evalInt env M₀ t47 = some (((nKV : ℤ) - 1) % 2 ^ 64) :=
    evalInt_sub64 (bas := .s) ht46 (evalInt_const env M₀ 1)
  have ht48 : evalInt env M₀ t48 = some (nKV : ℤ) := by
    dsimp only [t48]
    rw [evalInt_add64 (bas := .s) ht47 (evalInt_const env M₀ 1), Option.some.injEq]
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; omega
  have ht51 : nKV ≠ 0 → HoldsIn env M₀ t51 := by
    intro hne
    apply evalVal_of_evalInt
    have ht47' : evalInt env M₀ t47 = some ((nKV - 1 : ℕ) : ℤ) := by
      rw [ht47, Option.some.injEq]; omega
    have hle1 : evalInt env M₀ (.app2 (.setp .le ⟨.s, .w64⟩) (.const 1) t46) = some 1 := by
      rw [evalInt_setp_s64 (c := .le) (evalInt_const env M₀ 1) ht46
        (by decide) (by decide) (Int.natCast_nonneg _) (by omega), Option.some.injEq]
      simp only [Cmp.eval, decide_eq_true_eq]; split_ifs <;> omega
    have hrem1 : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩)
        (.app2 (.ibin .rem ⟨.s, .w64⟩) t47 (.const 1)) (.const 0)) = some 1 := by
      have hr := evalInt_rem_s64 ht47' (evalInt_const env M₀ 1)
        (Int.natCast_nonneg _) (by omega) (by decide) (by decide)
      rw [Int.emod_one] at hr
      rw [evalInt_setp_s64 (c := .eq) hr (evalInt_const env M₀ 0)
        (by decide) (by decide) (by decide) (by decide), Option.some.injEq]
      simp [Cmp.eval]
    have ht49_1 : evalInt env M₀ t49 = some 1 := evalInt_pbin_and_intro hle1 hrem1
    have ht50_1 : evalInt env M₀ t50 = some 1 := by
      dsimp only [t50]
      have hm := evalInt_mulLo64 (bas := .s) (evalInt_const env M₀ 1) ht47'
      have ha := evalInt_add64 (bas := .s) (evalInt_const env M₀ 1) hm
      have ha' : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1)
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t47)) = some (nKV : ℤ) := by
        rw [ha, Option.some.injEq]; omega
      rw [evalInt_setp_s64 (c := .le) ha' (evalInt_const env M₀ 4294967295)
        (Int.natCast_nonneg _) (by omega) (by decide) (by decide), Option.some.injEq]
      simp only [Cmp.eval, decide_eq_true_eq]; split_ifs <;> omega
    exact evalInt_pbin_and_intro ht49_1 ht50_1
  exact ⟨hSt, ht2, ht3, ht5, ht9, ht10, ht7, ht12, ht16, ht18, ht8, ht13, ht14, ht15,
    ht17, ht19, ht20, ht21, ht22, ht23, ht24, ht353, ht354, ht48, ht51⟩

/-! ## 5. Writes Land, One Writer & Inactive-Element Preservation (All 16 Writes) -/

private def writeLoop : LoopSummary :=
  { depth := 1, trips := t48, tripsHold := t51, site := 569, entry := t22, outers := [(422, t55, t56)] }

/-- Key 32-bit no-wrap lemma: whenever `kStartAl + iter1 * 256 + off` satisfies `ks ≤ val < ke`
(mod `2^32`) inside the KV-block loop (`iter1 < nKV`, `off < 256`), the 32-bit sum did NOT wrap
past `2^32`. -/
private theorem kv_col_no_wrap {kStartAl ks ke kEndMax iter1 off : ℕ}
    (hkStart_le : kStartAl ≤ ks) (hks_le : ks ≤ ke) (hke_le : ke ≤ kEndMax)
    (hkEnd_lt : kEndMax < 2 ^ 32) (hoff : off < 256)
    (hnKV_pos : 0 < ((255 + kEndMax - kStartAl) % 2 ^ 32) / 256)
    (hit1 : iter1 < ((255 + kEndMax - kStartAl) % 2 ^ 32) / 256)
    (hge : ks ≤ (kStartAl + iter1 * 256 + off) % 2 ^ 32) :
    kStartAl + iter1 * 256 + off < 2 ^ 32 := by
  by_cases hsum : 255 + kEndMax - kStartAl < 2 ^ 32
  · have hmod : (255 + kEndMax - kStartAl) % 2 ^ 32 = 255 + kEndMax - kStartAl :=
      Nat.mod_eq_of_lt hsum
    rw [hmod] at hit1
    have hupper : kStartAl + iter1 * 256 + off < 2 ^ 32 + kStartAl := by omega
    by_contra hwrap
    have hmod2 : (kStartAl + iter1 * 256 + off) % 2 ^ 32 = kStartAl + iter1 * 256 + off - 2 ^ 32 := by
      omega
    omega
  · have hmod : (255 + kEndMax - kStartAl) % 2 ^ 32 < 255 := by omega
    omega

/-- Decodes any of the 16 writes (`wg ∈ {0,1,2,3}`, `rowOff ∈ {0,1}`, `colOff ∈ {0,8}`):
returns exact `(row, col, addr)` and proves `col < ke - ks ≤ L ≤ stride_logits` and
`row ≤ Sq` (with `row < Sq` when `rowOff = 0`, and `row = Sq` only on odd `Sq` padding). -/
private theorem eval_write_common {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {cuts : CutVal}
    (F : PreFacts L M₀ sz i) {cid : Dim3} {t iter0 iter1 box : ℕ}
    (hcx_lt : cid.x < 132) (ht_lt : t < 640)
    (hout : LoopSummary.InOuterLoops (some writeLoop) (cutThreadEnv cuts L cid t) M₀ [iter0])
    (hit1 : LoopSummary.InIteration (some writeLoop)
      (LoopSummary.bindOuters (cutThreadEnv cuts L cid t) [iter0] 0) M₀ iter1)
    {wg rowOff colOff : ℕ} {gdMain gdWg addrT rowT colT : SymTerm}
    (hwg_lt : wg < 4)
    (hgd_main : gdMain = if rowOff = 0 then (if colOff = 0 then t31 else t213)
      else (if colOff = 0 then t356 else t512))
    (hgd_wg : gdWg = if wg = 0 then t35 else if wg = 1 then t649 else if wg = 2 then t1170 else t1691)
    (haddr_eq : addrT = if rowOff = 0 then (if colOff = 0 then t39 else t214)
      else (if colOff = 0 then t358 else t513))
    (hrow_eq : rowT = if rowOff = 0 then t40 else t359)
    (hcol_eq : colT = if rowOff = 0 then (if colOff = 0 then t45 else t217)
      else (if colOff = 0 then t360 else t514))
    (hrowOff : rowOff = 0 ∨ rowOff = 1) (hcolOff : colOff = 0 ∨ colOff = 8)
    (hgd : HoldsIn (cutNestedIterBoxEnv cuts L cid t (some writeLoop) [iter0] iter1 none box) M₀
      (.app2 (.pbin .and) gdMain gdWg)) :
    let env := cutNestedIterBoxEnv cuts L cid t (some writeLoop) [iter0] iter1 none box
    let qBlk := cid.x + iter0 * 132
    let row := qBlk * 2 + rowOff
    let rC := min row (sz.Sq - 1)
    ∃ (hrC : rC < sz.Sq) (col : ℕ),
      (rowOff = 0 → row < sz.Sq) ∧
      row ≤ sz.Sq ∧
      row < (sz.Sq + 1) / 2 * 2 ∧
      col < i.cu_seq_len_k_end ⟨rC, hrC⟩ - i.cu_seq_len_k_start ⟨rC, hrC⟩ ∧
      col < sz.L ∧
      col < pU32 L 8 ∧
      evalInt env M₀ rowT = some (row : ℤ) ∧
      evalInt env M₀ colT = some (col : ℤ) ∧
      evalInt env M₀ addrT = some (((pBase L 32 : ℤ) + ((row : ℤ) * pU32 L 8 + col) * 4) % 2 ^ 64) := by
  set env := cutNestedIterBoxEnv cuts L cid t (some writeLoop) [iter0] iter1 none box
  obtain ⟨hgd_m, hgd_w⟩ := holdsIn_pbin_and_elim hgd
  -- Extract `t < 512` from `gdWg`
  have ht_lt512 : t < 512 := by
    have htid_e : evalInt env M₀ (.var .tid) = some (t : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv]
    have ht33 : HoldsIn env M₀ t33 := by
      rcases (show wg = 0 ∨ wg = 1 ∨ wg = 2 ∨ wg = 3 by omega) with rfl | rfl | rfl | rfl <;>
        (subst hgd_wg; exact (holdsIn_pbin_and_elim hgd_w).1)
    have hle511 := (holdsIn_pbin_and_elim ht33).2
    have h1 := evalInt_eq_one_of_holdsIn hle511
    rw [evalInt_pnot (evalInt_setp_u32 (c := .gt) htid_e (evalInt_const env M₀ 511)), Option.some.injEq] at h1
    simp only [Cmp.eval, decide_eq_true_eq] at h1
    by_contra hnot; simp [show (511 : ℤ) < t by omega] at h1
  -- Extract `t1` from `gdMain`
  have hgd_t1 : HoldsIn env M₀ t1 := by
    rcases hrowOff with rfl | rfl <;> rcases hcolOff with rfl | rfl <;>
      (subst hgd_main; exact (holdsIn_pbin_and_elim hgd_m).1)
  have hp0_t : cutThreadEnv cuts L cid t (.param 0 .w32) = some (.int (sz.Sq : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload_0]
  have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv]
  have hout_t := eval_outer_q_loop F hcx_lt hp0_t hcx_t
  have hit0_lt : iter0 < (if cid.x < ((sz.Sq + 1) % 2 ^ 32) / 2
      then (((sz.Sq + 1) % 2 ^ 32) / 2 - cid.x - 1) / 132 else 0) + 1 := by
    dsimp only [LoopSummary.InOuterLoops, writeLoop] at hout
    obtain ⟨⟨n0, hn0, h0⟩, _⟩ := hout
    rw [hout_t.2.2.1, Option.some.injEq] at hn0; subst hn0; exact_mod_cast h0
  have hp0_e : env (.param 0 .w32) = some (.int (sz.Sq : ℤ)) := by
    simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, hp0_t]
  have hp4_e : env (.param 4 .w32) = some (.int (sz.Skv : ℤ)) := by
    simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop,
      cutThreadEnv, withCutVal, threadEnv, F.hload_4]
  have hp8_e : evalInt env M₀ (.var (.param 8 .w32)) = some (pU32 L 8 : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
      LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, F.hload_8]
  have hp16_e : env (.param 16 .w64) = some (.int (pBase L 16 : ℤ)) := by
    simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop,
      cutThreadEnv, withCutVal, threadEnv, F.hload_16]
  have hp24_e : env (.param 24 .w64) = some (.int (pBase L 24 : ℤ)) := by
    simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop,
      cutThreadEnv, withCutVal, threadEnv, F.hload_24]
  have hp32_e : evalInt env M₀ (.var (.param 32 .w64)) = some (pBase L 32 : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
      LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, F.hload_32]
  have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, hcx_t]
  have hit0_e : env (.iter 0) = some (.int (iter0 : ℤ)) := by
    simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop]
  have hit1_e : evalInt env M₀ (.var (.iter 1)) = some (iter1 : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
      LoopSummary.bindOuters, writeLoop]
  have htid_e : evalInt env M₀ (.var .tid) = some (t : ℤ) := by
    simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
      LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv]
  have hIn := eval_inner_kv_setup F hcx_lt hp0_e hp4_e hp16_e hp24_e hcx_e hit0_e hgd_t1 hit0_lt
  obtain ⟨hSt, ht2, ht3, ht5, ht9, ht10, _, _, _, _, ht8, ht13, ht14, ht15,
    ht17, ht19, ht20, ht21, ht22, ht23, ht24, ht353, ht354, ht48, _⟩ := hIn
  -- Inner iteration bound `iter1 < nKV`
  have hIn_outer := eval_inner_kv_setup F hcx_lt
    (env := LoopSummary.bindOuters (cutThreadEnv cuts L cid t) [iter0] 0)
    (by simp [LoopSummary.bindOuters, hp0_t])
    (by simp [LoopSummary.bindOuters, cutThreadEnv, withCutVal, threadEnv, F.hload_4])
    (by simp [LoopSummary.bindOuters, cutThreadEnv, withCutVal, threadEnv, F.hload_16])
    (by simp [LoopSummary.bindOuters, cutThreadEnv, withCutVal, threadEnv, F.hload_24])
    (by simp [LoopSummary.bindOuters, hcx_t])
    (by simp [LoopSummary.bindOuters])
    (by
      have h0_e := eval_outer_q_loop F hcx_lt hp0_e hcx_e
      have h1_e := evalInt_eq_one_of_holdsIn hgd_t1
      rw [h0_e.2.1, Option.some.injEq] at h1_e
      have hcx_lt_nQ : cid.x < ((sz.Sq + 1) % 2 ^ 32) / 2 := by
        by_contra hc; simp at h1_e; omega
      have h0 := eval_outer_q_loop F hcx_lt (env := LoopSummary.bindOuters (cutThreadEnv cuts L cid t) [iter0] 0)
        (by simp [LoopSummary.bindOuters, hp0_t]) (by simp [LoopSummary.bindOuters, hcx_t])
      apply evalVal_of_evalInt; rw [h0.2.1, if_pos hcx_lt_nQ])
    hit0_lt
  set qBlk := cid.x + iter0 * 132
  set r0 := qBlk * 2
  set r1 := qBlk * 2 + 1
  set r1c := min r1 (sz.Sq - 1)
  have hr0_lt : r0 < sz.Sq := hSt.hr0_lt
  have hr1_le : r1 ≤ sz.Sq := hSt.hr1_le
  have hr1c_lt : r1c < sz.Sq := by dsimp [r1c]; have := hSt.hSq_pos; omega
  set ks0 : ℕ := i.cu_seq_len_k_start ⟨r0, hr0_lt⟩
  set ks1 : ℕ := i.cu_seq_len_k_start ⟨r1c, hr1c_lt⟩
  set ke0 : ℕ := i.cu_seq_len_k_end ⟨r0, hr0_lt⟩
  set ke1 : ℕ := i.cu_seq_len_k_end ⟨r1c, hr1c_lt⟩
  set kStartAl : ℕ := (min ks0 ks1) / 4 * 4
  set kEndMax : ℕ := max ke0 ke1
  set nKV : ℕ := ((255 + kEndMax - kStartAl) % 2 ^ 32) / 256
  have hit1_lt : iter1 < nKV := by
    dsimp only [LoopSummary.InIteration, writeLoop] at hit1
    obtain ⟨n1, hn1, hlt1⟩ := hit1
    have ht48_o := hIn_outer.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [ht48_o, Option.some.injEq] at hn1; subst hn1; exact_mod_cast hlt1
  have hnKV_pos : 0 < nKV := by omega
  -- Evaluate thread coordinate `t26 = t / 32 < 16`, `t28 = (t % 32) / 4 < 8`
  have ht25 : evalInt env M₀ t25 = some ((t / 32 * 32 : ℕ) : ℤ) := by
    dsimp only [t25]
    have hs1 := evalInt_shr32_u (k := 5) (by decide) htid_e
    rw [show (5 : ℤ).toNat = 5 from rfl] at hs1
    rw [show ((t / 2 ^ 5 : ℕ) : ℤ) % 2 ^ 32 = ((t / 32 : ℕ) : ℤ) by omega] at hs1
    have hs2 := evalInt_shl32 (bas := .u) (k := 5) (by decide) hs1
    rw [show (5 : ℤ).toNat = 5 from rfl] at hs2
    rw [show (((t / 32 : ℕ) : ℤ) * 2 ^ 5) % 2 ^ 32 = ((t / 32 * 32 : ℕ) : ℤ) by omega] at hs2
    rw [evalInt_and32_b hs2 (evalInt_const env M₀ 480) (by omega) (by decide), Option.some.injEq]
    rw [nat_and_480 (t / 32 * 32) (by omega) (by omega)]
  have ht26 : evalInt env M₀ t26 = some ((t / 32 : ℕ) : ℤ) := by
    dsimp only [t26]
    rw [evalInt_shr32_u (k := 5) (by decide) ht25, show (5 : ℤ).toNat = 5 from rfl, Option.some.injEq]; omega
  have ht28 : evalInt env M₀ t28 = some (((t % 32) / 4 : ℕ) : ℤ) := by
    dsimp only [t28]
    have hrem := evalInt_rem_u32 (vb := 32) htid_e (evalInt_const env M₀ 32) (by omega) (by decide)
    rw [evalInt_shr32_u (k := 2) (by decide) hrem, show (2 : ℤ).toNat = 2 from rfl, Option.some.injEq]; omega
  -- Evaluate `t27`, `t29`, `t211`, `t36`, `t37`, `t41`, `t42`, `t43`, `t44`, `t215`, `t216`
  have ht27_raw : evalInt env M₀ t27 = some (((kStartAl + (t / 32) * 16 + iter1 * 256 : ℕ) : ℤ) % 2 ^ 32) := by
    dsimp only [t27]
    have hsh1 := evalInt_shl32 (bas := .b) (k := 4) (by decide) ht26
    have ha1 := evalInt_add32 (bas := .s) ht15 hsh1
    have hm1 := evalInt_mulLo32 (bas := .s) hit1_e (evalInt_const env M₀ 1)
    have hsh2 := evalInt_shl32 (bas := .b) (k := 8) (by decide) hm1
    rw [evalInt_add32 (bas := .s) ha1 hsh2, Option.some.injEq]
    simp only [int_add_mod_left, int_add_mod_right, int_mul_mod_left, int_mul_mod_right,
      show (4 : ℤ).toNat = 4 from rfl, show (8 : ℤ).toNat = 8 from rfl]
    congr 1; push_cast; ring
  have ht29_raw : evalInt env M₀ t29 =
      some (((kStartAl + iter1 * 256 + ((t / 32) * 16 + (t % 32) / 4) : ℕ) : ℤ) % 2 ^ 32) := by
    dsimp only [t29]
    rw [evalInt_add32 (bas := .s) ht27_raw ht28, Option.some.injEq]
    simp only [int_add_mod_left, int_add_mod_right]
    congr 1; push_cast; ring
  have ht211_raw : evalInt env M₀ t211 =
      some (((kStartAl + iter1 * 256 + ((t / 32) * 16 + (t % 32) / 4 + 8) : ℕ) : ℤ) % 2 ^ 32) := by
    dsimp only [t211]
    rw [evalInt_add32 (bas := .s) ht29_raw (evalInt_const env M₀ 8), Option.some.injEq, int_add_mod_left]
    congr 1
  have hv0 := F.hValid ⟨r0, hr0_lt⟩
  have hv1 := F.hValid ⟨r1c, hr1c_lt⟩
  have hSkv_lt := F.hSkv_lt
  have hStr_lt := F.hStr_lt
  have hL_le_str := F.hL_le_str
  have hks0_le : ks0 ≤ ke0 := hv0.1
  have hke0_le : ke0 ≤ sz.Skv := hv0.2.1
  have hke0_sub : ke0 - ks0 ≤ sz.L := hv0.2.2
  have hks1_le : ks1 ≤ ke1 := hv1.1
  have hke1_le : ke1 ≤ sz.Skv := hv1.2.1
  have hke1_sub : ke1 - ks1 ≤ sz.L := hv1.2.2
  have ht14' : evalInt env M₀ t14 = some ((min ks0 ks1 : ℕ) : ℤ) := ht14
  have ht40_e : evalInt env M₀ t40 = some (r0 : ℤ) :=
    evalInt_cvt_u32_u64 ht3 (Int.natCast_nonneg _) (by have := F.hSq_lt; omega)
  have ht359_e : evalInt env M₀ t359 = some (r1 : ℤ) :=
    evalInt_cvt_u32_u64 ht9 (Int.natCast_nonneg _) (by have := F.hSq_lt; omega)
  have ht36_e : evalInt env M₀ t36 = some (((t % 32) / 4 : ℕ) : ℤ) :=
    evalInt_cvt_u32_u64 ht28 (Int.natCast_nonneg _) (by omega)
  have ht41_e : evalInt env M₀ t41 = some (((t / 32) * 16 : ℕ) : ℤ) := by
    dsimp only [t41]
    have h64 := evalInt_cvt_u32_u64 ht26 (Int.natCast_nonneg _) (by omega)
    rw [evalInt_mulLo64 (bas := .s) h64 (evalInt_const env M₀ 16), Option.some.injEq]; omega
  have ht42_e : evalInt env M₀ t42 = some ((iter1 * 256 : ℕ) : ℤ) := by
    dsimp only [t42]
    have h64 := evalInt_cvt_u32_u64 hit1_e (Int.natCast_nonneg _) (by dsimp [nKV] at hit1_lt; omega)
    rw [evalInt_mulLo64 (bas := .s) h64 (evalInt_const env M₀ 256), Option.some.injEq]
    dsimp [nKV] at hit1_lt; omega
  have ht43_e : evalInt env M₀ t43 = some (kStartAl : ℤ) := by
    dsimp only [t43]
    have h64 := evalInt_cvt_u32_u64 ht14' (Int.natCast_nonneg _) (by omega)
    have hd := evalInt_div_u64 h64 (evalInt_const env M₀ 4) (by omega) (by decide)
    rw [evalInt_mulLo64 (bas := .s) hd (evalInt_const env M₀ 4), Option.some.injEq]
    dsimp [kStartAl]; omega
  have ht44_e : evalInt env M₀ t44 =
      some ((kStartAl + iter1 * 256 + ((t / 32) * 16 + (t % 32) / 4) : ℕ) : ℤ) := by
    dsimp only [t44]
    have h1 := evalInt_add64 (bas := .s) ht41_e ht36_e
    have h2 := evalInt_add64 (bas := .s) h1 ht42_e
    have h3 := evalInt_add64 (bas := .s) h2 ht43_e
    rw [h3, Option.some.injEq]
    simp only [int_add_mod_left, int_add_mod_right]
    have : iter1 < 2 ^ 24 := by dsimp [nKV] at hit1_lt; omega
    have : kStartAl < 2 ^ 32 := by dsimp [kStartAl]; omega
    have : (kStartAl + iter1 * 256 + ((t / 32) * 16 + (t % 32) / 4) : ℕ) < 2 ^ 64 := by omega
    rw [show (((t / 32) * 16 : ℕ) : ℤ) + (((t % 32) / 4 : ℕ) : ℤ) + ((iter1 * 256 : ℕ) : ℤ) + (kStartAl : ℤ) =
      ((kStartAl + iter1 * 256 + ((t / 32) * 16 + (t % 32) / 4) : ℕ) : ℤ) by push_cast; ring]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast this)
  have ht216_e : evalInt env M₀ t216 =
      some ((kStartAl + iter1 * 256 + ((t / 32) * 16 + (t % 32) / 4 + 8) : ℕ) : ℤ) := by
    dsimp only [t216, t215]
    have h1 := evalInt_add64 (bas := .s) (evalInt_const env M₀ 8) ht41_e
    have h2 := evalInt_add64 (bas := .s) h1 ht36_e
    have h3 := evalInt_add64 (bas := .s) h2 ht42_e
    have h4 := evalInt_add64 (bas := .s) h3 ht43_e
    rw [h4, Option.some.injEq]
    simp only [int_add_mod_left, int_add_mod_right]
    have : iter1 < 2 ^ 24 := by dsimp [nKV] at hit1_lt; omega
    have : kStartAl < 2 ^ 32 := by dsimp [kStartAl]; omega
    have : (kStartAl + iter1 * 256 + ((t / 32) * 16 + (t % 32) / 4 + 8) : ℕ) < 2 ^ 64 := by omega
    rw [show (8 : ℤ) + (((t / 32) * 16 : ℕ) : ℤ) + (((t % 32) / 4 : ℕ) : ℤ) + ((iter1 * 256 : ℕ) : ℤ) + (kStartAl : ℤ) =
      ((kStartAl + iter1 * 256 + ((t / 32) * 16 + (t % 32) / 4 + 8) : ℕ) : ℤ) by push_cast; ring]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast this)
  -- Split into the 4 `(rowOff, colOff)` cases cleanly
  rcases hrowOff with rfl | rfl <;> rcases hcolOff with rfl | rfl
  · -- Case `rowOff = 0, colOff = 0` (`t31`, `t39`, `t40`, `t45`)
    subst hgd_main haddr_eq hrow_eq hcol_eq
    have hgd_bounds := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd_m).2).2
    obtain ⟨hnot_gt, hnot_ge⟩ := evalInt_pbin_or_elim_ne_one hgd_bounds
      (evalInt_setp_u32 (c := .gt) ht24 ht29_raw) (evalInt_setp_u32 (c := .ge) ht29_raw ht17)
    simp only [Cmp.eval, decide_eq_true_eq, ne_eq] at hnot_gt hnot_ge
    set kIdx := kStartAl + iter1 * 256 + ((t / 32) * 16 + (t % 32) / 4)
    have hge_mod : ks0 ≤ kIdx % 2 ^ 32 := by
      by_contra hc; simp [show ((kIdx : ℤ) % 2 ^ 32) < (ks0 : ℤ) by omega] at hnot_gt; omega
    have hlt_mod : kIdx % 2 ^ 32 < ke0 := by
      by_contra hc; simp [show (ke0 : ℤ) ≤ ((kIdx : ℤ) % 2 ^ 32) by omega] at hnot_ge; omega
    have hnowrap : kIdx < 2 ^ 32 := kv_col_no_wrap (by dsimp [kStartAl]; omega) hks0_le
      (by dsimp [kEndMax]; omega) (by dsimp [kEndMax]; omega) (by omega) hnKV_pos hit1_lt hge_mod
    have hkIdx_ge : ks0 ≤ kIdx := by omega
    have hkIdx_lt : kIdx < ke0 := by omega
    have ht27_exact : evalInt env M₀ t27 = some ((kStartAl + (t / 32) * 16 + iter1 * 256 : ℕ) : ℤ) := by
      rw [ht27_raw, Option.some.injEq]; dsimp [kIdx] at hnowrap; omega
    have ht37_e : evalInt env M₀ t37 = some (kIdx : ℤ) := by
      dsimp only [t37]
      have h27 := evalInt_cvt_u32_u64 ht27_exact (Int.natCast_nonneg _) (by dsimp [kIdx] at hnowrap; omega)
      rw [evalInt_add64 (bas := .s) h27 ht36_e, Option.some.injEq]; dsimp [kIdx]; omega
    have hrC_eq : min (qBlk * 2 + 0) (sz.Sq - 1) = r0 := by dsimp [r0]; omega
    have hrC : min (qBlk * 2 + 0) (sz.Sq - 1) < sz.Sq := by rw [hrC_eq]; exact hr0_lt
    set col := kIdx - ks0
    have hcol_lt_diff : col < i.cu_seq_len_k_end ⟨min (qBlk * 2 + 0) (sz.Sq - 1), hrC⟩ -
        i.cu_seq_len_k_start ⟨min (qBlk * 2 + 0) (sz.Sq - 1), hrC⟩ := by
      have hfin : (⟨min (qBlk * 2 + 0) (sz.Sq - 1), hrC⟩ : Fin sz.Sq) = ⟨r0, hr0_lt⟩ := Fin.ext hrC_eq
      rw [hfin]; dsimp [col, ks0, ke0]; omega
    have hcol_lt_L : col < sz.L := by dsimp [col]; omega
    have hcol_lt_str : col < pU32 L 8 := lt_of_lt_of_le hcol_lt_L hL_le_str
    have ht45_e : evalInt env M₀ t45 = some (col : ℤ) := by
      dsimp only [t45]
      rw [evalInt_sub64 (bas := .s) ht44_e ht23, Option.some.injEq]; dsimp [col, kIdx]; omega
    have ht39_e : evalInt env M₀ t39 =
        some (((pBase L 32 : ℤ) + (((qBlk * 2 + 0 : ℕ) : ℤ) * pU32 L 8 + col) * 4) % 2 ^ 64) := by
      dsimp only [t39, t38]
      have hmw := evalInt_mulWide_u32 ht3 hp8_e
      have ha := evalInt_add64 (bas := .s) ht37_e hmw
      have hs := evalInt_sub64 (bas := .s) ha ht23
      have hsh := evalInt_shl64 (bas := .b) (k := 2) (by decide) hs
      rw [evalInt_add64 (bas := .s) hp32_e hsh, Option.some.injEq]
      simp only [int_add_mod_left, int_add_mod_right, int_sub_mod_left, int_mul_mod_left, int_mul_mod_right,
        show (2 : ℤ).toNat = 2 from rfl]
      have hcol_z : (col : ℤ) = (kIdx : ℤ) - (ks0 : ℤ) := by dsimp [col]; omega
      congr 1; dsimp [r0]; push_cast; linarith
    exact ⟨hrC, col, fun _ => hr0_lt, by omega, by have := hSt.hq_lt; omega,
      hcol_lt_diff, hcol_lt_L, hcol_lt_str, ht40_e, ht45_e, ht39_e⟩
  · -- Case `rowOff = 0, colOff = 8` (`t213`, `t214`, `t40`, `t217`)
    subst hgd_main haddr_eq hrow_eq hcol_eq
    have hgd_bounds := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd_m).2).2
    obtain ⟨hnot_gt, hnot_ge⟩ := evalInt_pbin_or_elim_ne_one hgd_bounds
      (evalInt_setp_u32 (c := .gt) ht24 ht211_raw) (evalInt_setp_u32 (c := .ge) ht211_raw ht17)
    simp only [Cmp.eval, decide_eq_true_eq, ne_eq] at hnot_gt hnot_ge
    set kIdx := kStartAl + iter1 * 256 + ((t / 32) * 16 + (t % 32) / 4 + 8)
    have hge_mod : ks0 ≤ kIdx % 2 ^ 32 := by
      by_contra hc; simp [show ((kIdx : ℤ) % 2 ^ 32) < (ks0 : ℤ) by omega] at hnot_gt; omega
    have hlt_mod : kIdx % 2 ^ 32 < ke0 := by
      by_contra hc; simp [show (ke0 : ℤ) ≤ ((kIdx : ℤ) % 2 ^ 32) by omega] at hnot_ge; omega
    have hnowrap : kIdx < 2 ^ 32 := kv_col_no_wrap (by dsimp [kStartAl]; omega) hks0_le
      (by dsimp [kEndMax]; omega) (by dsimp [kEndMax]; omega) (by omega) hnKV_pos hit1_lt hge_mod
    have hkIdx_ge : ks0 ≤ kIdx := by omega
    have hkIdx_lt : kIdx < ke0 := by omega
    have ht27_exact : evalInt env M₀ t27 = some ((kStartAl + (t / 32) * 16 + iter1 * 256 : ℕ) : ℤ) := by
      rw [ht27_raw, Option.some.injEq]; dsimp [kIdx] at hnowrap; omega
    have ht37_e : evalInt env M₀ t37 = some ((kIdx - 8 : ℕ) : ℤ) := by
      dsimp only [t37]
      have h27 := evalInt_cvt_u32_u64 ht27_exact (Int.natCast_nonneg _) (by dsimp [kIdx] at hnowrap; omega)
      rw [evalInt_add64 (bas := .s) h27 ht36_e, Option.some.injEq]; dsimp [kIdx]; omega
    have hrC_eq : min (qBlk * 2 + 0) (sz.Sq - 1) = r0 := by dsimp [r0]; omega
    have hrC : min (qBlk * 2 + 0) (sz.Sq - 1) < sz.Sq := by rw [hrC_eq]; exact hr0_lt
    set col := kIdx - ks0
    have hcol_lt_diff : col < i.cu_seq_len_k_end ⟨min (qBlk * 2 + 0) (sz.Sq - 1), hrC⟩ -
        i.cu_seq_len_k_start ⟨min (qBlk * 2 + 0) (sz.Sq - 1), hrC⟩ := by
      have hfin : (⟨min (qBlk * 2 + 0) (sz.Sq - 1), hrC⟩ : Fin sz.Sq) = ⟨r0, hr0_lt⟩ := Fin.ext hrC_eq
      rw [hfin]; dsimp [col, ks0, ke0]; omega
    have hcol_lt_L : col < sz.L := by dsimp [col]; omega
    have hcol_lt_str : col < pU32 L 8 := lt_of_lt_of_le hcol_lt_L hL_le_str
    have ht217_e : evalInt env M₀ t217 = some (col : ℤ) := by
      dsimp only [t217]
      rw [evalInt_sub64 (bas := .s) ht216_e ht23, Option.some.injEq]; dsimp [col, kIdx]; omega
    have ht214_e : evalInt env M₀ t214 =
        some (((pBase L 32 : ℤ) + (((qBlk * 2 + 0 : ℕ) : ℤ) * pU32 L 8 + col) * 4) % 2 ^ 64) := by
      dsimp only [t214, t39, t38]
      have hmw := evalInt_mulWide_u32 ht3 hp8_e
      have ha := evalInt_add64 (bas := .s) ht37_e hmw
      have hs := evalInt_sub64 (bas := .s) ha ht23
      have hsh := evalInt_shl64 (bas := .b) (k := 2) (by decide) hs
      have ha2 := evalInt_add64 (bas := .s) hp32_e hsh
      rw [evalInt_add64 (bas := .b) ha2 (evalInt_const env M₀ 32), Option.some.injEq]
      rw [Int.add_emod, Int.emod_emod, Int.add_emod (pBase L 32 : ℤ), Int.emod_emod,
        Int.mul_emod, Int.emod_emod, Int.sub_emod, Int.emod_emod,
        Int.add_emod ((kIdx - 8 : ℕ) : ℤ), Int.emod_emod,
        ← Int.add_emod ((kIdx - 8 : ℕ) : ℤ), ← Int.sub_emod, ← Int.mul_emod,
        ← Int.add_emod (pBase L 32 : ℤ), ← Int.add_emod]
      have hk8 : ((kIdx - 8 : ℕ) : ℤ) + 8 = (kIdx : ℤ) := by dsimp [kIdx]; omega
      have hcol_z : (col : ℤ) = (kIdx : ℤ) - (ks0 : ℤ) := by dsimp [col]; omega
      congr 1; dsimp [r0]; push_cast; linarith
    exact ⟨hrC, col, fun _ => hr0_lt, by omega, by have := hSt.hq_lt; omega,
      hcol_lt_diff, hcol_lt_L, hcol_lt_str, ht40_e, ht217_e, ht214_e⟩
  · -- Case `rowOff = 1, colOff = 0` (`t356`, `t358`, `t359`, `t360`)
    subst hgd_main haddr_eq hrow_eq hcol_eq
    have hgd_bounds := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd_m).2).2
    obtain ⟨hnot_gt, hnot_ge⟩ := evalInt_pbin_or_elim_ne_one hgd_bounds
      (evalInt_setp_u32 (c := .gt) ht354 ht29_raw) (evalInt_setp_u32 (c := .ge) ht29_raw ht19)
    simp only [Cmp.eval, decide_eq_true_eq, ne_eq] at hnot_gt hnot_ge
    set kIdx := kStartAl + iter1 * 256 + ((t / 32) * 16 + (t % 32) / 4)
    have hge_mod : ks1 ≤ kIdx % 2 ^ 32 := by
      by_contra hc; simp [show ((kIdx : ℤ) % 2 ^ 32) < (ks1 : ℤ) by omega] at hnot_gt; omega
    have hlt_mod : kIdx % 2 ^ 32 < ke1 := by
      by_contra hc; simp [show (ke1 : ℤ) ≤ ((kIdx : ℤ) % 2 ^ 32) by omega] at hnot_ge; omega
    have hnowrap : kIdx < 2 ^ 32 := kv_col_no_wrap (by dsimp [kStartAl]; omega) hks1_le
      (by dsimp [kEndMax]; omega) (by dsimp [kEndMax]; omega) (by omega) hnKV_pos hit1_lt hge_mod
    have hkIdx_ge : ks1 ≤ kIdx := by omega
    have hkIdx_lt : kIdx < ke1 := by omega
    have ht27_exact : evalInt env M₀ t27 = some ((kStartAl + (t / 32) * 16 + iter1 * 256 : ℕ) : ℤ) := by
      rw [ht27_raw, Option.some.injEq]; dsimp [kIdx] at hnowrap; omega
    have ht37_e : evalInt env M₀ t37 = some (kIdx : ℤ) := by
      dsimp only [t37]
      have h27 := evalInt_cvt_u32_u64 ht27_exact (Int.natCast_nonneg _) (by dsimp [kIdx] at hnowrap; omega)
      rw [evalInt_add64 (bas := .s) h27 ht36_e, Option.some.injEq]; dsimp [kIdx]; omega
    set col := kIdx - ks1
    have hcol_lt_diff : col < i.cu_seq_len_k_end ⟨r1c, hr1c_lt⟩ - i.cu_seq_len_k_start ⟨r1c, hr1c_lt⟩ := by
      dsimp [col, ks1, ke1]; omega
    have hcol_lt_L : col < sz.L := by dsimp [col]; omega
    have hcol_lt_str : col < pU32 L 8 := lt_of_lt_of_le hcol_lt_L hL_le_str
    have ht360_e : evalInt env M₀ t360 = some (col : ℤ) := by
      dsimp only [t360]
      rw [evalInt_sub64 (bas := .s) ht44_e ht353, Option.some.injEq]; dsimp [col, kIdx]; omega
    have ht358_e : evalInt env M₀ t358 =
        some (((pBase L 32 : ℤ) + (((qBlk * 2 + 1 : ℕ) : ℤ) * pU32 L 8 + col) * 4) % 2 ^ 64) := by
      dsimp only [t358, t357]
      have hmw := evalInt_mulWide_u32 ht9 hp8_e
      have ha := evalInt_add64 (bas := .s) ht37_e hmw
      have hs := evalInt_sub64 (bas := .s) ha ht353
      have hsh := evalInt_shl64 (bas := .b) (k := 2) (by decide) hs
      rw [evalInt_add64 (bas := .s) hp32_e hsh, Option.some.injEq]
      simp only [int_add_mod_left, int_add_mod_right, int_sub_mod_left, int_mul_mod_left, int_mul_mod_right,
        show (2 : ℤ).toNat = 2 from rfl]
      have hcol_z : (col : ℤ) = (kIdx : ℤ) - (ks1 : ℤ) := by dsimp [col]; omega
      congr 1; dsimp [r1]; push_cast; linarith
    exact ⟨hr1c_lt, col, (fun h => by cases h), hr1_le, by have := hSt.hq_lt; omega,
      hcol_lt_diff, hcol_lt_L, hcol_lt_str, ht359_e, ht360_e, ht358_e⟩
  · -- Case `rowOff = 1, colOff = 8` (`t512`, `t513`, `t359`, `t514`)
    subst hgd_main haddr_eq hrow_eq hcol_eq
    have hgd_bounds := (holdsIn_pbin_and_elim (holdsIn_pbin_and_elim hgd_m).2).2
    obtain ⟨hnot_gt, hnot_ge⟩ := evalInt_pbin_or_elim_ne_one hgd_bounds
      (evalInt_setp_u32 (c := .gt) ht354 ht211_raw) (evalInt_setp_u32 (c := .ge) ht211_raw ht19)
    simp only [Cmp.eval, decide_eq_true_eq, ne_eq] at hnot_gt hnot_ge
    set kIdx := kStartAl + iter1 * 256 + ((t / 32) * 16 + (t % 32) / 4 + 8)
    have hge_mod : ks1 ≤ kIdx % 2 ^ 32 := by
      by_contra hc; simp [show ((kIdx : ℤ) % 2 ^ 32) < (ks1 : ℤ) by omega] at hnot_gt; omega
    have hlt_mod : kIdx % 2 ^ 32 < ke1 := by
      by_contra hc; simp [show (ke1 : ℤ) ≤ ((kIdx : ℤ) % 2 ^ 32) by omega] at hnot_ge; omega
    have hnowrap : kIdx < 2 ^ 32 := kv_col_no_wrap (by dsimp [kStartAl]; omega) hks1_le
      (by dsimp [kEndMax]; omega) (by dsimp [kEndMax]; omega) (by omega) hnKV_pos hit1_lt hge_mod
    have hkIdx_ge : ks1 ≤ kIdx := by omega
    have hkIdx_lt : kIdx < ke1 := by omega
    have ht27_exact : evalInt env M₀ t27 = some ((kStartAl + (t / 32) * 16 + iter1 * 256 : ℕ) : ℤ) := by
      rw [ht27_raw, Option.some.injEq]; dsimp [kIdx] at hnowrap; omega
    have ht37_e : evalInt env M₀ t37 = some ((kIdx - 8 : ℕ) : ℤ) := by
      dsimp only [t37]
      have h27 := evalInt_cvt_u32_u64 ht27_exact (Int.natCast_nonneg _) (by dsimp [kIdx] at hnowrap; omega)
      rw [evalInt_add64 (bas := .s) h27 ht36_e, Option.some.injEq]; dsimp [kIdx]; omega
    set col := kIdx - ks1
    have hcol_lt_diff : col < i.cu_seq_len_k_end ⟨r1c, hr1c_lt⟩ - i.cu_seq_len_k_start ⟨r1c, hr1c_lt⟩ := by
      dsimp [col, ks1, ke1]; omega
    have hcol_lt_L : col < sz.L := by dsimp [col]; omega
    have hcol_lt_str : col < pU32 L 8 := lt_of_lt_of_le hcol_lt_L hL_le_str
    have ht514_e : evalInt env M₀ t514 = some (col : ℤ) := by
      dsimp only [t514]
      rw [evalInt_sub64 (bas := .s) ht216_e ht353, Option.some.injEq]; dsimp [col, kIdx]; omega
    have ht513_e : evalInt env M₀ t513 =
        some (((pBase L 32 : ℤ) + (((qBlk * 2 + 1 : ℕ) : ℤ) * pU32 L 8 + col) * 4) % 2 ^ 64) := by
      dsimp only [t513, t358, t357]
      have hmw := evalInt_mulWide_u32 ht9 hp8_e
      have ha := evalInt_add64 (bas := .s) ht37_e hmw
      have hs := evalInt_sub64 (bas := .s) ha ht353
      have hsh := evalInt_shl64 (bas := .b) (k := 2) (by decide) hs
      have ha2 := evalInt_add64 (bas := .s) hp32_e hsh
      rw [evalInt_add64 (bas := .b) ha2 (evalInt_const env M₀ 32), Option.some.injEq]
      rw [Int.add_emod, Int.emod_emod, Int.add_emod (pBase L 32 : ℤ), Int.emod_emod,
        Int.mul_emod, Int.emod_emod, Int.sub_emod, Int.emod_emod,
        Int.add_emod ((kIdx - 8 : ℕ) : ℤ), Int.emod_emod,
        ← Int.add_emod ((kIdx - 8 : ℕ) : ℤ), ← Int.sub_emod, ← Int.mul_emod,
        ← Int.add_emod (pBase L 32 : ℤ), ← Int.add_emod]
      have hk8 : ((kIdx - 8 : ℕ) : ℤ) + 8 = (kIdx : ℤ) := by dsimp [kIdx]; omega
      have hcol_z : (col : ℤ) = (kIdx : ℤ) - (ks1 : ℤ) := by dsimp [col]; omega
      congr 1; dsimp [r1]; push_cast; linarith
    exact ⟨hr1c_lt, col, (fun h => by cases h), hr1_le, by have := hSt.hq_lt; omega,
      hcol_lt_diff, hcol_lt_L, hcol_lt_str, ht359_e, ht514_e, ht513_e⟩

private theorem laneLogic_add_is_int {g : Width} {a b r : Val 𝕜}
    (h : laneLogic .add g a b = some r) : ∃ z : ℤ, r = .int z ∧ 0 ≤ z ∧ z < 2 ^ g.bits := by
  cases a <;> cases b <;> simp [laneLogic, floatMask] at h
  case int.int x y =>
    simp [IBin.eval] at h
    refine ⟨_, h.symm, Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩

private theorem mapM_option_all {α β : Type} {f : α → Option β} {P : β → Prop}
    (hf : ∀ a b, f a = some b → P b) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ y ∈ ys, P y
  | [], ys, h, y, hy => by
    simp [List.mapM, List.mapM.loop, Pure.pure] at h; subst h; cases hy
  | x :: xs, ys, h, y, hy => by
    rw [List.mapM_cons] at h
    simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    cases hy with
    | head => exact hf x _ hb
    | tail _ hmem => exact mapM_option_all hf hbs y hmem

private theorem width_half_bits {w h' : Width} (hh : w.half? = some h') :
    2 ^ h'.bits * 2 ^ h'.bits = (2 ^ w.bits : ℤ) := by
  cases w <;> simp [Width.half?] at hh <;> subst hh <;> decide

private theorem ofLanes_all_int {g : Width} : ∀ {fuel : ℕ} {w : Width} {rs : List (Val 𝕜)} {r : Val 𝕜},
    (∀ x ∈ rs, ∃ z : ℤ, x = .int z ∧ 0 ≤ z ∧ z < 2 ^ g.bits) →
    Val.ofLanes g fuel w rs = some r → ∃ z : ℤ, r = .int z ∧ 0 ≤ z ∧ z < 2 ^ w.bits
  | _, w, [v], r, hall, h => by
    simp only [Val.ofLanes] at h
    split_ifs at h with hwg
    · subst hwg; injection h with h; subst h; exact hall v (List.Mem.head _)
  | 0, _, [], _, _, h => by simp [Val.ofLanes] at h
  | 0, _, _ :: _ :: _, _, _, h => by simp [Val.ofLanes] at h
  | fuel + 1, w, [], r, hall, h => by
    dsimp only [Val.ofLanes] at h
    simp only [Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨h', hh', lo, hlo, hi, hhi, hret⟩ := h
    obtain ⟨zlo, rfl, _, _⟩ := ofLanes_all_int (fun x hx => hall x (List.mem_of_mem_take hx)) hlo
    obtain ⟨zhi, rfl, _, _⟩ := ofLanes_all_int (fun x hx => hall x (List.mem_of_mem_drop hx)) hhi
    simp only [Pure.pure, Option.pure_def, Option.some.injEq] at hret
    have hpos : (0 : ℤ) < 2 ^ h'.bits := by positivity
    have hlo0 : 0 ≤ zlo % 2 ^ h'.bits := Int.emod_nonneg _ (by omega)
    have hlo1 : zlo % 2 ^ h'.bits < 2 ^ h'.bits := Int.emod_lt_of_pos _ hpos
    have hhi0 : 0 ≤ zhi % 2 ^ h'.bits := Int.emod_nonneg _ (by omega)
    have hhi1 : zhi % 2 ^ h'.bits < 2 ^ h'.bits := Int.emod_lt_of_pos _ hpos
    have hmul : (zhi % 2 ^ h'.bits + 1) * 2 ^ h'.bits ≤ 2 ^ h'.bits * 2 ^ h'.bits :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hpow := width_half_bits hh'
    refine ⟨_, hret.symm, by nlinarith, by nlinarith⟩
  | fuel + 1, w, a :: b :: rest, r, hall, h => by
    dsimp only [Val.ofLanes] at h
    simp only [Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨h', hh', lo, hlo, hi, hhi, hret⟩ := h
    obtain ⟨zlo, rfl, _, _⟩ := ofLanes_all_int (fun x hx => hall x (List.mem_of_mem_take hx)) hlo
    obtain ⟨zhi, rfl, _, _⟩ := ofLanes_all_int (fun x hx => hall x (List.mem_of_mem_drop hx)) hhi
    simp only [Pure.pure, Option.pure_def, Option.some.injEq] at hret
    have hpos : (0 : ℤ) < 2 ^ h'.bits := by positivity
    have hlo0 : 0 ≤ zlo % 2 ^ h'.bits := Int.emod_nonneg _ (by omega)
    have hlo1 : zlo % 2 ^ h'.bits < 2 ^ h'.bits := Int.emod_lt_of_pos _ hpos
    have hhi0 : 0 ≤ zhi % 2 ^ h'.bits := Int.emod_nonneg _ (by omega)
    have hhi1 : zhi % 2 ^ h'.bits < 2 ^ h'.bits := Int.emod_lt_of_pos _ hpos
    have hmul : (zhi % 2 ^ h'.bits + 1) * 2 ^ h'.bits ≤ 2 ^ h'.bits * 2 ^ h'.bits :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hpow := width_half_bits hh'
    refine ⟨_, hret.symm, by nlinarith, by nlinarith⟩

private theorem laneBin_add_is_int {w : Width} {u v r : Val 𝕜}
    (h : laneBin .add w u v = some r) : ∃ z : ℤ, r = .int z ∧ 0 ≤ z ∧ z < 2 ^ w.bits := by
  dsimp only [laneBin] at h
  simp only [Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨g, _, ls, _, ms, _, rs, hrs, hof⟩ := h
  exact ofLanes_all_int (mapM_option_all (fun p b hb => laneLogic_add_is_int hb) hrs) hof

private theorem scratch_ibin_add_s32_is_int {u v x : Val 𝕜}
    (h : Scratch.run (.ibin .add ⟨.s, .w32⟩ ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) (.bits .w32) 0 [u, v] = some x) :
    ∃ z : ℤ, x = .int z ∧ 0 ≤ z ∧ z < 2 ^ 32 := by
  have ha1 : (Scratch.thread [u, v]).eval (Scratch.r 1 : Operand (.bits .w32)) = u := rfl
  have hb1 : (Scratch.thread [u, v]).eval (Scratch.r 2 : Operand (.bits .w32)) = v := rfl
  dsimp only [Scratch.run, exec, withIntOr, withSome] at h
  simp only [ha1, hb1, reduceCtorEq, ↓reduceIte] at h
  cases u <;> cases v <;> (
    dsimp only at h
    split at h
    · rename_i th sh hstep
      simp only [Option.some.injEq] at h
      subst h
      split at hstep
      · split at hstep
        · split at hstep
          · simp only [Outcome.next.injEq] at hstep
            obtain ⟨rfl, _⟩ := hstep
            simp only [Thread.next, Thread.setInt, Thread.set, RegFile.get, RegFile.set, upd, ↓reduceIte]
            exact ⟨_, rfl, Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
          · cases hstep
        · split at hstep
          · rename_i r hr
            simp only [Outcome.next.injEq] at hstep
            obtain ⟨rfl, _⟩ := hstep
            simp only [Thread.next, Thread.set, RegFile.get, RegFile.set, upd, ↓reduceIte]
            exact laneBin_add_is_int hr
          · cases hstep
      · split at hstep
        · rename_i r hr
          simp only [Outcome.next.injEq] at hstep
          obtain ⟨rfl, _⟩ := hstep
          simp only [Thread.next, Thread.set, RegFile.get, RegFile.set, upd, ↓reduceIte]
          exact laneBin_add_is_int hr
        · cases hstep
    · cases h)

private theorem ibin_add_s32_evalVal_is_int {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {u v x : Val 𝕜}
    (h : Fn2.evalVal env M₀ (.ibin .add ⟨.s, .w32⟩) u v = some x) : ∃ z : ℤ, x = .int z ∧ 0 ≤ z ∧ z < 2 ^ 32 := by
  cases u with
  | int zu =>
    cases v with
    | int zv =>
      simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, Width.bits] at h
      refine ⟨_, h.symm, Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    | num _ _ => exact scratch_ibin_add_s32_is_int h
    | pair _ _ => exact scratch_ibin_add_s32_is_int h
  | num _ _ => exact scratch_ibin_add_s32_is_int h
  | pair _ _ => exact scratch_ibin_add_s32_is_int h

private theorem write_event_lands_gen {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : (memSpec (𝕜 := 𝕜)).Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz i) {w : WriteEventSummary}
    (wg rowOff colOff : ℕ) (gdMain gdWg addrT rowT colT : SymTerm)
    (hwg_lt : wg < 4)
    (hgd_main : gdMain = if rowOff = 0 then (if colOff = 0 then t31 else t213)
      else (if colOff = 0 then t356 else t512))
    (hgd_wg : gdWg = if wg = 0 then t35 else if wg = 1 then t649 else if wg = 2 then t1170 else t1691)
    (haddr_eq : addrT = if rowOff = 0 then (if colOff = 0 then t39 else t214)
      else (if colOff = 0 then t358 else t513))
    (hrow_eq : rowT = if rowOff = 0 then t40 else t359)
    (hcol_eq : colT = if rowOff = 0 then (if colOff = 0 then t45 else t217)
      else (if colOff = 0 then t360 else t514))
    (hrowOff : rowOff = 0 ∨ rowOff = 1) (hcolOff : colOff = 0 ∨ colOff = 8)
    (hw_guard : w.guard = .app2 (.pbin .and) gdMain gdWg)
    (hw_addr : w.addr = addrT)
    (hw_bytes : w.bytes = 4) (hw_span : w.span = 1)
    (hw_elem : w.elem = { view := 0, indices := [rowT, colT] })
    (hw_loop : w.loop = some writeLoop) (hw_box : w.boxElems = none) :
    summary.NestedBoxWriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts w := by
  intro cid t hg
  have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
  have ht_lt : t < 640 := hg.2.2.2
  have hp0_t : cutThreadEnv cuts L cid t (.param 0 .w32) = some (.int (sz.Sq : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload_0]
  have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv]
  have hout_t := eval_outer_q_loop F hcx_lt hp0_t hcx_t
  constructor
  · -- `NestedTripsCounted`
    rw [hw_loop]
    dsimp only [LoopSummary.NestedTripsCounted, writeLoop]
    refine ⟨⟨hout_t.2.2.2, fun _ _ => trivial⟩, ?_⟩
    intro outers hout hgd_t22
    rcases outers with _ | ⟨iter0, outers'⟩
    · cases hout
    · rcases outers' with _ | _
      · dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, writeLoop] at hout
        obtain ⟨⟨n0, hn0, h0⟩, _⟩ := hout
        rw [hout_t.2.2.1, Option.some.injEq] at hn0; subst hn0
        have hit0_lt : iter0 < (if cid.x < ((sz.Sq + 1) % 2 ^ 32) / 2
            then (((sz.Sq + 1) % 2 ^ 32) / 2 - cid.x - 1) / 132 else 0) + 1 := by exact_mod_cast h0
        set envO := LoopSummary.bindOuters (cutThreadEnv cuts L cid t) [iter0] 0
        have h21_ne : ∃ v : ℕ, v ≠ 0 ∧ v < 2 ^ 24 ∧ evalInt envO M₀ t21 = some (v : ℤ) := by
          have h1 := evalInt_eq_one_of_holdsIn hgd_t22
          dsimp only [t22] at h1
          have h21_some : ∃ x, t21.evalVal envO M₀ = some x := by
            cases hx : t21.evalVal envO M₀ with
            | none => simp [evalInt, SymTerm.evalVal, hx] at h1
            | some x => exact ⟨x, rfl⟩
          obtain ⟨x, hx⟩ := h21_some
          have hx_int : ∃ z : ℤ, x = .int z ∧ 0 ≤ z ∧ z < 2 ^ 24 := by
            dsimp only [t21, SymTerm.evalVal] at hx
            simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hx
            obtain ⟨xa, ⟨xs, _, x20, _, ha⟩, _, rfl, hshr⟩ := hx
            obtain ⟨za, rfl, hza0, hza1⟩ := ibin_add_s32_evalVal_is_int ha
            simp only [Fn2.evalVal, Fn2.isData, ↓reduceIte, Fn2.eval, ITy.read, Width.bits,
              reduceCtorEq, Bool.false_eq_true, Option.map_some, Option.some.injEq] at hshr
            rw [show min (8 : ℤ).toNat 32 = 8 from rfl] at hshr
            refine ⟨_, hshr.symm, by omega, by omega⟩
          obtain ⟨z, rfl, hz0, hz1⟩ := hx_int
          have hz_e : evalInt envO M₀ t21 = some z := by simp [evalInt, hx]
          rw [evalInt_pnot (evalInt_setp_s32 (c := .eq) hz_e (evalInt_const envO M₀ 0) hz0 (by omega)
            (by decide) (by decide)), Option.some.injEq] at h1
          have hne : z ≠ 0 := by intro hz; subst hz; simp [Cmp.eval] at h1
          exact ⟨z.toNat, by omega, by omega, by rw [hz_e, Int.toNat_of_nonneg hz0]⟩
        obtain ⟨v, hv_ne, hv_lt, hv_e⟩ := h21_ne
        apply evalVal_of_evalInt
        have ht46 : evalInt envO M₀ t46 = some (v : ℤ) :=
          evalInt_cvt_u32_u64 hv_e (Int.natCast_nonneg _) (by omega)
        have ht47 : evalInt envO M₀ t47 = some ((v - 1 : ℕ) : ℤ) := by
          dsimp only [t47]
          rw [evalInt_sub64 (bas := .s) ht46 (evalInt_const envO M₀ 1), Option.some.injEq]; omega
        have hle1 : evalInt envO M₀ (.app2 (.setp .le ⟨.s, .w64⟩) (.const 1) t46) = some 1 := by
          rw [evalInt_setp_s64 (c := .le) (evalInt_const envO M₀ 1) ht46
            (by decide) (by decide) (Int.natCast_nonneg _) (by omega), Option.some.injEq]
          simp only [Cmp.eval, decide_eq_true_eq]; split_ifs <;> omega
        have hrem1 : evalInt envO M₀ (.app2 (.setp .eq ⟨.s, .w64⟩)
            (.app2 (.ibin .rem ⟨.s, .w64⟩) t47 (.const 1)) (.const 0)) = some 1 := by
          have hr := evalInt_rem_s64 ht47 (evalInt_const envO M₀ 1)
            (Int.natCast_nonneg _) (by omega) (by decide) (by decide)
          rw [Int.emod_one] at hr
          rw [evalInt_setp_s64 (c := .eq) hr (evalInt_const envO M₀ 0)
            (by decide) (by decide) (by decide) (by decide), Option.some.injEq]
          simp [Cmp.eval]
        have ht50_1 : evalInt envO M₀ t50 = some 1 := by
          dsimp only [t50]
          have hm := evalInt_mulLo64 (bas := .s) (evalInt_const envO M₀ 1) ht47
          have ha := evalInt_add64 (bas := .s) (evalInt_const envO M₀ 1) hm
          have ha' : evalInt envO M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1)
              (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t47)) = some (v : ℤ) := by
            rw [ha, Option.some.injEq]; omega
          rw [evalInt_setp_s64 (c := .le) ha' (evalInt_const envO M₀ 4294967295)
            (Int.natCast_nonneg _) (by omega) (by decide) (by decide), Option.some.injEq]
          simp only [Cmp.eval, decide_eq_true_eq]; split_ifs <;> omega
        exact evalInt_pbin_and_intro (evalInt_pbin_and_intro hle1 hrem1) ht50_1
      · cases hout.2
  · -- Execution landing
    intro outers hout iter1 hit1 box hbox hgd layout hlay
    rw [hw_loop] at hout hit1 hgd ⊢
    rw [hw_box] at hbox hgd ⊢
    rw [hw_guard] at hgd
    rw [hw_addr, hw_bytes, hw_span, hw_elem]
    rcases outers with _ | ⟨iter0, outers'⟩
    · cases hout
    · rcases outers' with _ | _
      · obtain ⟨hrC, col, hrow0_lt, hrow_le, hrow_buf, _, hcol_lt_L, hcol_lt_str, hrow_e, hcol_e, haddr_e⟩ :=
          eval_write_common F hcx_lt ht_lt hout hit1 hwg_lt hgd_main hgd_wg haddr_eq hrow_eq hcol_eq
            hrowOff hcolOff hgd
        set row := (cid.x + iter0 * 132) * 2 + rowOff
        set env := cutNestedIterBoxEnv cuts L cid t (some writeLoop) [iter0] iter1 none box
        have hidx_e : ({ view := 0, indices := [rowT, colT] } : ViewElem).indicesAt env M₀ =
            some [(row : ℤ), (col : ℤ)] := by
          simp [ViewElem.indicesAt, hrow_e, hcol_e]
        have hint0 := F.hint_0; have hint8 := F.hint_8; have hint32 := F.hint_32
        have hstr_lt := F.hStr_lt; have hb32_lt := F.hb32_lt; have hSq_lt := F.hSq_lt
        have hL_le_str := F.hL_le_str
        have hbuf_cell_lt : row * pU32 L 8 + col < (sz.Sq + 1) / 2 * 2 * pU32 L 8 := by
          have : row + 1 ≤ (sz.Sq + 1) / 2 * 2 := by omega
          have h1 : (row + 1) * pU32 L 8 ≤ (sz.Sq + 1) / 2 * 2 * pU32 L 8 :=
            Nat.mul_le_mul_right _ this
          have h2 : row * pU32 L 8 + col < (row + 1) * pU32 L 8 := by
            rw [Nat.add_mul row 1, Nat.one_mul]; omega
          exact lt_of_lt_of_le h2 h1
        have haddr_no_wrap := F.hlogits_buf (row * pU32 L 8 + col) hbuf_cell_lt
        dsimp only [memSpec, MemSpec.of, sm90_fp8_mqa_logits_spec] at hlay
        dsimp only [memSpec, MemSpec.of] at sz s i
        rcases sz with ⟨Sq, H, D, Skv, L_s⟩
        dsimp only [Sizes.Sq, Sizes.H, Sizes.D, Sizes.Skv, Sizes.L] at hL_le_str hcol_lt_L hrow_le hrow_buf hbuf_cell_lt haddr_no_wrap hSq_lt hlay
        have hcol_lt_Ls : col < L_s := hcol_lt_L
        cases hlay
        dsimp only
        refine ⟨_, rfl, _, rfl, _, hidx_e, _, haddr_e, by decide, by decide, ?_⟩
        by_cases hrow_lt : row < Sq
        · -- In-shape write
          refine Or.inl ?_
          intro k hk
          have hk0 : k = 0 := by omega
          subst hk0
          simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of,
            Spec.TensorLayout.withAllocation, Spec.Shape.InShape]
          refine ⟨⟨⟨by omega, show (row : ℤ) < Sq by omega⟩, ⟨by omega, show (col : ℤ) < L_s by omega⟩, trivial⟩, ?_⟩
          intro e he
          rcases e with ⟨er, ec, ⟨⟩⟩
          change [((er : ℕ) : ℤ), ((ec : ℕ) : ℤ)] = _ at he
          simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
          obtain ⟨her, hec⟩ := he
          refine ⟨(pBase L 32 : ℤ) + ((row : ℤ) * (pU32 L 8 : ℤ) + (col : ℤ)) * 4, .float .fp32, .w32, ?_, rfl, rfl, rfl, Or.inl trivial⟩
          dsimp only [memSpec, MemSpec.of]
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
            Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, FloatFormat.regWidth?,
            FloatFormat.fp32, Width.bytes, Option.bind_some, hint8, hint32, her, hec]
        · -- Padding write (`row = Sq`, odd `Sq`): lands in `allocated` buffer disjoint from in-shape outputs
          refine Or.inr ?_
          have hrow_eq_Sq : row = Sq := by omega
          have halloc' : Spec.TensorLayout.allocation
              (Spec.TensorLayout.withAllocation
                (Spec.TensorLayout.of
                  (fun (x : Outcome (Tensor 𝕜 [Sq, L_s]) (MqaLogitsIn 𝕜 Sq H D Skv) Unit) => x.state)
                  (fun (_ : Fin Sq) (_ : Fin L_s) => Layout.Expr.var "logits")
                  (some fun (i : Fin Sq) (c : Fin L_s) =>
                    (↑(i : ℕ) : Layout.Expr) * Layout.Expr.var "stride_logits" + (↑(c : ℕ) : Layout.Expr)))
                (Layout.Expr.var "logits")
                ((Layout.Expr.var "seq_len" + Layout.Expr.var "BLOCK_Q" - 1) / Layout.Expr.var "BLOCK_Q" *
                  Layout.Expr.var "BLOCK_Q" * Layout.Expr.var "stride_logits"))
              binding params L = some ((pBase L 32 : ℤ), .float .fp32, (((Sq + 1) / 2 * 2 * pU32 L 8 : ℕ) : ℤ)) := by
            dsimp only [Spec.TensorLayout.allocation, Spec.TensorLayout.withAllocation, Spec.TensorLayout.of]
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
              hint0, hint8, hint32]
            congr 1
            have hdiv : ((Sq : ℤ) + 2 - 1).tdiv 2 = ((Sq + 1) / 2 : ℕ) := by
              rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
            rw [hdiv]; push_cast; rfl
          refine ⟨by
            dsimp only [Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withAllocation, Spec.TensorLayout.of, memSpec, MemSpec.of]
            exact congrArg Option.isSome halloc', ?_⟩
          intro k hk
          have hk0 : k = 0 := by omega
          subst hk0
          simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.Shape.InShape]
          refine ⟨fun h => show False by
              have h1 : (row : ℤ) < Sq := h.1.2
              omega, (pBase L 32 : ℤ) + ((row : ℤ) * pU32 L 8 + col) * 4, .w32,
            Or.inr ⟨(pBase L 32 : ℤ), .float .fp32, (((Sq + 1) / 2 * 2 * pU32 L 8 : ℕ) : ℤ),
              halloc', rfl, (row : ℤ) * pU32 L 8 + col, by positivity,
              by exact_mod_cast hbuf_cell_lt, rfl⟩,
            rfl, by simp [Width.bytes], Or.inl trivial, ?_⟩
          intro k' o ho e q wo hcell
          cases k' with
          | succ k'' =>
            change ([_] : List _)[k'' + 1]? = some o at ho
            cases ho
          | zero =>
            change some _ = some o at ho
            injection ho with ho
            subst ho
            rcases e with ⟨er, ec, ⟨⟩⟩
            dsimp only [Spec.TensorLayout.CellAt, Spec.TensorLayout.withAllocation, Spec.TensorLayout.of, memSpec, MemSpec.of] at hcell
            obtain ⟨_, hf, target, hpe, hwo⟩ := hcell
            cases hf
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
              Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, FloatFormat.regWidth?,
              FloatFormat.fp32, Width.bytes, Option.bind_some, hint8, hint32] at hpe
            rcases hpe with ⟨rfl, rfl⟩
            change some Width.w32 = some wo at hwo
            injection hwo with hwo
            subst hwo
            right
            simp only [Width.bytes]
            have her_lt : er.val < Sq := er.isLt
            have hec_lt : ec.val < pU32 L 8 := lt_of_lt_of_le ec.isLt hL_le_str
            have h1 : (er.val + 1) * pU32 L 8 ≤ Sq * pU32 L 8 := Nat.mul_le_mul_right _ (by omega)
            have h2 : er.val * pU32 L 8 + ec.val + 1 ≤ (er.val + 1) * pU32 L 8 := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have h3 : er.val * pU32 L 8 + ec.val + 1 ≤ row * pU32 L 8 + col := by rw [hrow_eq_Sq]; omega
            have h3z : ((er.val : ℤ) * pU32 L 8 + ec.val) + 1 ≤ (row : ℤ) * pU32 L 8 + col := by
              exact_mod_cast h3
            push_cast; linarith
      · cases hout.2

theorem writes_land : summary.NestedBoxWritesLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hT hM hSp hpre _ w hw
  have F := extract_pre_facts hL hT hM hSp hpre
  dsimp only [summary] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact write_event_lands_gen F 0 0 0 t31 t35 t39 t40 t45 (by decide) rfl rfl rfl rfl rfl (Or.inl rfl) (Or.inl rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact write_event_lands_gen F 0 0 8 t213 t35 t214 t40 t217 (by decide) rfl rfl rfl rfl rfl (Or.inl rfl) (Or.inr rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact write_event_lands_gen F 0 1 0 t356 t35 t358 t359 t360 (by decide) rfl rfl rfl rfl rfl (Or.inr rfl) (Or.inl rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact write_event_lands_gen F 0 1 8 t512 t35 t513 t359 t514 (by decide) rfl rfl rfl rfl rfl (Or.inr rfl) (Or.inr rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact write_event_lands_gen F 1 0 0 t31 t649 t39 t40 t45 (by decide) rfl rfl rfl rfl rfl (Or.inl rfl) (Or.inl rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact write_event_lands_gen F 1 0 8 t213 t649 t214 t40 t217 (by decide) rfl rfl rfl rfl rfl (Or.inl rfl) (Or.inr rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact write_event_lands_gen F 1 1 0 t356 t649 t358 t359 t360 (by decide) rfl rfl rfl rfl rfl (Or.inr rfl) (Or.inl rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact write_event_lands_gen F 1 1 8 t512 t649 t513 t359 t514 (by decide) rfl rfl rfl rfl rfl (Or.inr rfl) (Or.inr rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact write_event_lands_gen F 2 0 0 t31 t1170 t39 t40 t45 (by decide) rfl rfl rfl rfl rfl (Or.inl rfl) (Or.inl rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact write_event_lands_gen F 2 0 8 t213 t1170 t214 t40 t217 (by decide) rfl rfl rfl rfl rfl (Or.inl rfl) (Or.inr rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact write_event_lands_gen F 2 1 0 t356 t1170 t358 t359 t360 (by decide) rfl rfl rfl rfl rfl (Or.inr rfl) (Or.inl rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact write_event_lands_gen F 2 1 8 t512 t1170 t513 t359 t514 (by decide) rfl rfl rfl rfl rfl (Or.inr rfl) (Or.inr rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact write_event_lands_gen F 3 0 0 t31 t1691 t39 t40 t45 (by decide) rfl rfl rfl rfl rfl (Or.inl rfl) (Or.inl rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact write_event_lands_gen F 3 0 8 t213 t1691 t214 t40 t217 (by decide) rfl rfl rfl rfl rfl (Or.inl rfl) (Or.inr rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact write_event_lands_gen F 3 1 0 t356 t1691 t358 t359 t360 (by decide) rfl rfl rfl rfl rfl (Or.inr rfl) (Or.inl rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact write_event_lands_gen F 3 1 8 t512 t1691 t513 t359 t514 (by decide) rfl rfl rfl rfl rfl (Or.inr rfl) (Or.inr rfl) rfl rfl rfl rfl rfl rfl rfl

/-- Helper extracting `(row, col)` and exact non-wrapping byte address from any guarded write in
`summary.writes`. Used by both `one_writer` and `inactive_elements_unwritten`. -/
private theorem decode_any_write {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {cuts : CutVal}
    (F : PreFacts L M₀ sz i) {w : WriteEventSummary} (hw : w ∈ summary.writes)
    {cid : Dim3} {t : ℕ} {outers : List ℕ} {iter box : ℕ} {a : ℤ}
    (hg : InGrid L summary.ntid cid t)
    (hout : LoopSummary.InOuterLoops w.loop (cutThreadEnv cuts L cid t) M₀ outers)
    (hit : LoopSummary.InIteration w.loop (LoopSummary.bindOuters (cutThreadEnv cuts L cid t) outers 0) M₀ iter)
    (hgd : HoldsIn (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀ w.guard)
    (ha : evalInt (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀ w.addr = some a) :
    ∃ (row col : ℕ),
      w.bytes = 4 ∧ w.span = 1 ∧ w.elem.view = 0 ∧
      row < (sz.Sq + 1) / 2 * 2 ∧ col < pU32 L 8 ∧
      (∀ (hr : row < sz.Sq), col < i.cu_seq_len_k_end ⟨row, hr⟩ - i.cu_seq_len_k_start ⟨row, hr⟩) ∧
      w.elem.indicesAt (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀ =
        some [(row : ℤ), (col : ℤ)] ∧
      a = ((pBase L 32 + (row * pU32 L 8 + col) * 4 : ℕ) : ℤ) := by
  have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
  have ht_lt : t < 640 := hg.2.2.2
  have hgo : ∀ (wg rowOff colOff : ℕ) (gdMain gdWg addrT rowT colT : SymTerm),
      wg < 4 →
      gdMain = (if rowOff = 0 then (if colOff = 0 then t31 else t213)
        else (if colOff = 0 then t356 else t512)) →
      gdWg = (if wg = 0 then t35 else if wg = 1 then t649 else if wg = 2 then t1170 else t1691) →
      addrT = (if rowOff = 0 then (if colOff = 0 then t39 else t214)
        else (if colOff = 0 then t358 else t513)) →
      rowT = (if rowOff = 0 then t40 else t359) →
      colT = (if rowOff = 0 then (if colOff = 0 then t45 else t217)
        else (if colOff = 0 then t360 else t514)) →
      (rowOff = 0 ∨ rowOff = 1) → (colOff = 0 ∨ colOff = 8) →
      w.guard = .app2 (.pbin .and) gdMain gdWg → w.addr = addrT →
      w.bytes = 4 → w.span = 1 → w.elem = { view := 0, indices := [rowT, colT] } →
      w.loop = some writeLoop → w.boxElems = none →
      ∃ (row col : ℕ),
        w.bytes = 4 ∧ w.span = 1 ∧ w.elem.view = 0 ∧
        row < (sz.Sq + 1) / 2 * 2 ∧ col < pU32 L 8 ∧
        (∀ (hr : row < sz.Sq), col < i.cu_seq_len_k_end ⟨row, hr⟩ - i.cu_seq_len_k_start ⟨row, hr⟩) ∧
        w.elem.indicesAt (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀ =
          some [(row : ℤ), (col : ℤ)] ∧
        a = ((pBase L 32 + (row * pU32 L 8 + col) * 4 : ℕ) : ℤ) := by
    intro wg rowOff colOff gdMain gdWg addrT rowT colT hwg hgm hgw had hrw hcl hro hco
      hwg' hwa hwb hws hwe hwl hwx
    rw [hwl] at hout hit hgd ha
    rw [hwx] at hgd ha
    rw [hwg'] at hgd
    rw [hwa] at ha
    rcases outers with _ | ⟨iter0, outers'⟩
    · cases hout
    · rcases outers' with _ | _
      · obtain ⟨hrC, col, _, _, hrow_buf, hcol_diff, _, hcol_str, hrow_e, hcol_e, haddr_e⟩ :=
          eval_write_common F hcx_lt ht_lt hout hit hwg hgm hgw had hrw hcl hro hco hgd
        set row := (cid.x + iter0 * 132) * 2 + rowOff
        have hbuf_lt : row * pU32 L 8 + col < (sz.Sq + 1) / 2 * 2 * pU32 L 8 := by
          have h1 : (row + 1) * pU32 L 8 ≤ (sz.Sq + 1) / 2 * 2 * pU32 L 8 :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 : row * pU32 L 8 + col < (row + 1) * pU32 L 8 := by rw [Nat.add_mul row 1, Nat.one_mul]; omega
          exact lt_of_lt_of_le h2 h1
        have hno_wrap := F.hlogits_buf (row * pU32 L 8 + col) hbuf_lt
        have ha_eq : a = ((pBase L 32 + (row * pU32 L 8 + col) * 4 : ℕ) : ℤ) := by
          rw [ha] at haddr_e
          injection haddr_e with h1
          rw [h1]
          have : ((pBase L 32 : ℤ) + ((row : ℤ) * pU32 L 8 + col) * 4) =
              ((pBase L 32 + (row * pU32 L 8 + col) * 4 : ℕ) : ℤ) := by push_cast; ring
          rw [this]
          exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (by omega : pBase L 32 + (row * pU32 L 8 + col) * 4 < 2 ^ 64))
        refine ⟨row, col, hwb, hws, by rw [hwe], hrow_buf, hcol_str, ?_, ?_, ha_eq⟩
        · intro hr
          have hmin : min row (sz.Sq - 1) = row := by omega
          have hfin : (⟨min row (sz.Sq - 1), hrC⟩ : Fin sz.Sq) = ⟨row, hr⟩ := Fin.ext hmin
          rw [← hfin]; exact hcol_diff
        · rw [hwe, hwl, hwx]; simp [ViewElem.indicesAt, hrow_e, hcol_e]
      · cases hout.2
  dsimp only [summary] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hgo 0 0 0 t31 t35 t39 t40 t45 (by decide) rfl rfl rfl rfl rfl (Or.inl rfl) (Or.inl rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact hgo 0 0 8 t213 t35 t214 t40 t217 (by decide) rfl rfl rfl rfl rfl (Or.inl rfl) (Or.inr rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact hgo 0 1 0 t356 t35 t358 t359 t360 (by decide) rfl rfl rfl rfl rfl (Or.inr rfl) (Or.inl rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact hgo 0 1 8 t512 t35 t513 t359 t514 (by decide) rfl rfl rfl rfl rfl (Or.inr rfl) (Or.inr rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact hgo 1 0 0 t31 t649 t39 t40 t45 (by decide) rfl rfl rfl rfl rfl (Or.inl rfl) (Or.inl rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact hgo 1 0 8 t213 t649 t214 t40 t217 (by decide) rfl rfl rfl rfl rfl (Or.inl rfl) (Or.inr rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact hgo 1 1 0 t356 t649 t358 t359 t360 (by decide) rfl rfl rfl rfl rfl (Or.inr rfl) (Or.inl rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact hgo 1 1 8 t512 t649 t513 t359 t514 (by decide) rfl rfl rfl rfl rfl (Or.inr rfl) (Or.inr rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact hgo 2 0 0 t31 t1170 t39 t40 t45 (by decide) rfl rfl rfl rfl rfl (Or.inl rfl) (Or.inl rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact hgo 2 0 8 t213 t1170 t214 t40 t217 (by decide) rfl rfl rfl rfl rfl (Or.inl rfl) (Or.inr rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact hgo 2 1 0 t356 t1170 t358 t359 t360 (by decide) rfl rfl rfl rfl rfl (Or.inr rfl) (Or.inl rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact hgo 2 1 8 t512 t1170 t513 t359 t514 (by decide) rfl rfl rfl rfl rfl (Or.inr rfl) (Or.inr rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact hgo 3 0 0 t31 t1691 t39 t40 t45 (by decide) rfl rfl rfl rfl rfl (Or.inl rfl) (Or.inl rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact hgo 3 0 8 t213 t1691 t214 t40 t217 (by decide) rfl rfl rfl rfl rfl (Or.inl rfl) (Or.inr rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact hgo 3 1 0 t356 t1691 t358 t359 t360 (by decide) rfl rfl rfl rfl rfl (Or.inr rfl) (Or.inl rfl) rfl rfl rfl rfl rfl rfl rfl
  · exact hgo 3 1 8 t512 t1691 t513 t359 t514 (by decide) rfl rfl rfl rfl rfl (Or.inr rfl) (Or.inr rfl) rfl rfl rfl rfl rfl rfl rfl

theorem one_writer : summary.NestedBoxOneWriter (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hT hM hSp hpre _ _ w₁ hw₁ w₂ hw₂ cid cid' t t' outers₁ outers₂
    iter₁ iter₂ box₁ box₂ a₁ a₂ hg₁ hg₂ hout₁ hout₂ hit₁ hit₂ _ _ hgd₁ hgd₂ ha₁ ha₂ hov
  have F := extract_pre_facts hL hT hM hSp hpre
  obtain ⟨r₁, c₁, hb₁, hs₁, hv₁, _, hc₁_lt, _, hidx₁, ha₁_eq⟩ :=
    decode_any_write F hw₁ hg₁ hout₁ hit₁ hgd₁ ha₁
  obtain ⟨r₂, c₂, hb₂, hs₂, hv₂, _, hc₂_lt, _, hidx₂, ha₂_eq⟩ :=
    decode_any_write F hw₂ hg₂ hout₂ hit₂ hgd₂ ha₂
  have h1_nat : a₁.toNat = pBase L 32 + (r₁ * pU32 L 8 + c₁) * 4 := by rw [ha₁_eq, Int.toNat_natCast]
  have h2_nat : a₂.toNat = pBase L 32 + (r₂ * pU32 L 8 + c₂) * 4 := by rw [ha₂_eq, Int.toNat_natCast]
  rw [h1_nat, h2_nat, hb₁, hb₂] at hov
  have hlin : r₁ * pU32 L 8 + c₁ = r₂ * pU32 L 8 + c₂ := by omega
  have hr_eq : r₁ = r₂ := by
    have hdiv1 : (r₁ * pU32 L 8 + c₁) / pU32 L 8 = r₁ := by
      rw [Nat.mul_comm r₁, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc₁_lt]; omega
    have hdiv2 : (r₂ * pU32 L 8 + c₂) / pU32 L 8 = r₂ := by
      rw [Nat.mul_comm r₂, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc₂_lt]; omega
    rw [← hdiv1, hlin, hdiv2]
  have hc_eq : c₁ = c₂ := by rw [hr_eq] at hlin; omega
  refine ⟨by rw [h1_nat, h2_nat, hr_eq, hc_eq], by rw [hb₁, hb₂], Or.inl ⟨by rw [hs₁, hs₂], by rw [hv₁, hv₂], ?_⟩⟩
  rw [hidx₁, hidx₂, hr_eq, hc_eq]

/-- Every inactive element `(r, c)` (`ks[r] + c ≥ ke[r]`) is never overlapped by any write event
in `summary.writes`, so `NestedBoxPreservesUnwritten` preserves `old logits[r, c]`. -/
theorem inactive_elements_unwritten
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {s : (memSpec (𝕜 := 𝕜)).State sz}
    {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L) (hT : TmaMapsFit L) (hM : MemIntFits M₀)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀)
    (ir : Fin sz.Sq) (ic : Fin sz.L) (hinact : ¬ ActiveMqaElem i ir ic) :
    let cellAddr := pBase L 32 + (ir.val * pU32 L 8 + ic.val) * 4
    ∀ w ∈ summary.writes, ∀ cid t outers iter box,
      ¬ w.NestedBoxOverlaps L M₀ summary.ntid cuts cid t outers iter box cellAddr 4 := by
  have F := extract_pre_facts hL hT hM hSp hpre
  dsimp only
  intro w hw cid t outers iter box ⟨hg, hout, hit, _, hgd, a, ha, hov1, hov2⟩
  obtain ⟨r, c, hb, _, _, _, hc_lt, hcol_diff, _, ha_eq⟩ :=
    decode_any_write F hw hg hout hit hgd ha
  have ha_nat : a.toNat = pBase L 32 + (r * pU32 L 8 + c) * 4 := by rw [ha_eq, Int.toNat_natCast]
  rw [ha_nat] at hov1 hov2
  rw [hb] at hov2
  have hlin : r * pU32 L 8 + c = ir.val * pU32 L 8 + ic.val := by omega
  have hic_lt : ic.val < pU32 L 8 := lt_of_lt_of_le ic.isLt F.hL_le_str
  have hr_eq : r = ir.val := by
    have h1 : (r * pU32 L 8 + c) / pU32 L 8 = r := by
      rw [Nat.mul_comm r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc_lt]; omega
    have h2 : (ir.val * pU32 L 8 + ic.val) / pU32 L 8 = ir.val := by
      rw [Nat.mul_comm ir.val, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hic_lt]; omega
    rw [← h1, hlin, h2]
  have hc_eq : c = ic.val := by rw [hr_eq] at hlin; omega
  have hlt := hcol_diff (hr_eq ▸ ir.isLt)
  have hfin : (⟨r, hr_eq ▸ ir.isLt⟩ : Fin sz.Sq) = ir := Fin.ext hr_eq
  rw [hfin, hc_eq] at hlt
  apply hinact
  dsimp only [ActiveMqaElem]
  exact Nat.add_lt_of_lt_sub' hlt

/-! ## 6. Read Events Land (All 38 Reads) + Safe `kv_scales` TMA Bounds -/

private def qLoop (site : ℕ) : LoopSummary :=
  { depth := 0, trips := t55, tripsHold := t56, site := site, entry := t1 }

private theorem read_kbound_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : (memSpec (𝕜 := 𝕜)).Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz i) {site loopSite : ℕ} {gdT : SymTerm}
    (isEnd isRow1 : Bool)
    (hgd_t1 : ∀ env, HoldsIn env M₀ gdT → HoldsIn env M₀ t1) :
    summary.NestedBoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := site
        guard := gdT
        addr := match isEnd, isRow1 with
          | false, false => t7 | false, true => t12 | true, false => t16 | true, true => t18
        bytes := 4
        loop := some (qLoop loopSite)
        lift := .elems { view := if isEnd then 6 else 5, indices := [if isRow1 then t2214 else t2213] } 1
        cells := [] } := by
  intro cid t hg
  have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
  have hp0_t : cutThreadEnv cuts L cid t (.param 0 .w32) = some (.int (sz.Sq : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload_0]
  have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv]
  have hout_t := eval_outer_q_loop F hcx_lt hp0_t hcx_t
  refine ⟨⟨trivial, fun outers hout _ => by
    rcases outers with _ | _
    · exact hout_t.2.2.2
    · cases hout⟩, ?_⟩
  intro outers hout iter0 hit0 box _ hgd layout hlay
  rcases outers with _ | _
  · dsimp only [LoopSummary.InIteration, LoopSummary.bindOuters, qLoop] at hit0
    obtain ⟨n0, hn0, hlt0⟩ := hit0
    rw [hout_t.2.2.1, Option.some.injEq] at hn0; subst hn0
    have hit0_lt : iter0 < (if cid.x < ((sz.Sq + 1) % 2 ^ 32) / 2
        then (((sz.Sq + 1) % 2 ^ 32) / 2 - cid.x - 1) / 132 else 0) + 1 := by exact_mod_cast hlt0
    set env := cutNestedIterBoxEnv cuts L cid t (some (qLoop loopSite)) [] iter0 none box
    have ht1_h := hgd_t1 env hgd
    have hp0_e : env (.param 0 .w32) = some (.int (sz.Sq : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, qLoop, hp0_t]
    have hp4_e : env (.param 4 .w32) = some (.int (sz.Skv : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, qLoop,
        cutThreadEnv, withCutVal, threadEnv, F.hload_4]
    have hp16_e : env (.param 16 .w64) = some (.int (pBase L 16 : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, qLoop,
        cutThreadEnv, withCutVal, threadEnv, F.hload_16]
    have hp24_e : env (.param 24 .w64) = some (.int (pBase L 24 : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, qLoop,
        cutThreadEnv, withCutVal, threadEnv, F.hload_24]
    have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, qLoop, hcx_t]
    have hit0_e : env (.iter 0) = some (.int (iter0 : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, qLoop]
    obtain ⟨hSt, _, _, ht5, _, ht10, ht7, ht12, ht16, ht18, _⟩ :=
      eval_inner_kv_setup F hcx_lt hp0_e hp4_e hp16_e hp24_e hcx_e hit0_e ht1_h hit0_lt
    set r0 := (cid.x + iter0 * 132) * 2
    set r1c := min ((cid.x + iter0 * 132) * 2 + 1) (sz.Sq - 1)
    have hr0_lt : r0 < sz.Sq := hSt.hr0_lt
    have hr1c_lt : r1c < sz.Sq := by dsimp [r1c]; have := hSt.hSq_pos; omega
    have hSq_lt := F.hSq_lt
    have ht2213_e : evalInt env M₀ t2213 = some (r0 : ℤ) :=
      evalInt_cvt_u32_u64 ht5 (Int.natCast_nonneg _) (by omega)
    have ht2214_e : evalInt env M₀ t2214 = some (r1c : ℤ) :=
      evalInt_cvt_u32_u64 ht10 (Int.natCast_nonneg _) (by omega)
    have hint16 := F.hint_16; have hint24 := F.hint_24
    have hks0_bd := (F.hks ⟨r0, hr0_lt⟩).1
    have hks1_bd := (F.hks ⟨r1c, hr1c_lt⟩).1
    have hke0_bd := (F.hke ⟨r0, hr0_lt⟩).1
    have hke1_bd := (F.hke ⟨r1c, hr1c_lt⟩).1
    dsimp only at hks0_bd hks1_bd hke0_bd hke1_bd
    dsimp only [memSpec, MemSpec.of, sm90_fp8_mqa_logits_spec] at hlay
    dsimp only [memSpec, MemSpec.of] at sz s i
    rcases sz with ⟨Sq, H, D, Skv, L_s⟩
    dsimp only [Sizes.Sq, Sizes.H, Sizes.D, Sizes.Skv, Sizes.L] at hr0_lt hr1c_lt hSq_lt hks0_bd hks1_bd hke0_bd hke1_bd hlay
    have hr0_lt' : r0 < Sq := hr0_lt
    have hr1c_lt' : r1c < Sq := hr1c_lt
    cases hlay
    cases isEnd <;> cases isRow1
    · -- `ks`, row 0 (`view 5`, `t2213`, `t7`)
      refine ⟨_, rfl, _, rfl, [(r0 : ℤ)], by simp [ViewElem.indicesAt, ht2213_e], _, ht7, by decide, ?_⟩
      intro j hj; have hj0 : j = 0 := by omega
      subst hj0
      simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of, Spec.Shape.InShape]
      refine ⟨Or.inr ⟨⟨by omega, show (r0 : ℤ) < Sq by omega⟩, trivial⟩, ?_⟩
      intro e he; rcases e with ⟨er, ⟨⟩⟩
      change [((er : ℕ) : ℤ)] = _ at he
      simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
      refine ⟨(pBase L 16 : ℤ) + (r0 : ℤ) * 4, .int .w32 false, .w32, ?_, rfl, rfl, ?_, Or.inl trivial⟩
      · dsimp only [memSpec, MemSpec.of]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, Width.bytes, Option.bind_some, hint16, he]
      · rw [show (pBase L 16 : ℤ) + (r0 : ℤ) * 4 = ((pBase L 16 + r0 * 4 : ℕ) : ℤ) by push_cast; ring]
        exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (by omega : pBase L 16 + r0 * 4 < 2 ^ 64))).symm
    · -- `ks`, row 1 (`view 5`, `t2214`, `t12`)
      refine ⟨_, rfl, _, rfl, [(r1c : ℤ)], by simp [ViewElem.indicesAt, ht2214_e], _, ht12, by decide, ?_⟩
      intro j hj; have hj0 : j = 0 := by omega
      subst hj0
      simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of, Spec.Shape.InShape]
      refine ⟨Or.inr ⟨⟨by omega, show (r1c : ℤ) < Sq by omega⟩, trivial⟩, ?_⟩
      intro e he; rcases e with ⟨er, ⟨⟩⟩
      change [((er : ℕ) : ℤ)] = _ at he
      simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
      refine ⟨(pBase L 16 : ℤ) + (r1c : ℤ) * 4, .int .w32 false, .w32, ?_, rfl, rfl, ?_, Or.inl trivial⟩
      · dsimp only [memSpec, MemSpec.of]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, Width.bytes, Option.bind_some, hint16, he]
      · rw [show (pBase L 16 : ℤ) + (r1c : ℤ) * 4 = ((pBase L 16 + r1c * 4 : ℕ) : ℤ) by push_cast; ring]
        exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (by omega : pBase L 16 + r1c * 4 < 2 ^ 64))).symm
    · -- `ke`, row 0 (`view 6`, `t2213`, `t16`)
      refine ⟨_, rfl, _, rfl, [(r0 : ℤ)], by simp [ViewElem.indicesAt, ht2213_e], _, ht16, by decide, ?_⟩
      intro j hj; have hj0 : j = 0 := by omega
      subst hj0
      simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of, Spec.Shape.InShape]
      refine ⟨Or.inr ⟨⟨by omega, show (r0 : ℤ) < Sq by omega⟩, trivial⟩, ?_⟩
      intro e he; rcases e with ⟨er, ⟨⟩⟩
      change [((er : ℕ) : ℤ)] = _ at he
      simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
      refine ⟨(pBase L 24 : ℤ) + (r0 : ℤ) * 4, .int .w32 false, .w32, ?_, rfl, rfl, ?_, Or.inl trivial⟩
      · dsimp only [memSpec, MemSpec.of]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, Width.bytes, Option.bind_some, hint24, he]
      · rw [show (pBase L 24 : ℤ) + (r0 : ℤ) * 4 = ((pBase L 24 + r0 * 4 : ℕ) : ℤ) by push_cast; ring]
        exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (by omega : pBase L 24 + r0 * 4 < 2 ^ 64))).symm
    · -- `ke`, row 1 (`view 6`, `t2214`, `t18`)
      refine ⟨_, rfl, _, rfl, [(r1c : ℤ)], by simp [ViewElem.indicesAt, ht2214_e], _, ht18, by decide, ?_⟩
      intro j hj; have hj0 : j = 0 := by omega
      subst hj0
      simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of, Spec.Shape.InShape]
      refine ⟨Or.inr ⟨⟨by omega, show (r1c : ℤ) < Sq by omega⟩, trivial⟩, ?_⟩
      intro e he; rcases e with ⟨er, ⟨⟩⟩
      change [((er : ℕ) : ℤ)] = _ at he
      simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
      refine ⟨(pBase L 24 : ℤ) + (r1c : ℤ) * 4, .int .w32 false, .w32, ?_, rfl, rfl, ?_, Or.inl trivial⟩
      · dsimp only [memSpec, MemSpec.of]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, Width.bytes, Option.bind_some, hint24, he]
      · rw [show (pBase L 24 : ℤ) + (r1c : ℤ) * 4 = ((pBase L 24 + r1c * 4 : ℕ) : ℤ) by push_cast; ring]
        exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (by omega : pBase L 24 + r1c * 4 < 2 ^ 64))).symm
  · cases hout

/-- TMA read of `q` (`view 0`) in prologue (`site 95`, `inLoop = false`) and Q-loop (`site 167`,
`inLoop = true`). Uses `SafeMqaLaunch` (`sz.Sq * 64 < 2^31`) so `q_blk * 128 + box_y` never wraps. -/
private theorem read_q_tma_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : (memSpec (𝕜 := 𝕜)).Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz i) (hSafe : SafeMqaLaunch sz) (inLoop : Bool) :
    summary.NestedBoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      (if inLoop then
        { site := 167
          guard := SymTerm.app2 (Fn2.pbin (PBin.and)) t2248 (SymTerm.app2 (Fn2.pbin (PBin.and)) t2222 t2250)
          addr := t2251, bytes := 1, loop := some (qLoop 118), boxElems := some 16384
          lift := .elems { view := 0, indices := [
            SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) t2254 (SymTerm.const 64),
            SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) t2254 (SymTerm.const 64),
            t2227] } 1
          cells := [] }
      else
        { site := 95
          guard := SymTerm.app2 (Fn2.pbin (PBin.and)) t1 (SymTerm.app2 (Fn2.pbin (PBin.and)) t2222 t2226)
          addr := t2231, bytes := 1, loop := none, boxElems := some 16384
          lift := .elems { view := 0, indices := [
            SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) t2235 (SymTerm.const 64),
            SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) t2235 (SymTerm.const 64),
            t2227] } 1
          cells := [] }) := by
  cases inLoop <;> (
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold StructuralSummary.NestedBoxReadEventLands
    dsimp only
    intro cid t hg
    have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
    have hp0_t : cutThreadEnv cuts L cid t (.param 0 .w32) = some (.int (sz.Sq : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, F.hload_0]
    have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv]
    have hout_t := eval_outer_q_loop F hcx_lt hp0_t hcx_t
    have hSq_64 : sz.Sq * 64 < 2 ^ 31 := hSafe.2.1)
  · -- Prologue `site 95`
    refine ⟨trivial, ?_⟩
    intro outers hout iter _ box hbox hgd layout hlay
    cases hout
    dsimp only [InBox] at hbox
    set env := cutNestedIterBoxEnv cuts L cid t none [] iter (some 16384) box
    obtain ⟨hgd_t1, hgd_dim⟩ := holdsIn_pbin_and_elim hgd
    obtain ⟨_, hgd_row⟩ := holdsIn_pbin_and_elim hgd_dim
    have hrow_lt_g := (holdsIn_pbin_and_elim hgd_row).2
    have hSq_pos : 0 < sz.Sq := by
      have hp0_e : env (.param 0 .w32) = some (.int (sz.Sq : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, hp0_t]
      have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, hcx_t]
      have h0 := eval_outer_q_loop F hcx_lt hp0_e hcx_e
      have h1 := evalInt_eq_one_of_holdsIn hgd_t1
      rw [h0.2.1, Option.some.injEq] at h1
      by_contra hc; simp [show sz.Sq = 0 by omega] at h1
    obtain ⟨mq, hmq, _, hmq_dims, _, hmq_base, sq, hsq, hsq_16, hsq_lt⟩ := F.hmq hSq_pos
    have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt]
    have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, hcx_t]
    have ht2220 : evalInt env M₀ t2220 = some ((box % 128 : ℕ) : ℤ) :=
      evalInt_rem_u32 (vb := 128) hbox_e (evalInt_const env M₀ 128) (by omega) (by decide)
    have ht2224 : evalInt env M₀ t2224 = some ((box / 128 : ℕ) : ℤ) := by
      dsimp only [t2224, t2223]
      have hd := evalInt_div_u32 (vb := 128) hbox_e (evalInt_const env M₀ 128) (by omega) (by decide)
      rw [evalInt_rem_u32 (vb := 128) hd (evalInt_const env M₀ 128) (by omega) (by decide), Option.some.injEq]
      have : box / 128 < 128 := by omega
      rw [Nat.mod_eq_of_lt this]
    set row := cid.x * 128 + box / 128
    have hrow_small : row < 2 ^ 31 := by dsimp [row]; omega
    have ht2225 : evalInt env M₀ t2225 = some (row : ℤ) := by
      dsimp only [t2225]
      have hs := evalInt_shl32 (bas := .b) (k := 7) (by decide) hcx_e
      rw [show (7 : ℤ).toNat = 7 from rfl] at hs
      rw [evalInt_add32 (bas := .s) hs ht2224, Option.some.injEq, int_add_mod_left]
      dsimp [row]; omega
    have hdim1 : evalInt env M₀ (.var (.tmapDim 64 1)) = some ((sz.Sq * 64 : ℕ) : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, cutThreadEnv, withCutVal, threadEnv, hmq, hmq_dims]
    have hrow_lt : row < sz.Sq * 64 := by
      have h1 := evalInt_eq_one_of_holdsIn hrow_lt_g
      rw [evalInt_setp_u32 (c := .lt) ht2225 hdim1, Option.some.injEq] at h1
      simp only [Cmp.eval, decide_eq_true_eq] at h1
      by_contra hc; simp at h1; omega
    have ht2227 : evalInt env M₀ t2227 = some ((box % 128 : ℕ) : ℤ) :=
      evalInt_cvt_s32_u64 ht2220 (Int.natCast_nonneg _) (by omega)
    have ht2235 : evalInt env M₀ t2235 = some (row : ℤ) := by
      dsimp only [t2235, t2232, t2234, t2233]
      have h1 := evalInt_cvt_s32_u64 ht2224 (Int.natCast_nonneg _) (by omega)
      have h2 := evalInt_cvt_s32_u64 hcx_e (Int.natCast_nonneg _) (by omega)
      have h3 := evalInt_mulLo64 (bas := .s) h2 (evalInt_const env M₀ 128)
      rw [evalInt_add64 (bas := .s) h1 h3, Option.some.injEq, int_add_mod_right]
      dsimp [row]; omega
    have hdiv64 : evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t2235 (.const 64)) = some ((row / 64 : ℕ) : ℤ) := by
      have hr : evalInt env M₀ t2235 = some ((row : ℤ) % 2 ^ 64) := by
        rw [ht2235, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
      rw [evalInt_div_s64 hr (evalInt_const env M₀ 64) (by omega) (by omega) (by decide) (by decide),
        Option.some.injEq, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
      norm_cast; omega
    have hrem64 : evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t2235 (.const 64)) = some ((row % 64 : ℕ) : ℤ) := by
      rw [evalInt_rem_s64 ht2235 (evalInt_const env M₀ 64) (Int.natCast_nonneg _) (by omega) (by decide) (by decide),
        Option.some.injEq]; norm_cast
    have hbase_e : evalInt env M₀ (.var (.tmapBase 64)) = some (mq.base : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, cutThreadEnv, withCutVal, threadEnv, hmq]
    have hstr_e : evalInt env M₀ (.var (.tmapStride 64 1)) = some (sq : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, cutThreadEnv, withCutVal, threadEnv, hmq, hsq]
    have haddr : evalInt env M₀ t2231 = some (((mq.base : ℤ) + ((row : ℤ) * (sq / 1 : ℕ) + (box % 128 : ℕ)) * 1) % 2 ^ 64) := by
      dsimp only [t2231, t2229, t2228, t2227, t2230]
      exact eval_tma_2d_addr (eb := 1) hbase_e hstr_e (by decide) (Nat.mod_one _) hsq_lt hmq_base (by omega) hrow_small ht2220 ht2225
    have hH := F.hH; have hD := F.hD
    dsimp only [memSpec, MemSpec.of, sm90_fp8_mqa_logits_spec] at hlay
    dsimp only [memSpec, MemSpec.of] at sz s i
    rcases sz with ⟨Sq, H, D, Skv, L_s⟩
    dsimp only [Sizes.Sq, Sizes.H, Sizes.D, Sizes.Skv, Sizes.L] at hH hD hrow_lt hlay
    subst hH hD
    cases hlay
    refine ⟨_, rfl, _, rfl, [(row / 64 : ℕ), (row % 64 : ℕ), (box % 128 : ℕ)],
      by simp [ViewElem.indicesAt, hdiv64, hrem64, ht2227], _, haddr, by decide, ?_⟩
    intro j hj; have hj0 : j = 0 := by omega
    subst hj0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of, Spec.Shape.InShape]
    refine ⟨Or.inr ⟨⟨by omega, show ((row / 64 : ℕ) : ℤ) < Sq by omega⟩, ⟨by omega, show ((row % 64 : ℕ) : ℤ) < 64 by omega⟩, ⟨by omega, show ((box % 128 : ℕ) : ℤ) < 128 by omega⟩, trivial⟩, ?_⟩
    intro e he; rcases e with ⟨er, eh, ed, ⟨⟩⟩
    change [((er : ℕ) : ℤ), ((eh : ℕ) : ℤ), ((ed : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
    obtain ⟨her, heh, hed⟩ := he
    refine ⟨(mq.base : ℤ) + ((((row / 64 : ℕ) : ℤ) * 64 + ((row % 64 : ℕ) : ℤ)) * (sq / 1 : ℕ) + ((box % 128 : ℕ) : ℤ)) * 1, .float .e4m3fn, .w8, ?_, rfl, rfl, ?_, Or.inl trivial⟩
    · dsimp only [memSpec, MemSpec.of]
      have hstr_b : binding ((Layout.Expr.var "tensor_map_q.stride").get (Layout.Expr.lit 1)).toString =
          some (.tensorMap "_ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4__param_6" 0 (.stride 0 1) (.int .w64 true)) := rfl
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some,
        FloatFormat.regWidth?, FloatFormat.e4m3fn, Width.bytes, Option.bind_some, hstr_b, hmq, hsq, her, heh, hed]
    · have hrow_split : (row / 64) * 64 + row % 64 = row := by omega
      have hrow_split_z : ((row / 64 : ℕ) : ℤ) * 64 + ((row % 64 : ℕ) : ℤ) = (row : ℤ) := by exact_mod_cast hrow_split
      congr 1; simp only [Nat.div_one, mul_one]; rw [hrow_split_z]
  · -- Q-loop `site 167`
    refine ⟨⟨trivial, fun outers hout _ => by
      rcases outers with _ | _
      · exact hout_t.2.2.2
      · cases hout⟩, ?_⟩
    intro outers hout iter0 hit0 box hbox hgd layout hlay
    dsimp only [InBox] at hbox
    rcases outers with _ | _
    · dsimp only [LoopSummary.InIteration, LoopSummary.bindOuters, qLoop] at hit0
      obtain ⟨n0, hn0, hlt0⟩ := hit0
      rw [hout_t.2.2.1, Option.some.injEq] at hn0; subst hn0
      have hit0_lt : iter0 < (if cid.x < ((sz.Sq + 1) % 2 ^ 32) / 2
          then (((sz.Sq + 1) % 2 ^ 32) / 2 - cid.x - 1) / 132 else 0) + 1 := by exact_mod_cast hlt0
      set env := cutNestedIterBoxEnv cuts L cid t (some (qLoop 118)) [] iter0 (some 16384) box
      obtain ⟨hgd_2248, hgd_dim⟩ := holdsIn_pbin_and_elim hgd
      obtain ⟨hgd_t1, hgd_next⟩ := holdsIn_pbin_and_elim hgd_2248
      obtain ⟨_, hgd_row⟩ := holdsIn_pbin_and_elim hgd_dim
      have hrow_lt_g := (holdsIn_pbin_and_elim hgd_row).2
      have hp0_e : env (.param 0 .w32) = some (.int (sz.Sq : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, qLoop, hp0_t]
      have hp4_e : env (.param 4 .w32) = some (.int (sz.Skv : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, qLoop,
          cutThreadEnv, withCutVal, threadEnv, F.hload_4]
      have hp16_e : env (.param 16 .w64) = some (.int (pBase L 16 : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, qLoop,
          cutThreadEnv, withCutVal, threadEnv, F.hload_16]
      have hp24_e : env (.param 24 .w64) = some (.int (pBase L 24 : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, qLoop,
          cutThreadEnv, withCutVal, threadEnv, F.hload_24]
      have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, qLoop, hcx_t]
      have hit0_e : env (.iter 0) = some (.int (iter0 : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, qLoop]
      have hout_e := eval_outer_q_loop F hcx_lt hp0_e hcx_e
      obtain ⟨hSt, ht2, _⟩ := eval_inner_kv_setup F hcx_lt hp0_e hp4_e hp16_e hp24_e hcx_e hit0_e hgd_t1 hit0_lt
      have ht2247 : evalInt env M₀ t2247 = some ((cid.x + iter0 * 132 + 132 : ℕ) : ℤ) := by
        dsimp only [t2247]
        rw [evalInt_add32 (bas := .s) ht2 (evalInt_const env M₀ 132), Option.some.injEq]
        have := hSt.hq_lt; omega
      have hnext_lt : cid.x + iter0 * 132 + 132 < (sz.Sq + 1) / 2 := by
        have h1 := evalInt_eq_one_of_holdsIn hgd_next
        rw [evalInt_pnot (evalInt_setp_u32 (c := .ge) ht2247 hout_e.1), Option.some.injEq] at h1
        simp only [Cmp.eval, decide_eq_true_eq] at h1
        have hmod : ((sz.Sq + 1) % 2 ^ 32) / 2 = (sz.Sq + 1) / 2 := by omega
        rw [hmod] at h1
        by_contra hc; simp at h1; omega
      obtain ⟨mq, hmq, _, hmq_dims, _, hmq_base, sq, hsq, hsq_16, hsq_lt⟩ := F.hmq hSt.hSq_pos
      have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
        simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt]
      have hcx_val : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, hcx_e]
      have hit0_val : evalInt env M₀ (.var (.iter 0)) = some (iter0 : ℤ) := by simp [evalInt, SymTerm.evalVal, hit0_e]
      have ht2220 : evalInt env M₀ t2220 = some ((box % 128 : ℕ) : ℤ) :=
        evalInt_rem_u32 (vb := 128) hbox_e (evalInt_const env M₀ 128) (by omega) (by decide)
      have ht2224 : evalInt env M₀ t2224 = some ((box / 128 : ℕ) : ℤ) := by
        dsimp only [t2224, t2223]
        have hd := evalInt_div_u32 (vb := 128) hbox_e (evalInt_const env M₀ 128) (by omega) (by decide)
        rw [evalInt_rem_u32 (vb := 128) hd (evalInt_const env M₀ 128) (by omega) (by decide), Option.some.injEq]
        rw [Nat.mod_eq_of_lt (by omega : box / 128 < 128)]
      set row := (cid.x + iter0 * 132 + 132) * 128 + box / 128
      have hrow_small : row < 2 ^ 31 := by dsimp [row]; omega
      have ht2249 : evalInt env M₀ t2249 = some (row : ℤ) := by
        dsimp only [t2249]
        have hs := evalInt_shl32 (bas := .b) (k := 7) (by decide) ht2247
        rw [show (7 : ℤ).toNat = 7 from rfl] at hs
        rw [evalInt_add32 (bas := .s) hs ht2224, Option.some.injEq, int_add_mod_left]
        dsimp [row]; omega
      have hdim1 : evalInt env M₀ (.var (.tmapDim 64 1)) = some ((sz.Sq * 64 : ℕ) : ℤ) := by
        simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
          LoopSummary.bindOuters, qLoop, cutThreadEnv, withCutVal, threadEnv, hmq, hmq_dims]
      have hrow_lt : row < sz.Sq * 64 := by
        have h1 := evalInt_eq_one_of_holdsIn hrow_lt_g
        rw [evalInt_setp_u32 (c := .lt) ht2249 hdim1, Option.some.injEq] at h1
        simp only [Cmp.eval, decide_eq_true_eq] at h1
        by_contra hc; simp at h1; omega
      have ht2227 : evalInt env M₀ t2227 = some ((box % 128 : ℕ) : ℤ) :=
        evalInt_cvt_s32_u64 ht2220 (Int.natCast_nonneg _) (by omega)
      have ht2254 : evalInt env M₀ t2254 = some (row : ℤ) := by
        dsimp only [t2254, t2253, t2252, t2232, t2234, t2233]
        have hi64 := evalInt_cvt_s32_u64 hit0_val (Int.natCast_nonneg _) (by omega)
        have hby64 := evalInt_cvt_s32_u64 ht2224 (Int.natCast_nonneg _) (by omega)
        have hcx64 := evalInt_cvt_s32_u64 hcx_val (Int.natCast_nonneg _) (by omega)
        have hm1 := evalInt_mulLo64 (bas := .s) hi64 (evalInt_const env M₀ 16896)
        have ha1 := evalInt_add64 (bas := .s) (evalInt_const env M₀ 16896) hm1
        have ha2 := evalInt_add64 (bas := .s) ha1 hby64
        have hm2 := evalInt_mulLo64 (bas := .s) hcx64 (evalInt_const env M₀ 128)
        rw [evalInt_add64 (bas := .s) ha2 hm2, Option.some.injEq]
        simp only [int_add_mod_left, int_add_mod_right, int_mul_mod_left, int_mul_mod_right]
        have : (16896 : ℤ) + (iter0 : ℤ) * 16896 + ((box / 128 : ℕ) : ℤ) + (cid.x : ℤ) * 128 = (row : ℤ) := by
          dsimp [row]; push_cast; ring
        rw [this]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
      have hdiv64 : evalInt env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t2254 (.const 64)) = some ((row / 64 : ℕ) : ℤ) := by
        have hr : evalInt env M₀ t2254 = some ((row : ℤ) % 2 ^ 64) := by
          rw [ht2254, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
        rw [evalInt_div_s64 hr (evalInt_const env M₀ 64) (by omega) (by omega) (by decide) (by decide),
          Option.some.injEq, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
        norm_cast; omega
      have hrem64 : evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t2254 (.const 64)) = some ((row % 64 : ℕ) : ℤ) := by
        rw [evalInt_rem_s64 ht2254 (evalInt_const env M₀ 64) (Int.natCast_nonneg _) (by omega) (by decide) (by decide),
          Option.some.injEq]; norm_cast
      have hbase_e : evalInt env M₀ (.var (.tmapBase 64)) = some (mq.base : ℤ) := by
        simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
          LoopSummary.bindOuters, qLoop, cutThreadEnv, withCutVal, threadEnv, hmq]
      have hstr_e : evalInt env M₀ (.var (.tmapStride 64 1)) = some (sq : ℤ) := by
        simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
          LoopSummary.bindOuters, qLoop, cutThreadEnv, withCutVal, threadEnv, hmq, hsq]
      have haddr : evalInt env M₀ t2251 = some (((mq.base : ℤ) + ((row : ℤ) * (sq / 1 : ℕ) + (box % 128 : ℕ)) * 1) % 2 ^ 64) := by
        dsimp only [t2251, t2229, t2228, t2227, t2230]
        exact eval_tma_2d_addr (eb := 1) hbase_e hstr_e (by decide) (Nat.mod_one _) hsq_lt hmq_base (by omega) hrow_small ht2220 ht2249
      have hH := F.hH; have hD := F.hD
      dsimp only [memSpec, MemSpec.of, sm90_fp8_mqa_logits_spec] at hlay
      dsimp only [memSpec, MemSpec.of] at sz s i
      rcases sz with ⟨Sq, H, D, Skv, L_s⟩
      dsimp only [Sizes.Sq, Sizes.H, Sizes.D, Sizes.Skv, Sizes.L] at hH hD hrow_lt hlay
      subst hH hD
      cases hlay
      refine ⟨_, rfl, _, rfl, [(row / 64 : ℕ), (row % 64 : ℕ), (box % 128 : ℕ)],
        by simp [ViewElem.indicesAt, hdiv64, hrem64, ht2227], _, haddr, by decide, ?_⟩
      intro j hj; have hj0 : j = 0 := by omega
      subst hj0
      simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of, Spec.Shape.InShape]
      refine ⟨Or.inr ⟨⟨by omega, show ((row / 64 : ℕ) : ℤ) < Sq by omega⟩, ⟨by omega, show ((row % 64 : ℕ) : ℤ) < 64 by omega⟩, ⟨by omega, show ((box % 128 : ℕ) : ℤ) < 128 by omega⟩, trivial⟩, ?_⟩
      intro e he; rcases e with ⟨er, eh, ed, ⟨⟩⟩
      change [((er : ℕ) : ℤ), ((eh : ℕ) : ℤ), ((ed : ℕ) : ℤ)] = _ at he
      simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
      obtain ⟨her, heh, hed⟩ := he
      refine ⟨(mq.base : ℤ) + ((((row / 64 : ℕ) : ℤ) * 64 + ((row % 64 : ℕ) : ℤ)) * (sq / 1 : ℕ) + ((box % 128 : ℕ) : ℤ)) * 1, .float .e4m3fn, .w8, ?_, rfl, rfl, ?_, Or.inl trivial⟩
      · dsimp only [memSpec, MemSpec.of]
        have hstr_b : binding ((Layout.Expr.var "tensor_map_q.stride").get (Layout.Expr.lit 1)).toString =
            some (.tensorMap "_ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4__param_6" 0 (.stride 0 1) (.int .w64 true)) := rfl
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some,
          FloatFormat.regWidth?, FloatFormat.e4m3fn, Width.bytes, Option.bind_some, hstr_b, hmq, hsq, her, heh, hed]
      · have hrow_split : (row / 64) * 64 + row % 64 = row := by omega
        have hrow_split_z : ((row / 64 : ℕ) : ℤ) * 64 + ((row % 64 : ℕ) : ℤ) = (row : ℤ) := by exact_mod_cast hrow_split
        congr 1; simp only [Nat.div_one, mul_one]; rw [hrow_split_z]
    · cases hout

/-- TMA read of `weights` (`view 4`) in prologue (`site 99`) and Q-loop (`site 172`). -/
private theorem read_w_tma_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : (memSpec (𝕜 := 𝕜)).Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz i) (hSafe : SafeMqaLaunch sz) (inLoop : Bool) :
    summary.NestedBoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      (if inLoop then
        { site := 172
          guard := SymTerm.app2 (Fn2.pbin (PBin.and)) t2248 (SymTerm.app2 (Fn2.pbin (PBin.and)) t2237 t2256)
          addr := t2257, bytes := 4, loop := some (qLoop 118), boxElems := some 128
          lift := .elems { view := 4, indices := [
            SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) t2258 t2246,
            t2241] } 1
          cells := [] }
      else
        { site := 99
          guard := SymTerm.app2 (Fn2.pbin (PBin.and)) t1 (SymTerm.app2 (Fn2.pbin (PBin.and)) t2237 t2240)
          addr := t2244, bytes := 4, loop := none, boxElems := some 128
          lift := .elems { view := 4, indices := [
            SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) t2245 t2246,
            t2241] } 1
          cells := [] }) := by
  cases inLoop <;> (
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold StructuralSummary.NestedBoxReadEventLands
    dsimp only
    intro cid t hg
    have hcx_lt : cid.x < 132 := F.hgx ▸ hg.1
    have hp0_t : cutThreadEnv cuts L cid t (.param 0 .w32) = some (.int (sz.Sq : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, F.hload_0]
    have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv]
    have hout_t := eval_outer_q_loop F hcx_lt hp0_t hcx_t
    have hSq_64 : sz.Sq * 64 < 2 ^ 31 := hSafe.2.1)
  · -- Prologue `site 99`
    refine ⟨trivial, ?_⟩
    intro outers hout iter _ box hbox hgd layout hlay
    cases hout
    dsimp only [InBox] at hbox
    set env := cutNestedIterBoxEnv cuts L cid t none [] iter (some 128) box
    obtain ⟨hgd_t1, hgd_dim⟩ := holdsIn_pbin_and_elim hgd
    obtain ⟨_, hgd_row⟩ := holdsIn_pbin_and_elim hgd_dim
    have hrow_lt_g := (holdsIn_pbin_and_elim hgd_row).2
    have hSq_pos : 0 < sz.Sq := by
      have hp0_e : env (.param 0 .w32) = some (.int (sz.Sq : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, hp0_t]
      have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, hcx_t]
      have h0 := eval_outer_q_loop F hcx_lt hp0_e hcx_e
      have h1 := evalInt_eq_one_of_holdsIn hgd_t1
      rw [h0.2.1, Option.some.injEq] at h1
      by_contra hc; simp [show sz.Sq = 0 by omega] at h1
    obtain ⟨mw, hmw, _, hmw_dims, _, hmw_base, sw, hsw, hsw_16, hsw_lt⟩ := F.hmw hSq_pos
    have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt]
    have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, hcx_t]
    have ht2236 : evalInt env M₀ t2236 = some ((box % 64 : ℕ) : ℤ) :=
      evalInt_rem_u32 (vb := 64) hbox_e (evalInt_const env M₀ 64) (by omega) (by decide)
    have ht2238 : evalInt env M₀ t2238 = some ((box / 64 : ℕ) : ℤ) := by
      dsimp only [t2238]
      have hd := evalInt_div_u32 (vb := 64) hbox_e (evalInt_const env M₀ 64) (by omega) (by decide)
      rw [evalInt_rem_u32 (vb := 2) hd (evalInt_const env M₀ 2) (by omega) (by decide), Option.some.injEq]
      rw [Nat.mod_eq_of_lt (by omega : box / 64 < 2)]
    set row := cid.x * 2 + box / 64
    have ht2239 : evalInt env M₀ t2239 = some (row : ℤ) := by
      dsimp only [t2239]
      have hs := evalInt_shl32 (bas := .b) (k := 1) (by decide) hcx_e
      rw [show (1 : ℤ).toNat = 1 from rfl] at hs
      rw [evalInt_add32 (bas := .s) hs ht2238, Option.some.injEq, int_add_mod_left]
      dsimp [row]; omega
    have hdim1 : evalInt env M₀ (.var (.tmapDim 448 1)) = some (sz.Sq : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, cutThreadEnv, withCutVal, threadEnv, hmw, hmw_dims]
    have hrow_lt : row < sz.Sq := by
      have h1 := evalInt_eq_one_of_holdsIn hrow_lt_g
      rw [evalInt_setp_u32 (c := .lt) ht2239 hdim1, Option.some.injEq] at h1
      simp only [Cmp.eval, decide_eq_true_eq] at h1
      by_contra hc; simp at h1; omega
    have ht2241 : evalInt env M₀ t2241 = some ((box % 64 : ℕ) : ℤ) :=
      evalInt_cvt_s32_u64 ht2236 (Int.natCast_nonneg _) (by omega)
    have ht2245_46 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t2245 t2246) = some (row : ℤ) := by
      dsimp only [t2245, t2246, t2233]
      have h1 := evalInt_cvt_s32_u64 hcx_e (Int.natCast_nonneg _) (by omega)
      have h2 := evalInt_mulLo64 (bas := .s) h1 (evalInt_const env M₀ 2)
      have h3 := evalInt_cvt_s32_u64 ht2238 (Int.natCast_nonneg _) (by omega)
      rw [evalInt_add64 (bas := .s) h2 h3, Option.some.injEq, int_add_mod_left]
      dsimp [row]; omega
    have hbase_e : evalInt env M₀ (.var (.tmapBase 448)) = some (mw.base : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, cutThreadEnv, withCutVal, threadEnv, hmw]
    have hstr_e : evalInt env M₀ (.var (.tmapStride 448 1)) = some (sw : ℤ) := by
      simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, cutThreadEnv, withCutVal, threadEnv, hmw, hsw]
    have haddr : evalInt env M₀ t2244 = some (((mw.base : ℤ) + ((row : ℤ) * (sw / 4 : ℕ) + (box % 64 : ℕ)) * 4) % 2 ^ 64) := by
      dsimp only [t2244, t2242, t2241, t2243]
      exact eval_tma_2d_addr (eb := 4) hbase_e hstr_e (by decide) (by omega) hsw_lt hmw_base (by omega) (by omega) ht2236 ht2239
    have hH := F.hH
    dsimp only [memSpec, MemSpec.of, sm90_fp8_mqa_logits_spec] at hlay
    dsimp only [memSpec, MemSpec.of] at sz s i
    rcases sz with ⟨Sq, H, D, Skv, L_s⟩
    dsimp only [Sizes.Sq, Sizes.H, Sizes.D, Sizes.Skv, Sizes.L] at hH hrow_lt hlay
    subst hH
    cases hlay
    refine ⟨_, rfl, _, rfl, [(row : ℤ), (box % 64 : ℕ)],
      by simp [ViewElem.indicesAt, ht2245_46, ht2241], _, haddr, by decide, ?_⟩
    intro j hj; have hj0 : j = 0 := by omega
    subst hj0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of, Spec.Shape.InShape]
    refine ⟨Or.inr ⟨⟨by omega, show (row : ℤ) < Sq by omega⟩, ⟨by omega, show ((box % 64 : ℕ) : ℤ) < 64 by omega⟩, trivial⟩, ?_⟩
    intro e he; rcases e with ⟨er, eh, ⟨⟩⟩
    change [((er : ℕ) : ℤ), ((eh : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
    obtain ⟨her, heh⟩ := he
    refine ⟨_, .float .fp32, .w32, ?_, rfl, rfl, rfl, Or.inl trivial⟩
    dsimp only [memSpec, MemSpec.of]
    have hstr_b : binding ((Layout.Expr.var "tensor_map_weights.stride").get (Layout.Expr.lit 1)).toString =
        some (.tensorMap "_ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4__param_9" 0 (.stride 0 4) (.int .w64 true)) := rfl
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, FloatFormat.regWidth?, FloatFormat.fp32, Width.bytes,
      Option.bind_some, hstr_b, hmw, hsw, her, heh]
  · -- Q-loop `site 172`
    refine ⟨⟨trivial, fun outers hout _ => by
      rcases outers with _ | _
      · exact hout_t.2.2.2
      · cases hout⟩, ?_⟩
    intro outers hout iter0 hit0 box hbox hgd layout hlay
    dsimp only [InBox] at hbox
    rcases outers with _ | _
    · dsimp only [LoopSummary.InIteration, LoopSummary.bindOuters, qLoop] at hit0
      obtain ⟨n0, hn0, hlt0⟩ := hit0
      rw [hout_t.2.2.1, Option.some.injEq] at hn0; subst hn0
      have hit0_lt : iter0 < (if cid.x < ((sz.Sq + 1) % 2 ^ 32) / 2
          then (((sz.Sq + 1) % 2 ^ 32) / 2 - cid.x - 1) / 132 else 0) + 1 := by exact_mod_cast hlt0
      set env := cutNestedIterBoxEnv cuts L cid t (some (qLoop 118)) [] iter0 (some 128) box
      obtain ⟨hgd_2248, hgd_dim⟩ := holdsIn_pbin_and_elim hgd
      obtain ⟨hgd_t1, hgd_next⟩ := holdsIn_pbin_and_elim hgd_2248
      obtain ⟨_, hgd_row⟩ := holdsIn_pbin_and_elim hgd_dim
      have hrow_lt_g := (holdsIn_pbin_and_elim hgd_row).2
      have hp0_e : env (.param 0 .w32) = some (.int (sz.Sq : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, qLoop, hp0_t]
      have hp4_e : env (.param 4 .w32) = some (.int (sz.Skv : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, qLoop,
          cutThreadEnv, withCutVal, threadEnv, F.hload_4]
      have hp16_e : env (.param 16 .w64) = some (.int (pBase L 16 : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, qLoop,
          cutThreadEnv, withCutVal, threadEnv, F.hload_16]
      have hp24_e : env (.param 24 .w64) = some (.int (pBase L 24 : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, qLoop,
          cutThreadEnv, withCutVal, threadEnv, F.hload_24]
      have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, qLoop, hcx_t]
      have hit0_e : env (.iter 0) = some (.int (iter0 : ℤ)) := by
        simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, qLoop]
      have hout_e := eval_outer_q_loop F hcx_lt hp0_e hcx_e
      obtain ⟨hSt, ht2, _⟩ := eval_inner_kv_setup F hcx_lt hp0_e hp4_e hp16_e hp24_e hcx_e hit0_e hgd_t1 hit0_lt
      have ht2247 : evalInt env M₀ t2247 = some ((cid.x + iter0 * 132 + 132 : ℕ) : ℤ) := by
        dsimp only [t2247]
        rw [evalInt_add32 (bas := .s) ht2 (evalInt_const env M₀ 132), Option.some.injEq]
        have := hSt.hq_lt; omega
      have hnext_lt : cid.x + iter0 * 132 + 132 < (sz.Sq + 1) / 2 := by
        have h1 := evalInt_eq_one_of_holdsIn hgd_next
        rw [evalInt_pnot (evalInt_setp_u32 (c := .ge) ht2247 hout_e.1), Option.some.injEq] at h1
        simp only [Cmp.eval, decide_eq_true_eq] at h1
        have hmod : ((sz.Sq + 1) % 2 ^ 32) / 2 = (sz.Sq + 1) / 2 := by omega
        rw [hmod] at h1
        by_contra hc; simp at h1; omega
      obtain ⟨mw, hmw, _, hmw_dims, _, hmw_base, sw, hsw, hsw_16, hsw_lt⟩ := F.hmw hSt.hSq_pos
      have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by
        simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt]
      have hcx_val : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, hcx_e]
      have hit0_val : evalInt env M₀ (.var (.iter 0)) = some (iter0 : ℤ) := by simp [evalInt, SymTerm.evalVal, hit0_e]
      have ht2236 : evalInt env M₀ t2236 = some ((box % 64 : ℕ) : ℤ) :=
        evalInt_rem_u32 (vb := 64) hbox_e (evalInt_const env M₀ 64) (by omega) (by decide)
      have ht2238 : evalInt env M₀ t2238 = some ((box / 64 : ℕ) : ℤ) := by
        dsimp only [t2238]
        have hd := evalInt_div_u32 (vb := 64) hbox_e (evalInt_const env M₀ 64) (by omega) (by decide)
        rw [evalInt_rem_u32 (vb := 2) hd (evalInt_const env M₀ 2) (by omega) (by decide), Option.some.injEq]
        rw [Nat.mod_eq_of_lt (by omega : box / 64 < 2)]
      set row := (cid.x + iter0 * 132 + 132) * 2 + box / 64
      have hrow_small : row < 2 ^ 31 := by dsimp [row]; omega
      have ht2255 : evalInt env M₀ t2255 = some (row : ℤ) := by
        dsimp only [t2255]
        have hs := evalInt_shl32 (bas := .b) (k := 1) (by decide) ht2247
        rw [show (1 : ℤ).toNat = 1 from rfl] at hs
        rw [evalInt_add32 (bas := .s) hs ht2238, Option.some.injEq, int_add_mod_left]
        dsimp [row]; omega
      have hdim1 : evalInt env M₀ (.var (.tmapDim 448 1)) = some (sz.Sq : ℤ) := by
        simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
          LoopSummary.bindOuters, qLoop, cutThreadEnv, withCutVal, threadEnv, hmw, hmw_dims]
      have hrow_lt : row < sz.Sq := by
        have h1 := evalInt_eq_one_of_holdsIn hrow_lt_g
        rw [evalInt_setp_u32 (c := .lt) ht2255 hdim1, Option.some.injEq] at h1
        simp only [Cmp.eval, decide_eq_true_eq] at h1
        by_contra hc; simp at h1; omega
      have ht2241 : evalInt env M₀ t2241 = some ((box % 64 : ℕ) : ℤ) :=
        evalInt_cvt_s32_u64 ht2236 (Int.natCast_nonneg _) (by omega)
      have ht2258_46 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) t2258 t2246) = some (row : ℤ) := by
        dsimp only [t2258, t2252, t2245, t2246, t2233]
        have hi64 := evalInt_cvt_s32_u64 hit0_val (Int.natCast_nonneg _) (by omega)
        have hcx64 := evalInt_cvt_s32_u64 hcx_val (Int.natCast_nonneg _) (by omega)
        have hby64 := evalInt_cvt_s32_u64 ht2238 (Int.natCast_nonneg _) (by omega)
        have hm1 := evalInt_mulLo64 (bas := .s) hi64 (evalInt_const env M₀ 264)
        have ha1 := evalInt_add64 (bas := .s) (evalInt_const env M₀ 264) hm1
        have hm2 := evalInt_mulLo64 (bas := .s) hcx64 (evalInt_const env M₀ 2)
        have ha2 := evalInt_add64 (bas := .s) ha1 hm2
        rw [evalInt_add64 (bas := .s) ha2 hby64, Option.some.injEq]
        simp only [int_add_mod_left, int_add_mod_right, int_mul_mod_left, int_mul_mod_right]
        have : (264 : ℤ) + (iter0 : ℤ) * 264 + (cid.x : ℤ) * 2 + ((box / 64 : ℕ) : ℤ) = (row : ℤ) := by
          dsimp [row]; push_cast; ring
        rw [this]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
      have hbase_e : evalInt env M₀ (.var (.tmapBase 448)) = some (mw.base : ℤ) := by
        simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
          LoopSummary.bindOuters, qLoop, cutThreadEnv, withCutVal, threadEnv, hmw]
      have hstr_e : evalInt env M₀ (.var (.tmapStride 448 1)) = some (sw : ℤ) := by
        simp [evalInt, SymTerm.evalVal, env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt,
          LoopSummary.bindOuters, qLoop, cutThreadEnv, withCutVal, threadEnv, hmw, hsw]
      have haddr : evalInt env M₀ t2257 = some (((mw.base : ℤ) + ((row : ℤ) * (sw / 4 : ℕ) + (box % 64 : ℕ)) * 4) % 2 ^ 64) := by
        dsimp only [t2257, t2242, t2241, t2243]
        exact eval_tma_2d_addr (eb := 4) hbase_e hstr_e (by decide) (by omega) hsw_lt hmw_base (by omega) hrow_small ht2236 ht2255
      have hH := F.hH
      dsimp only [memSpec, MemSpec.of, sm90_fp8_mqa_logits_spec] at hlay
      dsimp only [memSpec, MemSpec.of] at sz s i
      rcases sz with ⟨Sq, H, D, Skv, L_s⟩
      dsimp only [Sizes.Sq, Sizes.H, Sizes.D, Sizes.Skv, Sizes.L] at hH hrow_lt hlay
      subst hH
      cases hlay
      refine ⟨_, rfl, _, rfl, [(row : ℤ), (box % 64 : ℕ)],
        by simp [ViewElem.indicesAt, ht2258_46, ht2241], _, haddr, by decide, ?_⟩
      intro j hj; have hj0 : j = 0 := by omega
      subst hj0
      simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of, Spec.Shape.InShape]
      refine ⟨Or.inr ⟨⟨by omega, show (row : ℤ) < Sq by omega⟩, ⟨by omega, show ((box % 64 : ℕ) : ℤ) < 64 by omega⟩, trivial⟩, ?_⟩
      intro e he; rcases e with ⟨er, eh, ⟨⟩⟩
      change [((er : ℕ) : ℤ), ((eh : ℕ) : ℤ)] = _ at he
      simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
      obtain ⟨her, heh⟩ := he
      refine ⟨_, .float .fp32, .w32, ?_, rfl, rfl, rfl, Or.inl trivial⟩
      dsimp only [memSpec, MemSpec.of]
      have hstr_b : binding ((Layout.Expr.var "tensor_map_weights.stride").get (Layout.Expr.lit 1)).toString =
          some (.tensorMap "_ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4__param_9" 0 (.stride 0 4) (.int .w64 true)) := rfl
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, FloatFormat.regWidth?, FloatFormat.fp32, Width.bytes,
        Option.bind_some, hstr_b, hmw, hsw, her, heh]
    · cases hout

theorem read_events_land_under :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz)
      (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      SafeMqaLaunch sz →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts →
      ∀ r ∈ summary.reads, summary.NestedBoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts r := by
  intro L M₀ sz s i cuts hSafe hL hT hM hSp hpre _ r hr
  have F := extract_pre_facts hL hT hM hSp hpre
  dsimp only [summary] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- 20 `ks` / `ke` reads (4 math warpgroups × 4 + 1 TMA warp × 4)
  · exact read_kbound_lands F false false (fun _ h => (holdsIn_pbin_and_elim h).1)
  · exact read_kbound_lands F true false (fun _ h => (holdsIn_pbin_and_elim h).1)
  · exact read_kbound_lands F false true (fun _ h => (holdsIn_pbin_and_elim h).1)
  · exact read_kbound_lands F true true (fun _ h => (holdsIn_pbin_and_elim h).1)
  · exact read_kbound_lands F false false (fun _ h => (holdsIn_pbin_and_elim h).1)
  · exact read_kbound_lands F true false (fun _ h => (holdsIn_pbin_and_elim h).1)
  · exact read_kbound_lands F false true (fun _ h => (holdsIn_pbin_and_elim h).1)
  · exact read_kbound_lands F true true (fun _ h => (holdsIn_pbin_and_elim h).1)
  · exact read_kbound_lands F false false (fun _ h => (holdsIn_pbin_and_elim h).1)
  · exact read_kbound_lands F true false (fun _ h => (holdsIn_pbin_and_elim h).1)
  · exact read_kbound_lands F false true (fun _ h => (holdsIn_pbin_and_elim h).1)
  · exact read_kbound_lands F true true (fun _ h => (holdsIn_pbin_and_elim h).1)
  · exact read_kbound_lands F false false (fun _ h => (holdsIn_pbin_and_elim h).1)
  · exact read_kbound_lands F true false (fun _ h => (holdsIn_pbin_and_elim h).1)
  · exact read_kbound_lands F false true (fun _ h => (holdsIn_pbin_and_elim h).1)
  · exact read_kbound_lands F true true (fun _ h => (holdsIn_pbin_and_elim h).1)
  · exact read_kbound_lands F false false (fun _ h => (holdsIn_pbin_and_elim h).1)
  · exact read_kbound_lands F true false (fun _ h => (holdsIn_pbin_and_elim h).1)
  · exact read_kbound_lands F false true (fun _ h => (holdsIn_pbin_and_elim h).1)
  · exact read_kbound_lands F true true (fun _ h => (holdsIn_pbin_and_elim h).1)
  -- 4 `q` and `weights` TMA reads
  · exact read_q_tma_lands F hSafe false
  · exact read_w_tma_lands F hSafe false
  · exact read_q_tma_lands F hSafe true
  · exact read_w_tma_lands F hSafe true
  -- 14 `kv` and `kv_scales` compound-view TMA reads (`lift := .memory`)
  all_goals exact trivial

/-- Explicit safe-domain verification for `tensor_map_kv_scales` (matching `Disproof/Disproof.lean`):
under `SafeMqaLaunch sz` (`sz.Skv % 4 = 0`), `tensor_map_kv_scales` has exact extent `[sz.Skv, 1]`,
so every guarded `kv_scales` TMA load (sites `212, 240, 267, 294, 329, 359, 391`) satisfies
`0 ≤ idx < sz.Skv` (zero out-of-bounds reads past `kv_sf`). -/
theorem kv_scales_tmap_exact_under_safe
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {s : (memSpec (𝕜 := 𝕜)).State sz}
    {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hSafe : SafeMqaLaunch sz)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L) (hT : TmaMapsFit L) (hM : MemIntFits M₀)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ∃ mkvs : TensorMap, L.tmaps 320 = some mkvs ∧ mkvs.dims = [sz.Skv, 1] := by
  have F := extract_pre_facts hL hT hM hSp hpre
  obtain ⟨mkvs, hmkvs, _, hdims, _, _⟩ := F.hmkvs
  have hmod := hSafe.1
  exact ⟨mkvs, hmkvs, by rw [hdims]; congr 1; omega⟩

/-! ## 7. Active-Element Coverage (`active_elements_written_under`) -/

private def HasWriteFields (gdMain gdWg rowT colT : SymTerm) : Prop :=
  ∃ w ∈ summary.writes,
    w.guard = .app2 (.pbin .and) gdMain gdWg ∧
    w.elem = { view := 0, indices := [rowT, colT] } ∧
    w.loop = some writeLoop ∧
    w.boxElems = none ∧
    w.span = 1

private theorem ex_w0 : HasWriteFields t31 t35 t40 t45 := ⟨_, List.Mem.head _, rfl, rfl, rfl, rfl, rfl⟩
private theorem ex_w1 : HasWriteFields t213 t35 t40 t217 := ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, rfl, rfl, rfl, rfl⟩
private theorem ex_w2 : HasWriteFields t356 t35 t359 t360 := ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl, rfl, rfl, rfl, rfl⟩
private theorem ex_w3 : HasWriteFields t512 t35 t359 t514 := ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl, rfl, rfl, rfl, rfl⟩
private theorem ex_w4 : HasWriteFields t31 t649 t40 t45 := ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), rfl, rfl, rfl, rfl, rfl⟩
private theorem ex_w5 : HasWriteFields t213 t649 t40 t217 := ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))), rfl, rfl, rfl, rfl, rfl⟩
private theorem ex_w6 : HasWriteFields t356 t649 t359 t360 := ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))), rfl, rfl, rfl, rfl, rfl⟩
private theorem ex_w7 : HasWriteFields t512 t649 t359 t514 := ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))), rfl, rfl, rfl, rfl, rfl⟩
private theorem ex_w8 : HasWriteFields t31 t1170 t40 t45 := ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))), rfl, rfl, rfl, rfl, rfl⟩
private theorem ex_w9 : HasWriteFields t213 t1170 t40 t217 := ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))), rfl, rfl, rfl, rfl, rfl⟩
private theorem ex_w10 : HasWriteFields t356 t1170 t359 t360 := ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))), rfl, rfl, rfl, rfl, rfl⟩
private theorem ex_w11 : HasWriteFields t512 t1170 t359 t514 := ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))), rfl, rfl, rfl, rfl, rfl⟩
private theorem ex_w12 : HasWriteFields t31 t1691 t40 t45 := ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))), rfl, rfl, rfl, rfl, rfl⟩
private theorem ex_w13 : HasWriteFields t213 t1691 t40 t217 := ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))), rfl, rfl, rfl, rfl, rfl⟩
private theorem ex_w14 : HasWriteFields t356 t1691 t359 t360 := ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))), rfl, rfl, rfl, rfl, rfl⟩
private theorem ex_w15 : HasWriteFields t512 t1691 t359 t514 := ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))), rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 1600000 in
theorem active_elements_written_under
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {s : (memSpec (𝕜 := 𝕜)).State sz}
    {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (hSafe : SafeMqaLaunch sz)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L) (hT : TmaMapsFit L) (hM : MemIntFits M₀)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀)
    (ir : Fin sz.Sq) (ic : Fin sz.L) (hact : ActiveMqaElem i ir ic) :
    let idx : List ℤ := [(ir.val : ℤ), (ic.val : ℤ)]
    ∃ w ∈ summary.writes, w.elem.view = 0 ∧ ∃ cid t outers iter box,
      InGrid L summary.ntid cid t ∧
      LoopSummary.InOuterLoops w.loop (cutThreadEnv cuts L cid t) M₀ outers ∧
      LoopSummary.InIteration w.loop (LoopSummary.bindOuters (cutThreadEnv cuts L cid t) outers 0) M₀ iter ∧
      InBox w.boxElems box ∧
      HoldsIn (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀ w.guard ∧
      runPos idx w.span < w.span ∧
      (w.elem.indicesAt (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀).map
        (bumpLast · (runPos idx w.span)) = some idx := by
  have F := extract_pre_facts hL hT hM hSp hpre
  set r : ℕ := ir.val
  set c : ℕ := ic.val
  have hr_lt : r < sz.Sq := ir.isLt
  have hc_lt : c < sz.L := ic.isLt
  have hSq_64 : sz.Sq * 64 < 2 ^ 31 := hSafe.2.1
  have hSkv_31 : sz.Skv < 2 ^ 31 := hSafe.2.2
  -- Witness CTA and outer iteration
  set qBlk : ℕ := r / 2
  set rowOff : ℕ := r % 2
  set cx : ℕ := qBlk % 132
  set iter0 : ℕ := qBlk / 132
  set cid : Dim3 := ⟨cx, 0, 0⟩
  have hcx_lt : cx < 132 := Nat.mod_lt _ (by decide)
  have hqBlk_eq : cx + iter0 * 132 = qBlk := by dsimp [cx, iter0]; omega
  have hr_eq : qBlk * 2 + rowOff = r := by dsimp [qBlk, rowOff]; omega
  have hqBlk_lt : qBlk < (sz.Sq + 1) / 2 := by dsimp [qBlk]; omega
  have hnQ_eq : ((sz.Sq + 1) % 2 ^ 32) / 2 = (sz.Sq + 1) / 2 := by omega
  -- Row pair `(r0, r1c)` and key bounds `(ks0, ks1, ke0, ke1)`
  set r0 : ℕ := qBlk * 2
  set r1 : ℕ := qBlk * 2 + 1
  set r1c : ℕ := min r1 (sz.Sq - 1)
  have hr0_lt : r0 < sz.Sq := by dsimp [r0, qBlk]; omega
  have hr1c_lt : r1c < sz.Sq := by dsimp [r1c]; omega
  set ks0 : ℕ := i.cu_seq_len_k_start ⟨r0, hr0_lt⟩
  set ks1 : ℕ := i.cu_seq_len_k_start ⟨r1c, hr1c_lt⟩
  set ke0 : ℕ := i.cu_seq_len_k_end ⟨r0, hr0_lt⟩
  set ke1 : ℕ := i.cu_seq_len_k_end ⟨r1c, hr1c_lt⟩
  set kStartAl : ℕ := (min ks0 ks1) / 4 * 4
  set kEndMax : ℕ := max ke0 ke1
  set nKV : ℕ := ((255 + kEndMax - kStartAl) % 2 ^ 32) / 256
  have hv0 := F.hValid ⟨r0, hr0_lt⟩
  have hv1 := F.hValid ⟨r1c, hr1c_lt⟩
  -- Key index `kIdx = ks[r] + c`
  set ksR : ℕ := i.cu_seq_len_k_start ir
  set keR : ℕ := i.cu_seq_len_k_end ir
  have hkIdx_lt_keR : ksR + c < keR := hact
  have hksR_ge : kStartAl ≤ ksR := by
    dsimp [kStartAl, ks0, ks1, ksR]
    by_cases h0 : rowOff = 0
    · have hfin : ir = ⟨r0, hr0_lt⟩ := Fin.ext (by dsimp [r0, r]; omega)
      rw [hfin]; omega
    · have hfin : ir = ⟨r1c, hr1c_lt⟩ := Fin.ext (by dsimp [r1c, r1, r]; omega)
      rw [hfin]; omega
  have hkeR_le : keR ≤ kEndMax := by
    dsimp [kEndMax, ke0, ke1, keR]
    by_cases h0 : rowOff = 0
    · have hfin : ir = ⟨r0, hr0_lt⟩ := Fin.ext (by dsimp [r0, r]; omega)
      rw [hfin]; omega
    · have hfin : ir = ⟨r1c, hr1c_lt⟩ := Fin.ext (by dsimp [r1c, r1, r]; omega)
      rw [hfin]; omega
  set kIdx : ℕ := ksR + c
  set delta : ℕ := kIdx - kStartAl
  set iter1 : ℕ := delta / 256
  set rem : ℕ := delta % 256
  set wg : ℕ := rem / 64
  set warpInWg : ℕ := (rem % 64) / 16
  set sub16 : ℕ := rem % 16
  set laneDiv4 : ℕ := sub16 % 8
  set t : ℕ := wg * 128 + warpInWg * 32 + laneDiv4 * 4
  have hwg_lt : wg < 4 := by dsimp [wg, rem]; omega
  have ht_lt512 : t < 512 := by dsimp [t, wg, warpInWg, laneDiv4, sub16, rem]; omega
  have ht_lt : t < 640 := by omega
  have hgrid : InGrid L summary.ntid cid t :=
    ⟨by rw [F.hgx]; exact hcx_lt, by rw [F.hgy]; dsimp [cid]; decide, by rw [F.hgz]; dsimp [cid]; decide, ht_lt⟩
  have hdelta_lt : delta < kEndMax - kStartAl := by dsimp [delta, kIdx]; omega
  have hke0_le : ke0 ≤ sz.Skv := hv0.2.1
  have hke1_le : ke1 ≤ sz.Skv := hv1.2.1
  have hks0_le : ks0 ≤ ke0 := hv0.1
  have hks1_le : ks1 ≤ ke1 := hv1.1
  have hnKV_exact : nKV = (255 + kEndMax - kStartAl) / 256 := by
    dsimp [nKV]
    have hlt32 : 255 + kEndMax - kStartAl < 4294967296 := by
      have : kEndMax ≤ sz.Skv := by dsimp [kEndMax]; omega
      omega
    rw [Nat.mod_eq_of_lt hlt32]
  have hnKV_pos : 0 < nKV := by rw [hnKV_exact]; omega
  have hit1_lt : iter1 < nKV := by rw [hnKV_exact]; dsimp [iter1]; omega
  have hwg_cases : wg = 0 ∨ wg = 1 ∨ wg = 2 ∨ wg = 3 := by omega
  have hrow0_eq_fn : rowOff = 0 → r0 = r := by intro h0; dsimp [r0]; omega
  have hrow1_eq_fn : rowOff ≠ 0 → r1 = r ∧ r1c = r := by intro h1; dsimp [r1, r1c]; omega
  have hk_sub_lt_fn : sub16 < 8 → kStartAl + iter1 * 256 + (wg * 64 + warpInWg * 16 + laneDiv4) = kIdx := by
    intro hsub; dsimp [laneDiv4, sub16, warpInWg, wg, rem, iter1, delta] at *; omega
  have hk_sub_ge_fn : ¬ (sub16 < 8) → kStartAl + iter1 * 256 + (wg * 64 + warpInWg * 16 + laneDiv4) + 8 = kIdx := by
    intro hsub; dsimp [laneDiv4, sub16, warpInWg, wg, rem, iter1, delta] at *; omega
  have hnot_lt_ksR : ¬ ((kIdx : ℤ) < (ksR : ℤ)) := by dsimp [kIdx]; omega
  have hnot_ge_keR : ¬ ((keR : ℤ) ≤ (kIdx : ℤ)) := by dsimp [kIdx]; omega
  have hkIdx_sub_ksR : ((kIdx : ℤ) - (ksR : ℤ)) % 2 ^ 64 = (c : ℤ) := by dsimp [kIdx]; omega
  have ht_warp : (t / 32) * 16 + (t % 32) / 4 = wg * 64 + warpInWg * 16 + laneDiv4 := by
    dsimp [t, wg, warpInWg, laneDiv4, sub16, rem]; omega
  have hkIdx_small : kIdx < 2 ^ 31 := by
    have : kIdx < kEndMax := by dsimp [kIdx]; omega
    have : kEndMax ≤ sz.Skv := by dsimp [kEndMax]; omega
    omega
  have hsum_le : kStartAl + iter1 * 256 + (wg * 64 + warpInWg * 16 + laneDiv4) ≤ kIdx := by
    have h1 : iter1 * 256 + rem = delta := by dsimp [iter1, rem]; omega
    have h2 : wg * 64 + warpInWg * 16 + sub16 = rem := by dsimp [wg, warpInWg, sub16]; omega
    have h3 : laneDiv4 ≤ sub16 := by dsimp [laneDiv4]; omega
    dsimp [delta] at h1; omega
  have hmin_ks_lt : min ks0 ks1 < 2 ^ 32 := by omega
  have hsum_lt32 : kStartAl + iter1 * 256 + (wg * 64 + warpInWg * 16 + laneDiv4) < 2 ^ 32 := by omega
  have hsum8_lt32 : kStartAl + iter1 * 256 + (wg * 64 + warpInWg * 16 + laneDiv4) + 8 < 2 ^ 32 := by omega
  have hsum_lt64 : kStartAl + iter1 * 256 + (wg * 64 + warpInWg * 16 + laneDiv4) < 2 ^ 64 := by omega
  have hsum8_lt64 : kStartAl + iter1 * 256 + (wg * 64 + warpInWg * 16 + laneDiv4) + 8 < 2 ^ 64 := by omega
  have hr0_lt32 : r0 < 2 ^ 32 := by omega
  have hr1_lt32 : r1 < 2 ^ 32 := by dsimp [r1, qBlk]; omega
  have hit1_lt32 : iter1 < 2 ^ 32 := by
    have : kEndMax ≤ sz.Skv := by dsimp [kEndMax]; omega
    dsimp [iter1, delta]; omega
  have ht32_lt32 : t / 32 < 2 ^ 32 := by omega
  have ht32_4_lt32 : (t % 32) / 4 < 2 ^ 32 := by omega
  have ht_div128 : t / 128 = wg := by dsimp [t, wg, warpInWg, laneDiv4, sub16, rem]; omega
  -- Evaluate outer and inner loops at `(cid, t, iter0, iter1)`
  have hp0_t : cutThreadEnv cuts L cid t (.param 0 .w32) = some (.int (sz.Sq : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload_0]
  have hcx_t : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cx : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, cid]
  have hout_t := eval_outer_q_loop F hcx_lt hp0_t hcx_t
  have hcx_lt_nQ : cx < ((sz.Sq + 1) % 2 ^ 32) / 2 := by rw [hnQ_eq]; omega
  have hit0_lt : iter0 < (if cx < ((sz.Sq + 1) % 2 ^ 32) / 2
      then (((sz.Sq + 1) % 2 ^ 32) / 2 - cx - 1) / 132 else 0) + 1 := by
    rw [if_pos hcx_lt_nQ, hnQ_eq]
    have hlt_q : cx + iter0 * 132 < (sz.Sq + 1) / 2 := by rw [hqBlk_eq]; exact hqBlk_lt
    have hle1 : iter0 * 132 ≤ (sz.Sq + 1) / 2 - cx - 1 := by omega
    have hle2 := Nat.div_le_div_right (c := 132) hle1
    rw [Nat.mul_div_cancel _ (by decide)] at hle2
    omega
  have hout_pf : LoopSummary.InOuterLoops (some writeLoop) (cutThreadEnv cuts L cid t) M₀ [iter0] := by
    dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, writeLoop]
    exact ⟨⟨_, hout_t.2.2.1, by exact_mod_cast hit0_lt⟩, rfl⟩
  set envO := LoopSummary.bindOuters (cutThreadEnv cuts L cid t) [iter0] 0
  have hgd_t1_O : HoldsIn envO M₀ t1 := by
    have h0 := eval_outer_q_loop F hcx_lt (env := envO)
      (by simp [envO, LoopSummary.bindOuters, hp0_t]) (by simp [envO, LoopSummary.bindOuters, hcx_t])
    apply evalVal_of_evalInt; rw [h0.2.1, if_pos hcx_lt_nQ]
  have hInO := eval_inner_kv_setup F hcx_lt (env := envO)
    (by simp [envO, LoopSummary.bindOuters, hp0_t])
    (by simp [envO, LoopSummary.bindOuters, cutThreadEnv, withCutVal, threadEnv, F.hload_4])
    (by simp [envO, LoopSummary.bindOuters, cutThreadEnv, withCutVal, threadEnv, F.hload_16])
    (by simp [envO, LoopSummary.bindOuters, cutThreadEnv, withCutVal, threadEnv, F.hload_24])
    (by simp [envO, LoopSummary.bindOuters, hcx_t])
    (by simp [envO, LoopSummary.bindOuters])
    hgd_t1_O hit0_lt
  have hit1_pf : LoopSummary.InIteration (some writeLoop) envO M₀ iter1 := by
    dsimp only [LoopSummary.InIteration, writeLoop]
    have ht48_o := hInO.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [hqBlk_eq] at ht48_o
    exact ⟨_, ht48_o, by exact_mod_cast hit1_lt⟩
  set env := cutNestedIterBoxEnv cuts L cid t (some writeLoop) [iter0] iter1 none 0
  have hp0_e : env (.param 0 .w32) = some (.int (sz.Sq : ℤ)) := hp0_t
  have hp4_e : env (.param 4 .w32) = some (.int (sz.Skv : ℤ)) := by
    change cutThreadEnv cuts L cid t (.param 4 .w32) = _
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload_4]
  have hp16_e : env (.param 16 .w64) = some (.int (pBase L 16 : ℤ)) := by
    change cutThreadEnv cuts L cid t (.param 16 .w64) = _
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload_16]
  have hp24_e : env (.param 24 .w64) = some (.int (pBase L 24 : ℤ)) := by
    change cutThreadEnv cuts L cid t (.param 24 .w64) = _
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload_24]
  have hcx_e : env (.sreg .ctaidX) = some (.int (cx : ℤ)) := hcx_t
  have hit0_e : env (.iter 0) = some (.int (iter0 : ℤ)) := rfl
  have hit1_e : evalInt env M₀ (.var (.iter 1)) = some (iter1 : ℤ) := rfl
  have htid_e : evalInt env M₀ (.var .tid) = some (t : ℤ) := by
    change evalInt (cutThreadEnv cuts L cid t) M₀ (.var .tid) = _
    simp [evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv]
  have hout_e := eval_outer_q_loop F hcx_lt hp0_e hcx_e
  have ht1_1 : evalInt env M₀ t1 = some 1 := by rw [hout_e.2.1, if_pos hcx_lt_nQ]
  have hInE := eval_inner_kv_setup F hcx_lt hp0_e hp4_e hp16_e hp24_e hcx_e hit0_e
    (evalVal_of_evalInt ht1_1) hit0_lt
  obtain ⟨_, _, ht3, _, ht9, _, _, _, _, _, _, _, ht14, ht15,
    ht17, ht19, _, _, ht22, ht23, ht24, ht353, ht354, _, _⟩ := hInE
  clear hout_t hInO hout_e
  simp only [hqBlk_eq] at ht3 ht9 ht14 ht15 ht17 ht19 ht22 ht23 ht24 ht353 ht354
  have ht22_1 : evalInt env M₀ t22 = some 1 := by
    have hne0 : ((255 + kEndMax - kStartAl) % 2 ^ 32) / 256 ≠ 0 := by
      dsimp [nKV] at hnKV_pos; omega
    have ht22' : evalInt env M₀ t22 = some (if ((255 + kEndMax - kStartAl) % 2 ^ 32) / 256 = 0 then 0 else 1) := ht22
    rw [ht22', if_neg hne0]
  -- Evaluate `t33 = 1` and `t34 = wg`
  have ht33_1 : evalInt env M₀ t33 = some 1 := by
    dsimp only [t33, t32]
    have hand := evalInt_and32_b htid_e (evalInt_const env M₀ 4294967264) (by omega) (by decide)
    rw [nat_and_4294967264 t (by omega)] at hand
    have hne : evalInt env M₀ (.app2 (.setp .ne ⟨.s, .w32⟩)
        (.app2 (.ibin .and ⟨.b, .w32⟩) (.var .tid) (.const 4294967264)) (.const 512)) = some 1 := by
      rw [evalInt_setp_s32 (c := .ne) hand (evalInt_const env M₀ 512) (Int.natCast_nonneg _)
        (by omega) (by decide) (by decide), Option.some.injEq]
      simp only [Cmp.eval, decide_eq_true_eq]
      rw [if_pos (by omega)]
    have hle : evalInt env M₀ (.app1 .pnot (.app2 (.setp .gt ⟨.u, .w32⟩) (.var .tid) (.const 511))) = some 1 := by
      rw [evalInt_pnot (evalInt_setp_u32 (c := .gt) htid_e (evalInt_const env M₀ 511)), Option.some.injEq]
      simp [Cmp.eval, show ¬ ((511 : ℤ) < t) by omega]
    exact evalInt_pbin_and_intro hne hle
  have ht34_e : evalInt env M₀ t34 = some (wg : ℤ) := by
    dsimp only [t34]
    rw [evalInt_div_u32 htid_e (evalInt_const env M₀ 128) (by omega) (by decide), Option.some.injEq]
    have : t / 128 = wg := by dsimp [t, wg, warpInWg, laneDiv4, sub16, rem]; omega
    exact_mod_cast this
  have hwg_gd : evalInt env M₀ (if wg = 0 then t35 else if wg = 1 then t649 else if wg = 2 then t1170 else t1691) = some 1 := by
    have hcases : wg = 0 ∨ wg = 1 ∨ wg = 2 ∨ wg = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · simp only [h0, ↓reduceIte]; dsimp only [t35]
      refine evalInt_pbin_and_intro ht33_1 ?_
      rw [evalInt_setp_b64 (c := .eq) ht34_e (evalInt_const env M₀ 0), Option.some.injEq]
      simp [Cmp.eval, h0]
    · simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; dsimp only [t649]
      refine evalInt_pbin_and_intro ht33_1 ?_
      rw [evalInt_setp_b64 (c := .eq) ht34_e (evalInt_const env M₀ 1), Option.some.injEq]
      simp [Cmp.eval, h1]
    · simp only [h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; dsimp only [t1170]
      refine evalInt_pbin_and_intro ht33_1 ?_
      rw [evalInt_setp_b64 (c := .eq) ht34_e (evalInt_const env M₀ 2), Option.some.injEq]
      simp [Cmp.eval, h2]
    · simp only [h3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; dsimp only [t1691]
      refine evalInt_pbin_and_intro ht33_1 ?_
      rw [evalInt_setp_b64 (c := .eq) ht34_e (evalInt_const env M₀ 3), Option.some.injEq]
      simp [Cmp.eval, h3]
  -- Evaluate `t26 = wg * 4 + warpInWg`, `t28 = laneDiv4`, `t29`, `t211`, `t44`, `t216`
  have ht26 : evalInt env M₀ t26 = some ((t / 32 : ℕ) : ℤ) := by
    dsimp only [t26, t25]
    have hs1 := evalInt_shr32_u (k := 5) (by decide) htid_e
    rw [show (5 : ℤ).toNat = 5 from rfl] at hs1
    rw [show ((t / 2 ^ 5 : ℕ) : ℤ) % 2 ^ 32 = ((t / 32 : ℕ) : ℤ) by omega] at hs1
    have hs2 := evalInt_shl32 (bas := .u) (k := 5) (by decide) hs1
    rw [show (5 : ℤ).toNat = 5 from rfl] at hs2
    rw [show (((t / 32 : ℕ) : ℤ) * 2 ^ 5) % 2 ^ 32 = ((t / 32 * 32 : ℕ) : ℤ) by omega] at hs2
    have ha := evalInt_and32_b hs2 (evalInt_const env M₀ 480) (by omega) (by decide)
    rw [nat_and_480 (t / 32 * 32) (by omega) (by omega)] at ha
    rw [evalInt_shr32_u (k := 5) (by decide) ha, show (5 : ℤ).toNat = 5 from rfl, Option.some.injEq]; omega
  have ht28 : evalInt env M₀ t28 = some (((t % 32) / 4 : ℕ) : ℤ) := by
    dsimp only [t28]
    have hrem := evalInt_rem_u32 (vb := 32) htid_e (evalInt_const env M₀ 32) (by omega) (by decide)
    rw [evalInt_shr32_u (k := 2) (by decide) hrem, show (2 : ℤ).toNat = 2 from rfl, Option.some.injEq]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast ht32_4_lt32)
  have ht15' : evalInt env M₀ t15 = some (kStartAl : ℤ) := ht15
  have ht29 : evalInt env M₀ t29 = some ((kStartAl + iter1 * 256 + (wg * 64 + warpInWg * 16 + laneDiv4) : ℕ) : ℤ) := by
    dsimp only [t29, t27]
    have hsh1 := evalInt_shl32 (bas := .b) (k := 4) (by decide) ht26
    have ha1 := evalInt_add32 (bas := .s) ht15' hsh1
    have hm1 := evalInt_mulLo32 (bas := .s) hit1_e (evalInt_const env M₀ 1)
    have hsh2 := evalInt_shl32 (bas := .b) (k := 8) (by decide) hm1
    have ha2 := evalInt_add32 (bas := .s) ha1 hsh2
    rw [evalInt_add32 (bas := .s) ha2 ht28, Option.some.injEq]
    simp only [int_add_mod_left, int_add_mod_right, int_mul_mod_left, int_mul_mod_right,
      show (4 : ℤ).toNat = 4 from rfl, show (8 : ℤ).toNat = 8 from rfl]
    have hEq : (kStartAl : ℤ) + ((t / 32 : ℕ) : ℤ) * 2 ^ 4 + (iter1 : ℤ) * 1 * 2 ^ 8 + (((t % 32) / 4 : ℕ) : ℤ) =
        ((kStartAl + iter1 * 256 + (wg * 64 + warpInWg * 16 + laneDiv4) : ℕ) : ℤ) := by
      have : ((t / 32 : ℕ) : ℤ) * 16 + (((t % 32) / 4 : ℕ) : ℤ) =
          ((wg * 64 + warpInWg * 16 + laneDiv4 : ℕ) : ℤ) := by exact_mod_cast ht_warp
      push_cast; linarith
    rw [hEq]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hsum_lt32)
  have ht211 : evalInt env M₀ t211 = some ((kStartAl + iter1 * 256 + (wg * 64 + warpInWg * 16 + laneDiv4) + 8 : ℕ) : ℤ) := by
    dsimp only [t211]
    rw [evalInt_add32 (bas := .s) ht29 (evalInt_const env M₀ 8), Option.some.injEq]
    rw [← Nat.cast_ofNat (n := 8), ← Nat.cast_add]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hsum8_lt32)
  have ht14' : evalInt env M₀ t14 = some ((min ks0 ks1 : ℕ) : ℤ) := ht14
  have ht44 : evalInt env M₀ t44 = some ((kStartAl + iter1 * 256 + (wg * 64 + warpInWg * 16 + laneDiv4) : ℕ) : ℤ) := by
    dsimp only [t44, t41, t36, t42, t43]
    have h26 := evalInt_cvt_u32_u64 ht26 (Int.natCast_nonneg _) (by exact_mod_cast ht32_lt32)
    have h41 := evalInt_mulLo64 (bas := .s) h26 (evalInt_const env M₀ 16)
    have h36 := evalInt_cvt_u32_u64 ht28 (Int.natCast_nonneg _) (by exact_mod_cast ht32_4_lt32)
    have hi64 := evalInt_cvt_u32_u64 hit1_e (Int.natCast_nonneg _) (by exact_mod_cast hit1_lt32)
    have h42 := evalInt_mulLo64 (bas := .s) hi64 (evalInt_const env M₀ 256)
    have h14 := evalInt_cvt_u32_u64 ht14' (Int.natCast_nonneg _) (by exact_mod_cast hmin_ks_lt)
    have hd := evalInt_div_u64 h14 (evalInt_const env M₀ 4) (by exact_mod_cast (lt_trans hmin_ks_lt (by decide : 2 ^ 32 < 2 ^ 64))) (by decide)
    have h43 := evalInt_mulLo64 (bas := .s) hd (evalInt_const env M₀ 4)
    have h1 := evalInt_add64 (bas := .s) h41 h36
    have h2 := evalInt_add64 (bas := .s) h1 h42
    rw [evalInt_add64 (bas := .s) h2 h43, Option.some.injEq]
    simp only [int_add_mod_left, int_add_mod_right, int_mul_mod_left, int_mul_mod_right]
    have h43_eq : ((min ks0 ks1 / 4 : ℕ) : ℤ) * 4 = (kStartAl : ℤ) := by
      exact_mod_cast (rfl : (min ks0 ks1 / 4) * 4 = kStartAl)
    have htw : ((t / 32 : ℕ) : ℤ) * 16 + (((t % 32) / 4 : ℕ) : ℤ) =
        ((wg * 64 + warpInWg * 16 + laneDiv4 : ℕ) : ℤ) := by exact_mod_cast ht_warp
    have hlin : ((t / 32 : ℕ) : ℤ) * 16 + (((t % 32) / 4 : ℕ) : ℤ) + (iter1 : ℤ) * 256 + ((min ks0 ks1 / 4 : ℕ) : ℤ) * 4 =
        ((kStartAl + iter1 * 256 + (wg * 64 + warpInWg * 16 + laneDiv4) : ℕ) : ℤ) := by rw [h43_eq]; push_cast; linarith
    rw [hlin]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hsum_lt64)
  have ht216 : evalInt env M₀ t216 = some ((kStartAl + iter1 * 256 + (wg * 64 + warpInWg * 16 + laneDiv4) + 8 : ℕ) : ℤ) := by
    dsimp only [t216, t215, t41, t36, t42, t43]
    have h26 := evalInt_cvt_u32_u64 ht26 (Int.natCast_nonneg _) (by exact_mod_cast ht32_lt32)
    have h41 := evalInt_mulLo64 (bas := .s) h26 (evalInt_const env M₀ 16)
    have h36 := evalInt_cvt_u32_u64 ht28 (Int.natCast_nonneg _) (by exact_mod_cast ht32_4_lt32)
    have hi64 := evalInt_cvt_u32_u64 hit1_e (Int.natCast_nonneg _) (by exact_mod_cast hit1_lt32)
    have h42 := evalInt_mulLo64 (bas := .s) hi64 (evalInt_const env M₀ 256)
    have h14 := evalInt_cvt_u32_u64 ht14' (Int.natCast_nonneg _) (by exact_mod_cast hmin_ks_lt)
    have hd := evalInt_div_u64 h14 (evalInt_const env M₀ 4) (by exact_mod_cast (lt_trans hmin_ks_lt (by decide : 2 ^ 32 < 2 ^ 64))) (by decide)
    have h43 := evalInt_mulLo64 (bas := .s) hd (evalInt_const env M₀ 4)
    have h0 := evalInt_add64 (bas := .s) (evalInt_const env M₀ 8) h41
    have h1 := evalInt_add64 (bas := .s) h0 h36
    have h2 := evalInt_add64 (bas := .s) h1 h42
    rw [evalInt_add64 (bas := .s) h2 h43, Option.some.injEq]
    simp only [int_add_mod_left, int_add_mod_right, int_mul_mod_left, int_mul_mod_right]
    have h43_eq : ((min ks0 ks1 / 4 : ℕ) : ℤ) * 4 = (kStartAl : ℤ) := by
      exact_mod_cast (rfl : (min ks0 ks1 / 4) * 4 = kStartAl)
    have htw : ((t / 32 : ℕ) : ℤ) * 16 + (((t % 32) / 4 : ℕ) : ℤ) =
        ((wg * 64 + warpInWg * 16 + laneDiv4 : ℕ) : ℤ) := by exact_mod_cast ht_warp
    have hlin : (8 : ℤ) + ((t / 32 : ℕ) : ℤ) * 16 + (((t % 32) / 4 : ℕ) : ℤ) + (iter1 : ℤ) * 256 + ((min ks0 ks1 / 4 : ℕ) : ℤ) * 4 =
        ((kStartAl + iter1 * 256 + (wg * 64 + warpInWg * 16 + laneDiv4) + 8 : ℕ) : ℤ) := by rw [h43_eq]; push_cast; linarith
    rw [hlin]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hsum8_lt64)
  have ht40_e : evalInt env M₀ t40 = some (r0 : ℤ) :=
    evalInt_cvt_u32_u64 ht3 (Int.natCast_nonneg _) (by exact_mod_cast hr0_lt32)
  have ht359_e : evalInt env M₀ t359 = some (r1 : ℤ) :=
    evalInt_cvt_u32_u64 ht9 (Int.natCast_nonneg _) (by exact_mod_cast hr1_lt32)
  have ht23' : evalInt env M₀ t23 = some (ks0 : ℤ) := ht23
  have ht24' : evalInt env M₀ t24 = some (ks0 : ℤ) := ht24
  have ht17' : evalInt env M₀ t17 = some (ke0 : ℤ) := ht17
  have ht353' : evalInt env M₀ t353 = some (ks1 : ℤ) := ht353
  have ht354' : evalInt env M₀ t354 = some (ks1 : ℤ) := ht354
  have ht19' : evalInt env M₀ t19 = some (ke1 : ℤ) := ht19
  -- Pick write witness directly via `HasWriteFields` (O(1), zero `SymTerm` WHNF)
  have hpick : ∀ (gdMain gdWg rowT colT : SymTerm),
      HasWriteFields gdMain gdWg rowT colT →
      gdWg = (if wg = 0 then t35 else if wg = 1 then t649 else if wg = 2 then t1170 else t1691) →
      evalInt env M₀ gdMain = some 1 →
      evalInt env M₀ rowT = some (r : ℤ) →
      evalInt env M₀ colT = some (c : ℤ) →
      ∃ w ∈ summary.writes, w.elem.view = 0 ∧ ∃ cid' t' outers iter box,
        InGrid L summary.ntid cid' t' ∧
        LoopSummary.InOuterLoops w.loop (cutThreadEnv cuts L cid' t') M₀ outers ∧
        LoopSummary.InIteration w.loop (LoopSummary.bindOuters (cutThreadEnv cuts L cid' t') outers 0) M₀ iter ∧
        InBox w.boxElems box ∧
        HoldsIn (cutNestedIterBoxEnv cuts L cid' t' w.loop outers iter w.boxElems box) M₀ w.guard ∧
        runPos [(ir.val : ℤ), (ic.val : ℤ)] w.span < w.span ∧
        (w.elem.indicesAt (cutNestedIterBoxEnv cuts L cid' t' w.loop outers iter w.boxElems box) M₀).map
          (bumpLast · (runPos [(ir.val : ℤ), (ic.val : ℤ)] w.span)) =
          some [(ir.val : ℤ), (ic.val : ℤ)] := by
    intro gdMain gdWg rowT colT ⟨w, hw, hgd, helem, hlp, hbx, hsp⟩ hgdw hgm hrt hct
    refine ⟨w, hw, by rw [helem], cid, t, [iter0], iter1, 0, hgrid, by rw [hlp]; exact hout_pf,
      by rw [hlp]; exact hit1_pf, by rw [hbx]; trivial, ?_, by rw [hsp]; simp [runPos], ?_⟩
    · rw [hgd, hgdw, hlp, hbx]
      exact evalVal_of_evalInt (evalInt_pbin_and_intro hgm hwg_gd)
    · rw [helem, hlp, hbx, hsp]
      change (({ view := 0, indices := [rowT, colT] } : ViewElem).indicesAt env M₀).map (bumpLast · (runPos _ 1)) = _
      simp [ViewElem.indicesAt, hrt, hct, runPos, bumpLast_zero_local, r, c]
  by_cases hrow0 : rowOff = 0
  · have hr0_eq : r0 = r := hrow0_eq_fn hrow0
    have hfin0 : (⟨r0, hr0_lt⟩ : Fin sz.Sq) = ir := Fin.ext hr0_eq
    have hks0_eq : ks0 = ksR := by dsimp [ks0, ksR]; rw [hfin0]
    have hke0_eq : ke0 = keR := by dsimp [ke0, keR]; rw [hfin0]
    have hnot_lt_ks0 : ¬ ((kIdx : ℤ) < (ks0 : ℤ)) := hks0_eq ▸ hnot_lt_ksR
    have hnot_ge_ke0 : ¬ ((ke0 : ℤ) ≤ (kIdx : ℤ)) := hke0_eq ▸ hnot_ge_keR
    have hk_sub_ks0 : ((kIdx : ℤ) - (ks0 : ℤ)) % 2 ^ 64 = (c : ℤ) := hks0_eq ▸ hkIdx_sub_ksR
    by_cases hsub : sub16 < 8
    · have hk_eq := hk_sub_lt_fn hsub
      rw [hk_eq] at ht29 ht44
      have ht31_1 : evalInt env M₀ t31 = some 1 := by
        dsimp only [t31, t30]
        have hgt : evalInt env M₀ (.app2 (.setp .gt ⟨.u, .w32⟩) t24 t29) = some 0 := by
          rw [evalInt_setp_u32 (c := .gt) ht24' ht29, Option.some.injEq]
          simp [Cmp.eval, hnot_lt_ks0]
        have hge : evalInt env M₀ (.app2 (.setp .ge ⟨.u, .w32⟩) t29 t17) = some 0 := by
          rw [evalInt_setp_u32 (c := .ge) ht29 ht17', Option.some.injEq]
          simp [Cmp.eval, hnot_ge_ke0]
        have hp := evalInt_pnot_zero (evalInt_pbin_or_zero hgt hge)
        exact evalInt_pbin_and_intro ht1_1 (evalInt_pbin_and_intro ht22_1 hp)
      have ht45_c : evalInt env M₀ t45 = some (c : ℤ) := by
        dsimp only [t45]; rw [evalInt_sub64 (bas := .s) ht44 ht23', Option.some.injEq]; exact hk_sub_ks0
      rw [hr0_eq] at ht40_e
      rcases hwg_cases with hwg0 | hwg1 | hwg2 | hwg3
      · exact hpick t31 t35 t40 t45 ex_w0 (by simp [hwg0]) ht31_1 ht40_e ht45_c
      · exact hpick t31 t649 t40 t45 ex_w4 (by simp [hwg1]) ht31_1 ht40_e ht45_c
      · exact hpick t31 t1170 t40 t45 ex_w8 (by simp [hwg2]) ht31_1 ht40_e ht45_c
      · exact hpick t31 t1691 t40 t45 ex_w12 (by simp [hwg3]) ht31_1 ht40_e ht45_c
    · have hk_eq := hk_sub_ge_fn hsub
      rw [hk_eq] at ht211 ht216
      have ht213_1 : evalInt env M₀ t213 = some 1 := by
        dsimp only [t213, t212]
        have hgt : evalInt env M₀ (.app2 (.setp .gt ⟨.u, .w32⟩) t24 t211) = some 0 := by
          rw [evalInt_setp_u32 (c := .gt) ht24' ht211, Option.some.injEq]
          simp [Cmp.eval, hnot_lt_ks0]
        have hge : evalInt env M₀ (.app2 (.setp .ge ⟨.u, .w32⟩) t211 t17) = some 0 := by
          rw [evalInt_setp_u32 (c := .ge) ht211 ht17', Option.some.injEq]
          simp [Cmp.eval, hnot_ge_ke0]
        have hp := evalInt_pnot_zero (evalInt_pbin_or_zero hgt hge)
        exact evalInt_pbin_and_intro ht1_1 (evalInt_pbin_and_intro ht22_1 hp)
      have ht217_c : evalInt env M₀ t217 = some (c : ℤ) := by
        dsimp only [t217]; rw [evalInt_sub64 (bas := .s) ht216 ht23', Option.some.injEq]; exact hk_sub_ks0
      rw [hr0_eq] at ht40_e
      rcases hwg_cases with hwg0 | hwg1 | hwg2 | hwg3
      · exact hpick t213 t35 t40 t217 ex_w1 (by simp [hwg0]) ht213_1 ht40_e ht217_c
      · exact hpick t213 t649 t40 t217 ex_w5 (by simp [hwg1]) ht213_1 ht40_e ht217_c
      · exact hpick t213 t1170 t40 t217 ex_w9 (by simp [hwg2]) ht213_1 ht40_e ht217_c
      · exact hpick t213 t1691 t40 t217 ex_w13 (by simp [hwg3]) ht213_1 ht40_e ht217_c
  · obtain ⟨hr1_eq, hr1c_eq⟩ := hrow1_eq_fn hrow0
    have hfin1 : (⟨r1c, hr1c_lt⟩ : Fin sz.Sq) = ir := Fin.ext hr1c_eq
    have hks1_eq : ks1 = ksR := by dsimp [ks1, ksR]; rw [hfin1]
    have hke1_eq : ke1 = keR := by dsimp [ke1, keR]; rw [hfin1]
    have hnot_lt_ks1 : ¬ ((kIdx : ℤ) < (ks1 : ℤ)) := hks1_eq ▸ hnot_lt_ksR
    have hnot_ge_ke1 : ¬ ((ke1 : ℤ) ≤ (kIdx : ℤ)) := hke1_eq ▸ hnot_ge_keR
    have hk_sub_ks1 : ((kIdx : ℤ) - (ks1 : ℤ)) % 2 ^ 64 = (c : ℤ) := hks1_eq ▸ hkIdx_sub_ksR
    by_cases hsub : sub16 < 8
    · have hk_eq := hk_sub_lt_fn hsub
      rw [hk_eq] at ht29 ht44
      have ht356_1 : evalInt env M₀ t356 = some 1 := by
        dsimp only [t356, t355]
        have hgt : evalInt env M₀ (.app2 (.setp .gt ⟨.u, .w32⟩) t354 t29) = some 0 := by
          rw [evalInt_setp_u32 (c := .gt) ht354' ht29, Option.some.injEq]
          simp [Cmp.eval, hnot_lt_ks1]
        have hge : evalInt env M₀ (.app2 (.setp .ge ⟨.u, .w32⟩) t29 t19) = some 0 := by
          rw [evalInt_setp_u32 (c := .ge) ht29 ht19', Option.some.injEq]
          simp [Cmp.eval, hnot_ge_ke1]
        have hp := evalInt_pnot_zero (evalInt_pbin_or_zero hgt hge)
        exact evalInt_pbin_and_intro ht1_1 (evalInt_pbin_and_intro ht22_1 hp)
      have ht360_c : evalInt env M₀ t360 = some (c : ℤ) := by
        dsimp only [t360]; rw [evalInt_sub64 (bas := .s) ht44 ht353', Option.some.injEq]; exact hk_sub_ks1
      rw [hr1_eq] at ht359_e
      rcases hwg_cases with hwg0 | hwg1 | hwg2 | hwg3
      · exact hpick t356 t35 t359 t360 ex_w2 (by simp [hwg0]) ht356_1 ht359_e ht360_c
      · exact hpick t356 t649 t359 t360 ex_w6 (by simp [hwg1]) ht356_1 ht359_e ht360_c
      · exact hpick t356 t1170 t359 t360 ex_w10 (by simp [hwg2]) ht356_1 ht359_e ht360_c
      · exact hpick t356 t1691 t359 t360 ex_w14 (by simp [hwg3]) ht356_1 ht359_e ht360_c
    · have hk_eq := hk_sub_ge_fn hsub
      rw [hk_eq] at ht211 ht216
      have ht512_1 : evalInt env M₀ t512 = some 1 := by
        dsimp only [t512, t511]
        have hgt : evalInt env M₀ (.app2 (.setp .gt ⟨.u, .w32⟩) t354 t211) = some 0 := by
          rw [evalInt_setp_u32 (c := .gt) ht354' ht211, Option.some.injEq]
          simp [Cmp.eval, hnot_lt_ks1]
        have hge : evalInt env M₀ (.app2 (.setp .ge ⟨.u, .w32⟩) t211 t19) = some 0 := by
          rw [evalInt_setp_u32 (c := .ge) ht211 ht19', Option.some.injEq]
          simp [Cmp.eval, hnot_ge_ke1]
        have hp := evalInt_pnot_zero (evalInt_pbin_or_zero hgt hge)
        exact evalInt_pbin_and_intro ht1_1 (evalInt_pbin_and_intro ht22_1 hp)
      have ht514_c : evalInt env M₀ t514 = some (c : ℤ) := by
        dsimp only [t514]; rw [evalInt_sub64 (bas := .s) ht216 ht353', Option.some.injEq]; exact hk_sub_ks1
      rw [hr1_eq] at ht359_e
      rcases hwg_cases with hwg0 | hwg1 | hwg2 | hwg3
      · exact hpick t512 t35 t359 t514 ex_w3 (by simp [hwg0]) ht512_1 ht359_e ht514_c
      · exact hpick t512 t649 t359 t514 ex_w7 (by simp [hwg1]) ht512_1 ht359_e ht514_c
      · exact hpick t512 t1170 t359 t514 ex_w11 (by simp [hwg2]) ht512_1 ht359_e ht514_c
      · exact hpick t512 t1691 t359 t514 ex_w15 (by simp [hwg3]) ht512_1 ht359_e ht514_c

/-! ## 8. Full Structural Bundle & Axiom Audit -/

/-- Complete faithful Structural Correctness Bundle for partial-write `sm90_fp8_mqa_logits`
(`eaf9e9d8fe`) under `SafeMqaLaunch`:
- Unconditional `view_forms`, `output_places`, `cuts_hold`, `writes_land` (including `BLOCK_Q`-aligned
  padding writes in `allocated` when `Sq` is odd), `one_writer`, and `inactive_elements_unwritten`.
- Under `SafeMqaLaunch` (`Skv % 4 = 0`, `Sq * 64 < 2^31`, `Skv < 2^31`): `read_events_land` (all 38
  reads), `kv_scales_tmap_exact` (no OOB `kv_sf` TMA overread), and `active_elements_written`
  (every `(r, c)` with `ks[r] + c < ke[r]` is covered by a guarded write). -/
structure MqaStructuralBundle : Prop where
  view_forms : HasViewFormsOfLayout (memSpec (𝕜 := 𝕜))
  output_places : summary.NestedBoxOutputPlaces (memSpec (𝕜 := 𝕜))
  cuts_hold : ∀ L M₀ sz s i cuts,
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
    (memSpec (𝕜 := 𝕜)).pre L M₀ →
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
    summary.CutValSatisfies L M₀ cuts → ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAt L M₀ cuts cl
  writes_land : summary.NestedBoxWritesLand (memSpec (𝕜 := 𝕜))
  one_writer : summary.NestedBoxOneWriter (memSpec (𝕜 := 𝕜))
  read_events_land : ∀ L M₀ sz s i cuts, SafeMqaLaunch sz →
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
    (memSpec (𝕜 := 𝕜)).pre L M₀ →
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
    summary.CutValSatisfies L M₀ cuts → ∀ r ∈ summary.reads, summary.NestedBoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts r
  kv_scales_tmap_exact : ∀ L M₀ sz s i, SafeMqaLaunch sz →
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
    (memSpec (𝕜 := 𝕜)).pre L M₀ →
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
    ∃ mkvs : TensorMap, L.tmaps 320 = some mkvs ∧ mkvs.dims = [sz.Skv, 1]
  active_elements_written : ∀ L M₀ sz s i cuts, SafeMqaLaunch sz →
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
    (memSpec (𝕜 := 𝕜)).pre L M₀ →
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
    ∀ (ir : Fin sz.Sq) (ic : Fin sz.L), ActiveMqaElem i ir ic →
      let idx : List ℤ := [(ir.val : ℤ), (ic.val : ℤ)]
      ∃ w ∈ summary.writes, w.elem.view = 0 ∧ ∃ cid t outers iter box,
        InGrid L summary.ntid cid t ∧
        LoopSummary.InOuterLoops w.loop (cutThreadEnv cuts L cid t) M₀ outers ∧
        LoopSummary.InIteration w.loop (LoopSummary.bindOuters (cutThreadEnv cuts L cid t) outers 0) M₀ iter ∧
        InBox w.boxElems box ∧
        HoldsIn (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀ w.guard ∧
        runPos idx w.span < w.span ∧
        (w.elem.indicesAt (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀).map
          (bumpLast · (runPos idx w.span)) = some idx
  inactive_elements_unwritten : ∀ L M₀ sz s i cuts,
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
    (memSpec (𝕜 := 𝕜)).pre L M₀ →
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
    ∀ (ir : Fin sz.Sq) (ic : Fin sz.L), ¬ ActiveMqaElem i ir ic →
      ∀ w ∈ summary.writes, ∀ cid t outers iter box,
        ¬ w.NestedBoxOverlaps L M₀ summary.ntid cuts cid t outers iter box
          (pBase L 32 + (ir.val * pU32 L 8 + ic.val) * 4) 4

theorem all_structural : MqaStructuralBundle (𝕜 := 𝕜) where
  view_forms := view_forms
  output_places := output_places
  cuts_hold := cuts_hold
  writes_land := writes_land
  one_writer := one_writer
  read_events_land := read_events_land_under
  kv_scales_tmap_exact := fun _ _ _ _ _ hSafe hL hT hM hSp hpre =>
    kv_scales_tmap_exact_under_safe hSafe hL hT hM hSp hpre
  active_elements_written := fun _ _ _ _ _ _ hSafe hL hT hM hSp hpre ir ic hact =>
    active_elements_written_under hSafe hL hT hM hSp hpre ir ic hact
  inactive_elements_unwritten := fun _ _ _ _ _ _ hL hT hM hSp hpre ir ic hinact =>
    inactive_elements_unwritten hL hT hM hSp hpre ir ic hinact

end Main

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms cuts_hold
#print axioms output_places
#print axioms writes_land
#print axioms one_writer
#print axioms read_events_land_under
#print axioms kv_scales_tmap_exact_under_safe
#print axioms active_elements_written_under
#print axioms inactive_elements_unwritten
#print axioms all_structural

end DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.Structural
