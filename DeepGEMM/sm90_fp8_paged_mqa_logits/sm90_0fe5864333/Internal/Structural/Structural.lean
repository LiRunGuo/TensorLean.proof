import DeepGEMM.sm90_fp8_paged_mqa_logits.sm90_0fe5864333.Internal.Structural.Summary
import Reconstruct.SummaryTactic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Structural proof for DeepGEMM
`sm90_fp8_paged_mqa_logits` (`0fe5864333`: `kNextN = 1, kNumHeads = 64, kHeadDim = 128,
BLOCK_KV = 64, kIsVarlen = false, kIsContextLens2D = false, SPLIT_KV = 256,
kNumTMAThreads = 128, kNumMathThreads = 512, logits = fp32`).

### Faithful Safe-Domain & Runtime Scheduler Contract
- **`SafePagedMqaLaunch`**: excludes the verified all-zero `context_lens` OOB bug
  (`benchmarks/BugReports/DeepGEMM/unfiled/sm90_paged_mqa_zero_context_oob/issue.md`, where
  `schedule_meta[s] = (B, 0)` causes every SM's constructor at `site 106` to read
  `context_lens[B]` out-of-bounds) and enforces non-wrapping launch dimensions
  (`B * 64 < 2^31`, `L < 2^31`, `MB < 2^30`, `S < 2^30`, `B * block_table_stride + MB < 2^62`).
- **`SafePagedMqaRun`**: faithful `RunVal` contract for `SM90PagedMQALogitsScheduler`'s two
  CTA-uniform carried-register loops (`site 343` math warps and `site 183` TMA warps), stating
  that each SM `s < S` iterates over its `[schedule_meta[s], schedule_meta[s + 1])` split work
  items `(q, sp)` (`q < B`, `sp < splits(q)`), covering every active `(q, sp)` split.
- **Partial-Write Completeness**: proves `writes_land` (zero padding writes), `output_places`
  (via `outputPlacesNestedBoxRV_of_noPadding`), `one_writer` (via `oneWriterNestedBoxRV_of_span1_noPadding`),
  `read_events_land` (all 108 reads), `active_elements_written` (every `(b, 0, p)` with
  `p < splits(b) * 256`), and `inactive_elements_unwritten` (every `(b, 0, p)` with
  `splits(b) * 256 ≤ p < L`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option maxHeartbeats 1600000
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.StructuralCert
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_paged_mqa_logits
open _ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5_

namespace DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».Structural

/-! ## 1. Pure Arithmetic & Bitwise Helpers -/

private theorem nat_and_31 (n : ℕ) : n &&& 31 = n % 32 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 5

private theorem nat_shl4_and_48 (w : ℕ) (hw : w < 20) : (w * 16) &&& 48 = (w % 4) * 16 := by
  interval_cases w <;> decide

private theorem nat_or_mul64_add (a b : ℕ) (hb : b < 64) : (a * 64) ||| b = a * 64 + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have h1 : a * 64 = 2 ^ 6 * a := by ring
  have h2 : a * 64 + b = 2 ^ 6 * a + b := by ring
  rw [h2, Nat.testBit_two_pow_mul_add _ (by omega : b < 2 ^ 6), h1,
    show 2 ^ 6 * a = 2 ^ 6 * a + 0 by omega, Nat.testBit_two_pow_mul_add _ (by decide : 0 < 2 ^ 6)]
  by_cases hi : i < 6
  · simp [hi]
  · have hb0 : b.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ i)))
    simp [hi, hb0]

private theorem bumpLast_zero_local : ∀ (xs : List ℤ), bumpLast xs 0 = xs
  | [] => rfl
  | [x] => by simp [bumpLast]
  | x :: y :: rest => by simp [bumpLast, bumpLast_zero_local (y :: rest)]

private theorem int_add_mod_left (a b m : ℤ) : (a % m + b) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem int_add_mod_right (a b m : ℤ) : (a + b % m) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem int_mul_mod_left (a b m : ℤ) : (a % m * b) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem int_mul_mod_right (a b m : ℤ) : (a * (b % m)) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem ity_read_mod_eq (bas : Basic) (w : Width) (x : ℤ) :
    ITy.read ⟨bas, w⟩ x % 2 ^ w.bits = x % 2 ^ w.bits := by
  cases bas <;> simp only [ITy.read, toSigned, reduceCtorEq, ↓reduceIte]
  split_ifs
  · rw [show x - 2 ^ w.bits = x + (-1) * 2 ^ w.bits by ring, Int.add_mul_emod_self_right]
  · rfl

/-! ## 2. `evalIntRV` Helpers -/

section EvalRV
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem evalIntRV_eq_one_of_holds {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)}
    {M₀ : Mem 𝕜} {p : SymTerm} (h : HoldsInRV rv env M₀ p) :
    evalIntRV rv env M₀ p = some 1 := by
  dsimp only [HoldsInRV] at h; simp [evalIntRV, h]

private theorem holdsInRV_of_evalIntRV {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)}
    {M₀ : Mem 𝕜} {p : SymTerm} (h : evalIntRV rv env M₀ p = some 1) :
    HoldsInRV rv env M₀ p :=
  evalRunVal_of_evalIntRV h

private theorem evalIntRV_const_local {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (z : ℤ) :
    evalIntRV rv env M₀ (.const z) = some z := rfl

private theorem evalIntRV_add32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some y) :
    evalIntRV rv env M₀ (.app2 (.ibin .add ⟨bas, .w32⟩) a b) = some ((x + y) % 2 ^ 32) := by
  rw [evalIntRV_ibin (op := .add) (t := ⟨bas, .w32⟩) ha hb rfl]
  simp only [IBin.eval, Option.some.injEq]
  rw [Int.add_emod, ity_read_mod_eq bas .w32 x, ity_read_mod_eq bas .w32 y, ← Int.add_emod]; rfl

private theorem evalIntRV_add64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some y) :
    evalIntRV rv env M₀ (.app2 (.ibin .add ⟨bas, .w64⟩) a b) = some ((x + y) % 2 ^ 64) := by
  rw [evalIntRV_ibin (op := .add) (t := ⟨bas, .w64⟩) ha hb rfl]
  simp only [IBin.eval, Option.some.injEq]
  rw [Int.add_emod, ity_read_mod_eq bas .w64 x, ity_read_mod_eq bas .w64 y, ← Int.add_emod]; rfl

private theorem evalIntRV_mulLo64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hb : evalIntRV rv env M₀ b = some y) :
    evalIntRV rv env M₀ (.app2 (.ibin .mulLo ⟨bas, .w64⟩) a b) = some ((x * y) % 2 ^ 64) := by
  rw [evalIntRV_ibin (op := .mulLo) (t := ⟨bas, .w64⟩) ha hb rfl]
  simp only [IBin.eval, Option.some.injEq]
  rw [Int.mul_emod, ity_read_mod_eq bas .w64 x, ity_read_mod_eq bas .w64 y, ← Int.mul_emod]; rfl

private theorem evalIntRV_mulWide_u32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℕ}
    (ha : evalIntRV rv env M₀ a = some (va : ℤ)) (hb : evalIntRV rv env M₀ b = some (vb : ℤ))
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32) :
    evalIntRV rv env M₀ (.app2 (.mulWide ⟨.u, .w32⟩) a b) = some ((va * vb : ℕ) : ℤ) := by
  rw [evalIntRV_mulWide (t := ⟨.u, .w32⟩) (by decide) ha hb]
  simp only [ITy.read, Width.dbl, Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
  have hlt : va * vb < 2 ^ 64 := by
    calc va * vb < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt hva hvb
      _ = 2 ^ 64 := by decide
  rw [show (va : ℤ) * (vb : ℤ) = ((va * vb : ℕ) : ℤ) by push_cast; rfl]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalIntRV_div_u32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℕ}
    (ha : evalIntRV rv env M₀ a = some (va : ℤ)) (hb : evalIntRV rv env M₀ b = some (vb : ℤ))
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32) (hpos : 0 < vb) :
    evalIntRV rv env M₀ (.app2 (.ibin .div ⟨.u, .w32⟩) a b) = some ((va / vb : ℕ) : ℤ) := by
  have hr : IBin.div.eval ⟨.u, .w32⟩ (ITy.read ⟨.u, .w32⟩ (va : ℤ)) (ITy.read ⟨.u, .w32⟩ (vb : ℤ)) =
      some ((va / vb : ℕ) : ℤ) := by
    simp only [IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte, show (vb : ℤ) ≠ 0 by omega,
      Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), Option.some.injEq]
    norm_cast
  rw [evalIntRV_ibin (op := .div) (t := ⟨.u, .w32⟩) ha hb hr]
  simp only [Width.bits, Option.some.injEq]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hva)

private theorem evalIntRV_rem_u32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℕ}
    (ha : evalIntRV rv env M₀ a = some (va : ℤ)) (hb : evalIntRV rv env M₀ b = some (vb : ℤ))
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32) (hpos : 0 < vb) :
    evalIntRV rv env M₀ (.app2 (.ibin .rem ⟨.u, .w32⟩) a b) = some ((va % vb : ℕ) : ℤ) := by
  have hr : IBin.rem.eval ⟨.u, .w32⟩ (ITy.read ⟨.u, .w32⟩ (va : ℤ)) (ITy.read ⟨.u, .w32⟩ (vb : ℤ)) =
      some ((va % vb : ℕ) : ℤ) := by
    simp only [IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte, show (vb : ℤ) ≠ 0 by omega,
      Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), Option.some.injEq]
    norm_cast
  rw [evalIntRV_ibin (op := .rem) (t := ⟨.u, .w32⟩) ha hb hr]
  simp only [Width.bits, Option.some.injEq]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast Nat.lt_trans (Nat.mod_lt _ hpos) hvb)

private theorem evalIntRV_div_u64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℕ}
    (ha : evalIntRV rv env M₀ a = some (va : ℤ)) (hb : evalIntRV rv env M₀ b = some (vb : ℤ))
    (hva : va < 2 ^ 64) (hvb : vb < 2 ^ 64) (hpos : 0 < vb) :
    evalIntRV rv env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) a b) = some ((va / vb : ℕ) : ℤ) := by
  have hr : IBin.div.eval ⟨.u, .w64⟩ (ITy.read ⟨.u, .w64⟩ (va : ℤ)) (ITy.read ⟨.u, .w64⟩ (vb : ℤ)) =
      some ((va / vb : ℕ) : ℤ) := by
    simp only [IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte, show (vb : ℤ) ≠ 0 by omega,
      Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), Option.some.injEq]
    norm_cast
  rw [evalIntRV_ibin (op := .div) (t := ⟨.u, .w64⟩) ha hb hr]
  simp only [Width.bits, Option.some.injEq]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hva)

private theorem evalIntRV_div_s64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℕ}
    (ha : evalIntRV rv env M₀ a = some (va : ℤ)) (hb : evalIntRV rv env M₀ b = some (vb : ℤ))
    (hva : va < 2 ^ 63) (hvb : vb < 2 ^ 63) (hpos : 0 < vb) :
    evalIntRV rv env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) a b) = some ((va / vb : ℕ) : ℤ) := by
  have hread_a : ITy.read ⟨.s, .w64⟩ (va : ℤ) = (va : ℤ) := by simp only [ITy.read, toSigned, Width.bits]; omega
  have hread_b : ITy.read ⟨.s, .w64⟩ (vb : ℤ) = (vb : ℤ) := by simp only [ITy.read, toSigned, Width.bits]; omega
  have hr : IBin.div.eval ⟨.s, .w64⟩ (ITy.read ⟨.s, .w64⟩ (va : ℤ)) (ITy.read ⟨.s, .w64⟩ (vb : ℤ)) =
      some ((va / vb : ℕ) : ℤ) := by
    rw [hread_a, hread_b]
    simp only [IBin.eval, Width.bits, show (vb : ℤ) ≠ 0 by omega, ↓reduceIte,
      show ¬ ((va : ℤ) = -2 ^ (64 - 1) ∧ (vb : ℤ) = -1) by omega,
      Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), Option.some.injEq]
    norm_cast
  rw [evalIntRV_ibin (op := .div) (t := ⟨.s, .w64⟩) ha hb hr]
  simp only [Width.bits, Option.some.injEq]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega : va < 2 ^ 64))

private theorem evalIntRV_rem_s64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℕ}
    (ha : evalIntRV rv env M₀ a = some (va : ℤ)) (hb : evalIntRV rv env M₀ b = some (vb : ℤ))
    (hva : va < 2 ^ 63) (hvb : vb < 2 ^ 63) (hpos : 0 < vb) :
    evalIntRV rv env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) a b) = some ((va % vb : ℕ) : ℤ) := by
  have hread_a : ITy.read ⟨.s, .w64⟩ (va : ℤ) = (va : ℤ) := by simp only [ITy.read, toSigned, Width.bits]; omega
  have hread_b : ITy.read ⟨.s, .w64⟩ (vb : ℤ) = (vb : ℤ) := by simp only [ITy.read, toSigned, Width.bits]; omega
  have hr : IBin.rem.eval ⟨.s, .w64⟩ (ITy.read ⟨.s, .w64⟩ (va : ℤ)) (ITy.read ⟨.s, .w64⟩ (vb : ℤ)) =
      some ((va % vb : ℕ) : ℤ) := by
    rw [hread_a, hread_b]
    simp [IBin.eval, Width.bits, show vb ≠ 0 by omega, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
  rw [evalIntRV_ibin (op := .rem) (t := ⟨.s, .w64⟩) ha hb hr]
  simp only [Width.bits, Option.some.injEq]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast Nat.lt_trans (Nat.mod_lt _ hpos) (by omega : vb < 2 ^ 64))

private theorem evalIntRV_shl32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a : SymTerm} {va k : ℕ} {ck : ℤ}
    (ha : evalIntRV rv env M₀ a = some (va : ℤ)) (hk : k < 32) (hck : ck = (k : ℤ) := by rfl) :
    evalIntRV rv env M₀ (.app2 (.shl ⟨bas, .w32⟩) a (.const ck)) =
      some (((va * 2 ^ k) % 2 ^ 32 : ℕ) : ℤ) := by
  subst hck
  rw [evalIntRV_shl ha (evalIntRV_const_local _)]
  simp only [Width.bits, Int.toNat_natCast, show min k 32 = k by omega, Option.some.injEq]
  norm_cast

private theorem evalIntRV_shl64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a : SymTerm} {x : ℤ} {k : ℕ} {ck : ℤ}
    (ha : evalIntRV rv env M₀ a = some x) (hk : k < 64) (hck : ck = (k : ℤ) := by rfl) :
    evalIntRV rv env M₀ (.app2 (.shl ⟨bas, .w64⟩) a (.const ck)) =
      some ((x * 2 ^ k) % 2 ^ 64) := by
  subst hck
  rw [evalIntRV_shl ha (evalIntRV_const_local _)]
  simp only [Width.bits, Int.toNat_natCast, show min k 64 = k by omega, Option.some.injEq]

private theorem evalIntRV_shr32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {va k : ℕ} {ck : ℤ}
    (ha : evalIntRV rv env M₀ a = some (va : ℤ)) (hva : va < 2 ^ 32) (hk : k < 32)
    (hck : ck = (k : ℤ) := by rfl) :
    evalIntRV rv env M₀ (.app2 (.shr ⟨.u, .w32⟩) a (.const ck)) =
      some ((va / 2 ^ k : ℕ) : ℤ) := by
  subst hck
  rw [evalIntRV_shr ha (evalIntRV_const_local _)]
  simp only [Width.bits, ITy.read, reduceCtorEq, ↓reduceIte, Int.toNat_natCast,
    show min k 32 = k by omega, Option.some.injEq]
  have hq : (va : ℤ) / (2 : ℤ) ^ k = ((va / 2 ^ k : ℕ) : ℤ) := by norm_cast
  rw [hq]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hva)

private theorem evalIntRV_and32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℕ}
    (ha : evalIntRV rv env M₀ a = some (va : ℤ)) (hb : evalIntRV rv env M₀ b = some (vb : ℤ))
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32) :
    evalIntRV rv env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) a b) = some ((va &&& vb : ℕ) : ℤ) := by
  rw [evalIntRV_ibin (op := .and) (t := ⟨.b, .w32⟩) ha hb rfl]
  simp only [IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Option.some.injEq]
  have h1 : ((va : ℤ) % 2 ^ 32).toNat = va := by omega
  have h2 : ((vb : ℤ) % 2 ^ 32).toNat = vb := by omega
  rw [h1, h2]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast Nat.lt_of_le_of_lt Nat.and_le_left hva)

private theorem evalIntRV_or32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : ℕ}
    (ha : evalIntRV rv env M₀ a = some (va : ℤ)) (hb : evalIntRV rv env M₀ b = some (vb : ℤ))
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32) :
    evalIntRV rv env M₀ (.app2 (.ibin .or ⟨.b, .w32⟩) a b) = some ((va ||| vb : ℕ) : ℤ) := by
  rw [evalIntRV_ibin (op := .or) (t := ⟨.b, .w32⟩) ha hb rfl]
  simp only [IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte, bitsOf, Width.bits, Option.some.injEq]
  have h1 : ((va : ℤ) % 2 ^ 32).toNat = va := by omega
  have h2 : ((vb : ℤ) % 2 ^ 32).toNat = vb := by omega
  rw [h1, h2]
  have hor_lt : (va ||| vb) < 2 ^ 32 := Nat.or_lt_two_pow hva hvb
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hor_lt)

private theorem evalIntRV_cvt_u32_u64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {v : ℕ} (ha : evalIntRV rv env M₀ a = some (v : ℤ)) (hv : v < 2 ^ 32) :
    evalIntRV rv env M₀ (.app1 (.cvt false .w32 false .w64 .w64) a) = some (v : ℤ) := by
  rw [evalIntRV_cvt ha]
  simp only [Width.bits, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  omega

private theorem evalIntRV_cvt_s32_u64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {v : ℕ} (ha : evalIntRV rv env M₀ a = some (v : ℤ)) (hv : v < 2 ^ 31) :
    evalIntRV rv env M₀ (.app1 (.cvt true .w32 false .w64 .w64) a) = some (v : ℤ) := by
  rw [evalIntRV_cvt ha]
  simp only [Width.bits, toSigned, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  split_ifs <;> omega

private theorem evalIntRV_cvtData_u32_u64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {v : ℕ} (ha : evalIntRV rv env M₀ a = some (v : ℤ)) (hv : v < 2 ^ 32) :
    evalIntRV rv env M₀ (.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
      (.int false .w64) (.int false .w32) .w64 .w32) a) = some (v : ℤ) := by
  have hchop : Val.chop .w32 .w32 (Val.int (v : ℤ) : Val 𝕜) = some (.int (v : ℤ)) := rfl
  simp only [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, ↓reduceIte, Fn1.instr, Scratch.run, exec, Thread.eval, Scratch.thread,
    Scratch.regs, Scratch.r, RegFile.get, Thread.set, RegFile.set, Thread.next, upd,
    show (1 : ℕ) ≠ 0 from by decide, show (1 - 1 : ℕ) = 0 from rfl, List.getElem?_cons_zero,
    Option.getD_some, CTy.width, hchop, withSome, Val.bits?, CTy.ity, ITy.widen,
    Bool.false_eq_true, Width.bits, Option.some.injEq]
  omega

private theorem evalIntRV_carriedCta {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {s c i : ℕ} {a b : SymTerm} {cx th k z : ℤ}
    (hnone : rv.carried s c i th k = none)
    (hcx : env (.sreg .ctaidX) = some (.int cx))
    (ha : evalIntRV rv env M₀ a = some th) (hb : evalIntRV rv env M₀ b = some k)
    (hc : rv.carriedCta s c i cx th k = some (.int z)) :
    evalIntRV rv env M₀ (.app2 (.carried s c i) a b) = some z := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Fn2.evalVal, withRunVal, hnone, hcx, hc]

private theorem evalIntRV_initCell_w32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {addr : ℕ} {v : ℕ}
    (ha : evalIntRV rv env M₀ a = some (addr : ℤ))
    (hload : MemRead.load M₀ addr .w32 = some (.int (v : ℤ))) :
    evalIntRV rv env M₀ (.app1 (.initCell .w32) a) = some (v : ℤ) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    Fn1.evalVal, Fn1.isData, hload]

private theorem evalIntRV_setp_u32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {va vb : ℕ}
    (ha : evalIntRV rv env M₀ a = some (va : ℤ)) (hb : evalIntRV rv env M₀ b = some (vb : ℤ)) :
    evalIntRV rv env M₀ (.app2 (.setp c ⟨.u, .w32⟩) a b) =
      some (if c.eval (va : ℤ) (vb : ℤ) then 1 else 0) := by
  rw [evalIntRV_setp ha hb]; simp [ITy.read]

private theorem evalIntRV_setp_s32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {va vb : ℕ}
    (ha : evalIntRV rv env M₀ a = some (va : ℤ)) (hb : evalIntRV rv env M₀ b = some (vb : ℤ))
    (hva : va < 2 ^ 31) (hvb : vb < 2 ^ 31) :
    evalIntRV rv env M₀ (.app2 (.setp c ⟨.s, .w32⟩) a b) =
      some (if c.eval (va : ℤ) (vb : ℤ) then 1 else 0) := by
  rw [evalIntRV_setp ha hb]
  simp only [toSigned, Width.bits, ↓reduceIte, show ¬ (2 ^ (32 - 1) ≤ (va : ℤ)) by omega,
    show ¬ (2 ^ (32 - 1) ≤ (vb : ℤ)) by omega]

private theorem evalIntRV_pbin_and_intro {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} (ha : evalIntRV rv env M₀ a = some 1) (hb : evalIntRV rv env M₀ b = some 1) :
    evalIntRV rv env M₀ (.app2 (.pbin .and) a b) = some 1 := by
  rw [evalIntRV_pbin_and ha hb]; rfl

private theorem evalIntRV_zbin {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {op : ZBin} {a b : SymTerm} {va vb : ℤ}
    (ha : evalIntRV rv env M₀ a = some va) (hb : evalIntRV rv env M₀ b = some vb) :
    evalIntRV rv env M₀ (.app2 (.zbin op .int) a b) = op.evalInt .int va vb := by
  simp only [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Option.bind_some, Fn2.evalVal, Fn2.isData, Fn2.eval,
    Bool.false_eq_true, ↓reduceIte]
  cases h : op.evalInt .int va vb <;> simp

private theorem eval_tma_2d_addr_rv {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {baseT strT xT yT : SymTerm} {base str eb vx vy : ℕ} {ceb : ℤ}
    (hbase : evalIntRV rv env M₀ baseT = some (base : ℤ))
    (hstr : evalIntRV rv env M₀ strT = some (str : ℤ))
    (heb_pos : 0 < eb) (heb_dvd : str % eb = 0)
    (hstr_lt : str < 2 ^ 40) (hbase_lt : base < 2 ^ 64)
    (hvx_lt : vx < 2 ^ 31) (hvy_lt : vy < 2 ^ 31)
    (hx : evalIntRV rv env M₀ xT = some (vx : ℤ))
    (hy : evalIntRV rv env M₀ yT = some (vy : ℤ))
    (heb_lt : eb < 2 ^ 64 := by decide) (hceb : ceb = (eb : ℤ) := by rfl) :
    evalIntRV rv env M₀
      (.app2 (.ibin .add ⟨.u, .w64⟩)
        (.app2 (.ibin .add ⟨.u, .w64⟩) baseT
          (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) xT) (.const ceb)))
        (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) yT)
          (.app2 (.ibin .mulLo ⟨.u, .w64⟩)
            (.app2 (.ibin .div ⟨.u, .w64⟩) strT (.const ceb))
            (.const ceb)))) =
      some (((base : ℤ) + ((vy : ℤ) * (str / eb : ℕ) + (vx : ℕ)) * (eb : ℤ)) % 2 ^ 64) := by
  subst hceb
  have hx64 := evalIntRV_cvt_s32_u64 hx hvx_lt
  have hy64 := evalIntRV_cvt_s32_u64 hy hvy_lt
  have hxm := evalIntRV_mulLo64 (bas := .u) hx64 (evalIntRV_const_local (eb : ℤ))
  have hb1 := evalIntRV_add64 (bas := .u) hbase hxm
  have hdiv := evalIntRV_div_u64 hstr (evalIntRV_const_local (eb : ℤ)) (by omega) heb_lt heb_pos
  have hsm := evalIntRV_mulLo64 (bas := .u) hdiv (evalIntRV_const_local (eb : ℤ))
  have hym := evalIntRV_mulLo64 (bas := .u) hy64 hsm
  rw [evalIntRV_add64 (bas := .u) hb1 hym, Option.some.injEq]
  simp only [int_add_mod_left, int_add_mod_right, int_mul_mod_left, int_mul_mod_right]
  congr 1; ring

end EvalRV

/-! ## 3. Launch Preconditions, Safe Domain, and Scheduler Runtime Contract -/

section Main
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private def pBase (L : Launch 𝕜) (o : ℕ) : ℕ :=
  (MemRead.intAt? L.param o .w64).getD 0 |>.toNat

private def pU32 (L : Launch 𝕜) (o : ℕ) : ℕ :=
  (MemRead.intAt? L.param o .w32).getD 0 |>.toNat

/-- Safe launch domain for `sm90_fp8_paged_mqa_logits` (`0fe5864333`):
1. At least one request has non-zero `context_lens` (excludes the verified all-zero `context_lens`
   OOB bug `benchmarks/BugReports/DeepGEMM/unfiled/sm90_paged_mqa_zero_context_oob/issue.md`, where
   `schedule_meta[s] = (B, 0)` causes `site 106` to read `context_lens[B]` out-of-bounds).
2. Non-wrapping launch extents (`B * 64 < 2^31`, `L < 2^31`, `MB < 2^30`, `S < 2^30`,
   `B * block_table_stride + MB < 2^62`). -/
def SafePagedMqaLaunch (L : Launch 𝕜) (sz : Sizes)
    (i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S) : Prop :=
  (∃ b : Fin sz.B, ∃ t : Fin sz.Nn, 0 < i.context_lens b t) ∧
  sz.B * 64 < 2 ^ 31 ∧ sz.L < 2 ^ 31 ∧ sz.MB < 2 ^ 30 ∧ sz.S < 2 ^ 30 ∧
  sz.B * pU32 L 8 + sz.MB < 2 ^ 62

/-- Active output elements written by `sm90_fp8_paged_mqa_logits` (matching `f_machine`):
request `b`, token `0`, key position `p < splits(256, b) * 256`. -/
def ActivePagedElem {sz : Sizes}
    (i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S)
    (b : Fin sz.B) (p : Fin sz.L) : Prop :=
  p.val < i.toPagedMqaLogitsIn.splits 256 b * 256

/-- Faithful `RunVal` scheduler contract for `SM90PagedMQALogitsScheduler`'s two CTA-uniform
carried-register loops (`site 343` math warps, `site 183` TMA warps). -/
def SafePagedMqaRun (L : Launch 𝕜) (sz : Sizes)
    (i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S)
    (rv : RunVal 𝕜) : Prop :=
  -- All carried registers are CTA-uniform (`carriedCta`)
  (∀ s c reg th k, rv.carried s c reg th k = none) ∧
  -- Loop 343 (math warps): each CTA `s < S` iterates over valid splits `(q, sp)` strictly before `schedule_meta[s + 1]`
  (∀ s : Fin sz.S,
    ∃ n343 : ℕ, rv.ctaTrips 343 s.val = some n343 ∧
      ((i.schedule_meta s.castSucc 0 = i.schedule_meta s.succ 0 ∧
        i.schedule_meta s.castSucc 1 = i.schedule_meta s.succ 1) → n343 = 0) ∧
      ∀ iter < n343,
        ∃ (q : Fin sz.B) (sp : ℕ), sp < i.toPagedMqaLogitsIn.splits 256 q ∧
          rv.carriedCta 343 3 1011 s.val 0 iter = some (.int q.val) ∧
          rv.carriedCta 343 3 1007 s.val 0 iter = some (.int (sp * 4 : ℕ)) ∧
          (∃ nb : ℕ, nb < 2 ^ 30 ∧ rv.carriedCta 343 3 1013 s.val 0 iter = some (.int nb))) ∧
  -- Loop 343 coverage: every active split `(q, sp)` (`q < B`, `sp < splits(256, q)`) is executed by some CTA `s` and iteration `iter`
  (∀ (q : Fin sz.B) (sp : ℕ), sp < i.toPagedMqaLogitsIn.splits 256 q →
    ∃ (s : Fin sz.S) (iter n343 : ℕ),
      ¬ (i.schedule_meta s.castSucc 0 = i.schedule_meta s.succ 0 ∧
         i.schedule_meta s.castSucc 1 = i.schedule_meta s.succ 1) ∧
      rv.ctaTrips 343 s.val = some n343 ∧ iter < n343 ∧
      rv.carriedCta 343 3 1011 s.val 0 iter = some (.int q.val) ∧
      rv.carriedCta 343 3 1007 s.val 0 iter = some (.int (sp * 4 : ℕ))) ∧
  -- Loop 183 (TMA warps): each CTA `s < S` has bounded trips and valid carried registers
  (∀ s : Fin sz.S,
    ∃ n183 : ℕ, rv.ctaTrips 183 s.val = some n183 ∧ n183 < 2 ^ 31 ∧
      ∀ iter < n183,
        (∃ q : Fin sz.B, rv.carriedCta 183 3 1011 s.val 0 iter = some (.int q.val)) ∧
        (∃ kv : ℕ, kv < sz.L / 64 ∧ rv.carriedCta 183 3 1007 s.val 0 iter = some (.int kv)) ∧
        (∃ nb : ℕ, nb ≤ sz.MB ∧ rv.carriedCta 183 3 1013 s.val 0 iter = some (.int nb)) ∧
        (∃ q' : Fin sz.B, rv.carriedCta 183 3 1034 s.val 0 iter = some (.int q'.val)) ∧
        (∃ z, rv.carriedCta 183 3 1032 s.val 0 iter = some (.int z)) ∧
        (∃ z, rv.carriedCta 183 3 1010 s.val 0 iter = some (.int z)) ∧
        (∃ z, rv.carriedCta 183 3 1035 s.val 0 iter = some (.int z)) ∧
        (∃ z, rv.carriedCta 183 3 1036 s.val 0 iter = some (.int z)))

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
    (i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S) : Prop where
  hValid : PagedMqaLogitsIn.Valid sz.L i.toPagedMqaLogitsIn
  hSched : PagedMqaLogitsIn.ScheduleValid sz.SPLIT sz.S i.toPagedMqaLogitsIn i.schedule_meta
  hB_pos : 0 < sz.B
  hNn : sz.Nn = 1
  hH : sz.H = 64
  hD : sz.D = 128
  hBS : sz.BS = 64
  hL_pos : 0 < sz.L
  hSPLIT : sz.SPLIT = 256
  hL_div : sz.L % 256 = 0
  hgx : L.nctaid.x = sz.S
  hgy : L.nctaid.y = 1
  hgz : L.nctaid.z = 1
  hload_4 : MemRead.load L.param 4 .w32 = some (.int (sz.L : ℤ))
  hload_8 : MemRead.load L.param 8 .w32 = some (.int (pU32 L 8 : ℤ))
  hload_16 : MemRead.load L.param 16 .w64 = some (.int (pBase L 16 : ℤ))
  hload_24 : MemRead.load L.param 24 .w64 = some (.int (pBase L 24 : ℤ))
  hload_32 : MemRead.load L.param 32 .w64 = some (.int (pBase L 32 : ℤ))
  hload_48 : MemRead.load L.param 48 .w64 = some (.int (pBase L 48 : ℤ))
  hint_4 : MemRead.intAt? L.param 4 .w32 = some (sz.L : ℤ)
  hint_8 : MemRead.intAt? L.param 8 .w32 = some (pU32 L 8 : ℤ)
  hint_16 : MemRead.intAt? L.param 16 .w64 = some (pBase L 16 : ℤ)
  hint_24 : MemRead.intAt? L.param 24 .w64 = some (pBase L 24 : ℤ)
  hint_32 : MemRead.intAt? L.param 32 .w64 = some (pBase L 32 : ℤ)
  hint_48 : MemRead.intAt? L.param 48 .w64 = some (pBase L 48 : ℤ)
  hL_lt : sz.L < 2 ^ 32
  hbtStr_lt : pU32 L 8 < 2 ^ 32
  hb16_lt : pBase L 16 < 2 ^ 64
  hb24_lt : pBase L 24 < 2 ^ 64
  hb32_lt : pBase L 32 < 2 ^ 64
  hb48_lt : pBase L 48 < 2 ^ 64
  hSchedCell : ∀ (s : Fin (sz.S + 1)) (c : Fin 2),
    MemRead.load M₀ (pBase L 48 + (s.val * 2 + c.val) * 4) .w32 = some (.int (i.schedule_meta s c : ℤ)) ∧
    pBase L 48 + (s.val * 2 + c.val) * 4 + 4 ≤ 2 ^ 64 ∧ i.schedule_meta s c < 2 ^ 32
  hCtxCell : ∀ (b : Fin sz.B) (ht : 0 < sz.Nn),
    MemRead.load M₀ (pBase L 16 + b.val * 4) .w32 = some (.int (i.context_lens b ⟨0, ht⟩ : ℤ)) ∧
    pBase L 16 + b.val * 4 + 4 ≤ 2 ^ 64 ∧ i.context_lens b ⟨0, ht⟩ < 2 ^ 32
  hBtCell : ∀ (b : Fin sz.B) (k : Fin sz.MB),
    pBase L 32 + (b.val * pU32 L 8 + k.val) * 4 + 4 ≤ 2 ^ 64
  hLogitsCell : ∀ (b : Fin sz.B) (p : Fin sz.L),
    pBase L 24 + (b.val * sz.L + p.val) * 4 + 4 ≤ 2 ^ 64
  hmq : ∃ mq : TensorMap, L.tmaps 64 = some mq ∧ mq.elem = .w8 ∧ mq.dims = [128, sz.B * 64] ∧
    mq.wellFormed = true ∧ mq.base < 2 ^ 64 ∧ ∃ sq, mq.strides = [sq] ∧ sq % 16 = 0 ∧ sq < 2 ^ 40
  hmw : ∃ mw : TensorMap, L.tmaps 448 = some mw ∧ mw.elem = .w32 ∧ mw.dims = [64, sz.B] ∧
    mw.wellFormed = true ∧ mw.base < 2 ^ 64 ∧ ∃ sw, mw.strides = [sw] ∧ sw % 16 = 0 ∧ sw < 2 ^ 40

private theorem summary_ntid : summary.ntid = 640 := rfl
private theorem summary_params :
    summary.params = [(48, .w64), (16, .w64), (32, .w64), (8, .w32), (24, .w64), (4, .w32)] := rfl

theorem launch_fits_of_cuda {L : Launch 𝕜} (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  refine summary.launchFits_of_cuda (S := memSpec (𝕜 := 𝕜)) summary_ntid ?_ hL
  intro p hp
  rw [summary_params] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"schedule_meta", _, 0, .pointer (.int .w32 false), params[7], rfl,
      by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"context_lens", _, 0, .pointer (.int .w32 false), params[3], rfl,
      by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"block_table", _, 0, .pointer (.int .w32 false), params[5], rfl,
      by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"block_table_stride", _, 0, .int .w32 false, params[2], rfl,
      by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"logits", _, 0, .pointer (.float .fp32), params[4], rfl,
      by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩
  · exact ⟨"logits_stride", _, 0, .int .w32 false, params[1], rfl,
      by simp [memSpec, MemSpec.of, params], rfl, rfl, rfl, fun _ h => by cases h⟩

theorem view_forms : HasViewFormsOfLayout (memSpec (𝕜 := 𝕜)) := by
  dsimp only [HasViewFormsOfLayout, memSpec, MemSpec.of]
  intro sz layout hlay
  rcases sz with ⟨B, Nn, H, D, NP, BS, MB, L_s, S_s, SPLIT⟩
  dsimp only [sm90_fp8_paged_mqa_logits_spec] at hlay
  cases hlay
  refine ⟨?_, ?_⟩
  · intro view hv
    dsimp only at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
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
    ∀ L M₀ sz s i rv, SafePagedMqaLaunch L sz i → SafePagedMqaRun L sz i rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfiesRV L M₀ rv → ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAtRV L M₀ rv cl := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ cl hcl; cases hcl

private theorem tma_wellFormed_stride_facts {m : TensorMap} (hwf : m.wellFormed = true) :
    m.strides.length + 1 = m.dims.length ∧ ∀ s ∈ m.strides, s % 16 = 0 ∧ s < 2 ^ 40 := by
  dsimp only [TensorMap.wellFormed] at hwf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hwf
  exact ⟨hwf.1.1.1.1.1.2, fun s hs => hwf.1.2 s hs⟩

private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : (memSpec (𝕜 := 𝕜)).Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L) (hT : TmaMapsFit L) (hM : MemIntFits M₀)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    PreFacts L M₀ sz i := by
  have hp4 := hL.intParam_facts (off := 4) (w := .w32) (by rw [summary_params]; decide) (by decide)
  have hp8 := hL.intParam_facts (off := 8) (w := .w32) (by rw [summary_params]; decide) (by decide)
  have hp16 := hL.intParam_facts (off := 16) (w := .w64) (by rw [summary_params]; decide) (by decide)
  have hp24 := hL.intParam_facts (off := 24) (w := .w64) (by rw [summary_params]; decide) (by decide)
  have hp32 := hL.intParam_facts (off := 32) (w := .w64) (by rw [summary_params]; decide) (by decide)
  have hp48 := hL.intParam_facts (off := 48) (w := .w64) (by rw [summary_params]; decide) (by decide)
  obtain ⟨hld4, hint4, hlo4, hhi4⟩ := hp4
  obtain ⟨hld8, hint8, hlo8, hhi8⟩ := hp8
  obtain ⟨hld16, hint16, hlo16, hhi16⟩ := hp16
  obtain ⟨hld24, hint24, hlo24, hhi24⟩ := hp24
  obtain ⟨hld32, hint32, hlo32, hhi32⟩ := hp32
  obtain ⟨hld48, hint48, hlo48, hhi48⟩ := hp48
  simp only [Width.bits] at hhi4 hhi8 hhi16 hhi24 hhi32 hhi48
  have hpre_orig := hpre
  dsimp only [memSpec, MemSpec.of] at s i
  rcases sz with ⟨B, Nn, H, D, NP, BS, MB, L_s, S_s, SPLIT⟩
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_fp8_paged_mqa_logits_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨⟨⟨hValid, hB_pos, _, _, _, _, hBS, hL_pos, hL_mod⟩, hSched, _, _, _⟩, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, _, _, hctx_in, _, hsch_in, _, hB_in, hL_in, hSPLIT_in, hNn_in, hH_in, hD_in, _, hGrid_in, _⟩
  have hSPLIT_u := hSPLIT_in PUnit.unit
  have hNn_u := hNn_in PUnit.unit
  have hH_u := hH_in PUnit.unit
  have hD_u := hD_in PUnit.unit
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hSPLIT_u hNn_u hH_u hD_u hGrid_in
  have hSPLIT_eq : SPLIT = 256 := by omega
  have hNn_eq : Nn = 1 := by omega
  have hH_eq : H = 64 := by omega
  have hD_eq : D = 128 := by omega
  have hL_div : L_s % 256 = 0 := hSPLIT_eq ▸ hL_mod
  have hgx : L.nctaid.x = S_s := by omega
  have hgy : L.nctaid.y = 1 := by omega
  have hgz : L.nctaid.z = 1 := by omega
  have hL_eq : (L_s : ℤ) = paramInt L 4 .w32 := by
    have h := hL_in PUnit.unit
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint4] at h
    exact h.symm
  have hint0 : MemRead.intAt? L.param 0 .w32 = some (B : ℤ) := by
    have h := hB_in PUnit.unit
    cases h0 : MemRead.intAt? L.param 0 .w32 with
    | none =>
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h0] at h
    | some z =>
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h0] at h
      exact congrArg some h
  have h8_eq : (pU32 L 8 : ℤ) = paramInt L 8 .w32 := Int.toNat_of_nonneg hlo8
  have hb16_eq : (pBase L 16 : ℤ) = paramInt L 16 .w64 := Int.toNat_of_nonneg hlo16
  have hb24_eq : (pBase L 24 : ℤ) = paramInt L 24 .w64 := Int.toNat_of_nonneg hlo24
  have hb32_eq : (pBase L 32 : ℤ) = paramInt L 32 .w64 := Int.toNat_of_nonneg hlo32
  have hb48_eq : (pBase L 48 : ℤ) = paramInt L 48 .w64 := Int.toNat_of_nonneg hlo48
  dsimp only [memSpec, MemSpec.of] at hSp
  obtain ⟨_, _, _, _, _, hall⟩ := hSp
  have ⟨hmem, _, _, htmaps, _, _, _⟩ := hall { B, Nn, H, D, NP, BS, MB, L := L_s, S := S_s, SPLIT } s i hpre_orig
  have hSchedCell : ∀ (s' : Fin (S_s + 1)) (c' : Fin 2),
      MemRead.load M₀ (pBase L 48 + (s'.val * 2 + c'.val) * 4) .w32 = some (.int (i.schedule_meta s' c' : ℤ)) ∧
      pBase L 48 + (s'.val * 2 + c'.val) * 4 + 4 ≤ 2 ^ 64 ∧ i.schedule_meta s' c' < 2 ^ 32 := by
    intro s' c'
    have hv := hsch_in ⟨s', c', ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint48] at hv
    have hm := (hmem _ rfl).1
    dsimp only [sm90_fp8_paged_mqa_logits_spec] at hm
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hm
    have hmr := hm.2.2.2.2.2.2.2.1 _ rfl ⟨s', c', ⟨⟩⟩ (pBase L 48 + ((s'.val : ℤ) * 2 + (c'.val : ℤ)) * 4) (.int .w32 false) .w32 (by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint48, ← hb48_eq]) rfl
    simp only [Width.bytes] at hmr
    obtain ⟨h_lo, h_hi⟩ := hmr
    have h_addr : (pBase L 48 + ((s'.val : ℤ) * 2 + (c'.val : ℤ)) * 4).toNat = pBase L 48 + (s'.val * 2 + c'.val) * 4 := by omega
    have h_bound : pBase L 48 + (s'.val * 2 + c'.val) * 4 + 4 ≤ 2 ^ 64 := by omega
    cases hld : M₀.load (pBase L 48 + (s'.val * 2 + c'.val) * 4) .w32 with
    | none => rw [← hb48_eq, h_addr] at hv; simp [MemRead.intAt?, hld] at hv
    | some val =>
      cases val with
      | num _ | pair _ _ => rw [← hb48_eq, h_addr] at hv; simp [MemRead.intAt?, hld] at hv
      | int z =>
        rw [← hb48_eq, h_addr] at hv
        simp only [MemRead.intAt?, hld, Option.bind_some, SrcValue.Same, Option.map_some,
          Option.some.injEq, SrcValue.int.injEq] at hv
        have hz_eq : z = (i.schedule_meta s' c' : ℤ) := by
          rcases hv with ⟨_, h1⟩ | ⟨_, _, hne, _⟩
          · exact h1
          · cases hne
        subst hz_eq
        have hbd := hM _ .w32 _ hld
        exact ⟨hld, h_bound, by exact_mod_cast hbd.2⟩
  have hCtxCell : ∀ (b : Fin B) (ht : 0 < Nn),
      MemRead.load M₀ (pBase L 16 + b.val * 4) .w32 = some (.int (i.context_lens b ⟨0, ht⟩ : ℤ)) ∧
      pBase L 16 + b.val * 4 + 4 ≤ 2 ^ 64 ∧ i.context_lens b ⟨0, ht⟩ < 2 ^ 32 := by
    intro b ht
    have hv := hctx_in ⟨b, ⟨0, ht⟩, ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint16, hNn_eq] at hv
    have hm := (hmem _ rfl).1
    dsimp only [sm90_fp8_paged_mqa_logits_spec] at hm
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hm
    have hmr := hm.2.2.2.2.2.1 _ rfl ⟨b, ⟨0, ht⟩, ⟨⟩⟩ (pBase L 16 + (b.val : ℤ) * 4) (.int .w32 false) .w32 (by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint16, hNn_eq, ← hb16_eq]) rfl
    simp only [Width.bytes] at hmr
    obtain ⟨h_lo, h_hi⟩ := hmr
    have h_addr : (pBase L 16 + (b.val : ℤ) * 4).toNat = pBase L 16 + b.val * 4 := by omega
    have h_bound : pBase L 16 + b.val * 4 + 4 ≤ 2 ^ 64 := by omega
    cases hld : M₀.load (pBase L 16 + b.val * 4) .w32 with
    | none => rw [← hb16_eq, h_addr] at hv; simp [MemRead.intAt?, hld] at hv
    | some val =>
      cases val with
      | num _ | pair _ _ => rw [← hb16_eq, h_addr] at hv; simp [MemRead.intAt?, hld] at hv
      | int z =>
        rw [← hb16_eq, h_addr] at hv
        simp only [MemRead.intAt?, hld, Option.bind_some, SrcValue.Same, Option.map_some,
          Option.some.injEq, SrcValue.int.injEq] at hv
        have hz_eq : z = (i.context_lens b ⟨0, ht⟩ : ℤ) := by
          rcases hv with ⟨_, h1⟩ | ⟨_, _, hne, _⟩
          · exact h1
          · cases hne
        subst hz_eq
        have hbd := hM _ .w32 _ hld
        exact ⟨hld, h_bound, by exact_mod_cast hbd.2⟩
  have hBtCell : ∀ (b : Fin B) (k : Fin MB),
      pBase L 32 + (b.val * pU32 L 8 + k.val) * 4 + 4 ≤ 2 ^ 64 := by
    intro b k
    have hm := (hmem _ rfl).1
    dsimp only [sm90_fp8_paged_mqa_logits_spec] at hm
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hm
    have hmr := hm.2.2.2.2.2.2.1 _ rfl ⟨b, k, ⟨⟩⟩ (pBase L 32 + ((b.val : ℤ) * (pU32 L 8 : ℤ) + (k.val : ℤ)) * 4) (.int .w32 false) .w32 (by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint32, hint8, ← hb32_eq, ← h8_eq]) rfl
    simp only [Width.bytes] at hmr; omega
  have hLogitsCell : ∀ (b : Fin B) (p : Fin L_s),
      pBase L 24 + (b.val * L_s + p.val) * 4 + 4 ≤ 2 ^ 64 := by
    intro b p
    have hm := (hmem _ rfl).2
    dsimp only [sm90_fp8_paged_mqa_logits_spec] at hm
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hm
    have hmr := hm _ rfl ⟨b, ⟨0, show 0 < Nn by omega⟩, p, ⟨⟩⟩ (pBase L 24 + ((b.val : ℤ) * (L_s : ℤ) + (p.val : ℤ)) * 4) (.float .fp32) .w32 (by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, FloatFormat.regWidth?, FloatFormat.fp32,
        Width.bytes, Option.bind_some, hint24, hint4, hNn_eq, ← hb24_eq, ← hL_eq]) rfl
    simp only [Width.bytes] at hmr; omega
  obtain ⟨ht_in, _⟩ := htmaps _ rfl
  dsimp only [sm90_fp8_paged_mqa_logits_spec] at ht_in
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_in
  rcases ht_in with ⟨hq_map, _, _, _, hw_map, _⟩
  have hmq : ∃ mq : TensorMap, L.tmaps 64 = some mq ∧ mq.elem = .w8 ∧ mq.dims = [128, B * 64] ∧
      mq.wellFormed = true ∧ mq.base < 2 ^ 64 ∧ ∃ sq, mq.strides = [sq] ∧ sq % 16 = 0 ∧ sq < 2 ^ 40 := by
    have hv := hq_map.1 _ rfl ⟨⟨0, hB_pos⟩, ⟨0, show 0 < Nn by omega⟩, ⟨0, show 0 < H by omega⟩, ⟨0, show 0 < D by omega⟩, ⟨⟩⟩ "tensor_map_q" rfl
      _ 0 (.float .e4m3fn) rfl (params[8]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mq, hmq_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : mq.dims = [128, B * 64] := by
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
              SrcValue.mul, SrcValue.toInt, Option.bind_some, hint0] at hext'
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
  have hmw : ∃ mw : TensorMap, L.tmaps 448 = some mw ∧ mw.elem = .w32 ∧ mw.dims = [64, B] ∧
      mw.wellFormed = true ∧ mw.base < 2 ^ 64 ∧ ∃ sw, mw.strides = [sw] ∧ sw % 16 = 0 ∧ sw < 2 ^ 40 := by
    have hv := hw_map.1 _ rfl ⟨⟨0, hB_pos⟩, ⟨0, show 0 < Nn by omega⟩, ⟨0, show 0 < H by omega⟩, ⟨⟩⟩ "tensor_map_weights" rfl
      _ 0 (.float .fp32) rfl (params[11]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨mw, hmw_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    have hdims : mw.dims = [64, B] := by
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
              SrcValue.mul, SrcValue.toInt, Option.bind_some, hint0] at hext'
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
  exact ⟨hValid, hSched, hB_pos, hNn_eq, hH_eq, hD_eq, hBS, hL_pos, hSPLIT_eq, hL_div,
    hgx, hgy, hgz,
    by rwa [← hL_eq] at hld4, by rwa [← h8_eq] at hld8,
    by rwa [← hb16_eq] at hld16, by rwa [← hb24_eq] at hld24,
    by rwa [← hb32_eq] at hld32, by rwa [← hb48_eq] at hld48,
    by rwa [← hL_eq] at hint4, by rwa [← h8_eq] at hint8,
    by rwa [← hb16_eq] at hint16, by rwa [← hb24_eq] at hint24,
    by rwa [← hb32_eq] at hint32, by rwa [← hb48_eq] at hint48,
    show L_s < 2 ^ 32 by omega, by omega, by omega, by omega, by omega, by omega,
    hSchedCell, hCtxCell, hBtCell, hLogitsCell, hmq, hmw⟩

/-! ## 4. Scheduler Metadata & Loop-Body Evaluation -/

/-- Under `SafePagedMqaLaunch` (`∃ b t, 0 < context_lens[b, t]`), `ScheduleValid` guarantees that
for every SM `s < S`, `schedule_meta[s, 0] < B` and `schedule_meta[s, 1] < splits(256, start_q)`,
and for `s + 1 ≤ S`, either `schedule_meta[s + 1, 0] < B` or `(schedule_meta[s + 1, 0] = B ∧ schedule_meta[s + 1, 1] = 0)`. -/
private abbrev toNat0 (x : Tensor ℕ []) : ℕ := x

private theorem sched_bounds {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    (F : PreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i) (s : Fin sz.S) :
    (∃ hsq : toNat0 (i.schedule_meta s.castSucc 0) < sz.B,
      toNat0 (i.schedule_meta s.castSucc 1) < i.toPagedMqaLogitsIn.splits 256 ⟨toNat0 (i.schedule_meta s.castSucc 0), hsq⟩ ∧
      toNat0 (i.schedule_meta s.castSucc 1) * 256 < sz.L) ∧
    (toNat0 (i.schedule_meta s.succ 0) < sz.B ∨ (toNat0 (i.schedule_meta s.succ 0) = sz.B ∧ toNat0 (i.schedule_meta s.succ 1) = 0)) ∧
    toNat0 (i.schedule_meta s.succ 1) * 256 ≤ sz.L ∧
    (toNat0 (i.schedule_meta s.castSucc 0) < toNat0 (i.schedule_meta s.succ 0) ∨
      (toNat0 (i.schedule_meta s.castSucc 0) = toNat0 (i.schedule_meta s.succ 0) ∧
        toNat0 (i.schedule_meta s.castSucc 1) ≤ toNat0 (i.schedule_meta s.succ 1))) := by
  have hS := F.hSched
  have hNn := F.hNn
  have hL_pos := F.hL_pos
  have hL_div := F.hL_div
  rw [F.hSPLIT] at hS
  obtain ⟨h0, hlast, hitem, hmono⟩ := hS
  dsimp only [GetElem.getElem] at h0 hlast hitem hmono
  have hnot_all_zero : ¬ (∀ b : Fin sz.B, (Tensor.getOr (i.toPagedMqaLogitsIn.context_lens b) (sz.Nn - 1) 0 + 256 - 1) / 256 = 0) := by
    obtain ⟨b0, t0, hpos⟩ := hSafe.1
    intro hall
    have hb0 := hall b0
    have ht0 : t0.val = 0 := by have := t0.isLt; omega
    set c0 : ℕ := i.context_lens b0 t0
    have hget : Tensor.getOr (i.toPagedMqaLogitsIn.context_lens b0) (sz.Nn - 1) 0 = c0 := by
      have hsub : sz.Nn - 1 = 0 := by omega
      rw [hsub]
      simp only [Tensor.getOr, show (0 : ℕ) < sz.Nn by omega, ↓reduceDIte]
      change i.context_lens b0 ⟨0, by omega⟩ = i.context_lens b0 t0
      congr 1; exact Fin.ext ht0.symm
    change (Tensor.getOr (i.toPagedMqaLogitsIn.context_lens b0) (sz.Nn - 1) 0 + 256 - 1) / 256 = 0 at hb0
    rw [hget] at hb0
    have hpos' : 0 < c0 := hpos
    omega
  have hsplits_le : ∀ b : Fin sz.B, i.toPagedMqaLogitsIn.splits 256 b * 256 ≤ sz.L := by
    intro b
    dsimp only [PagedMqaLogitsIn.splits, GetElem.getElem]
    set c : ℕ := i.context_lens b ⟨0, by omega⟩
    have hcl : c ≤ sz.L := (F.hValid.2 b ⟨0, by omega⟩).1
    have hget : Tensor.getOr (i.toPagedMqaLogitsIn.context_lens b) (sz.Nn - 1) 0 = c := by
      have hsub : sz.Nn - 1 = 0 := by omega
      rw [hsub]; simp only [Tensor.getOr, show (0 : ℕ) < sz.Nn by omega, ↓reduceDIte]; rfl
    change max 1 ((Tensor.getOr (i.toPagedMqaLogitsIn.context_lens b) (sz.Nn - 1) 0 + 256 - 1) / 256) * 256 ≤ sz.L
    rw [hget]
    have hL256 : 256 ≤ sz.L := by omega
    have hdiv : (c + 256 - 1) / 256 * 256 ≤ sz.L := by
      have h1 : sz.L = (sz.L / 256) * 256 := by omega
      have h2 : (c + 256 - 1) / 256 ≤ sz.L / 256 := by omega
      nlinarith
    rcases le_total 1 ((c + 256 - 1) / 256) with hm | hm
    · rw [max_eq_right hm]; exact hdiv
    · rw [max_eq_left hm]; omega
  have hs_item : ∃ hsq : toNat0 (i.schedule_meta s.castSucc 0) < sz.B,
      toNat0 (i.schedule_meta s.castSucc 1) < i.toPagedMqaLogitsIn.splits 256 ⟨toNat0 (i.schedule_meta s.castSucc 0), hsq⟩ ∧
      toNat0 (i.schedule_meta s.castSucc 1) * 256 < sz.L := by
    rcases hitem s with ⟨hall, _⟩ | ⟨b, hbeq, hsp⟩
    · exact absurd hall hnot_all_zero
    · have hsq_lt : toNat0 (i.schedule_meta s.castSucc 0) < sz.B := by rw [← hbeq]; exact b.isLt
      refine ⟨hsq_lt, ?_, ?_⟩
      · have hfin : (⟨toNat0 (i.schedule_meta s.castSucc 0), hsq_lt⟩ : Fin sz.B) = b := Fin.ext hbeq.symm
        rw [hfin]; exact hsp
      · have hle := hsplits_le b
        have hsp' : toNat0 (i.schedule_meta s.castSucc 1) < i.toPagedMqaLogitsIn.splits 256 b := hsp
        have hlt : (toNat0 (i.schedule_meta s.castSucc 1) + 1) * 256 ≤ i.toPagedMqaLogitsIn.splits 256 b * 256 :=
          Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt hsp')
        omega
  have heq_item : (toNat0 (i.schedule_meta s.succ 0) < sz.B ∨ (toNat0 (i.schedule_meta s.succ 0) = sz.B ∧ toNat0 (i.schedule_meta s.succ 1) = 0)) ∧
      toNat0 (i.schedule_meta s.succ 1) * 256 ≤ sz.L := by
    by_cases hlast_s : s.val + 1 = sz.S
    · have hfin : s.succ = Fin.last sz.S := Fin.ext (by simp [hlast_s])
      rw [hfin]
      have he0 : toNat0 (i.schedule_meta (Fin.last sz.S) 0) = sz.B := congrArg Prod.fst hlast
      have he1 : toNat0 (i.schedule_meta (Fin.last sz.S) 1) = 0 := congrArg Prod.snd hlast
      exact ⟨Or.inr ⟨he0, he1⟩, by rw [he1]; omega⟩
    · let s' : Fin sz.S := ⟨s.val + 1, by have := s.isLt; omega⟩
      have hfin : s.succ = s'.castSucc := Fin.ext rfl
      rw [hfin]
      rcases hitem s' with ⟨hall, _⟩ | ⟨b, hbeq, hsp⟩
      · exact absurd hall hnot_all_zero
      · have hle := hsplits_le b
        have hsp' : toNat0 (i.schedule_meta s'.castSucc 1) < i.toPagedMqaLogitsIn.splits 256 b := hsp
        have hlt : toNat0 (i.schedule_meta s'.castSucc 1) * 256 < sz.L := by
          have : (toNat0 (i.schedule_meta s'.castSucc 1) + 1) * 256 ≤ i.toPagedMqaLogitsIn.splits 256 b * 256 :=
            Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt hsp')
          omega
        exact ⟨Or.inl (by rw [← hbeq]; exact b.isLt), by omega⟩
  exact ⟨hs_item, heq_item.1, heq_item.2, hmono s⟩

private theorem eval_sched_terms {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {s : Fin sz.S}
    (F : PreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i)
    (hp48 : env (.param 48 .w64) = some (.int (pBase L 48 : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int (s.val : ℤ))) :
    let sq : ℕ := toNat0 (i.schedule_meta s.castSucc 0)
    let ssp : ℕ := toNat0 (i.schedule_meta s.castSucc 1)
    let eq : ℕ := toNat0 (i.schedule_meta s.succ 0)
    let esp : ℕ := toNat0 (i.schedule_meta s.succ 1)
    evalIntRV rv env M₀ t0 = some ((pBase L 48 + (s.val * 2) * 4 : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ t1 = some (sq : ℤ) ∧
    evalIntRV rv env M₀ t2 = some ((pBase L 48 + ((s.val + 1) * 2) * 4 : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ t3 = some (eq : ℤ) ∧
    evalIntRV rv env M₀ t4 = some ((pBase L 48 + (s.val * 2 + 1) * 4 : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ t5 = some ((ssp * 4 : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ t6 = some ((pBase L 48 + ((s.val + 1) * 2 + 1) * 4 : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ t7 = some ((esp * 4 : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ t8 = some (if sq = eq ∧ ssp = esp then 1 else 0) ∧
    evalIntRV rv env M₀ t9 = some (if sq = eq ∧ ssp = esp then 0 else 1) ∧
    evalIntRV rv env M₀ t69 = some (if sq = eq ∧ ssp = esp then 0 else 1) := by
  have hb := sched_bounds F hSafe s
  have hS_lt : sz.S < 2 ^ 30 := hSafe.2.2.2.2.1
  have hL_lt : sz.L < 2 ^ 31 := hSafe.2.2.1
  have hB_lt : sz.B < 2 ^ 31 := by have := hSafe.2.1; omega
  have hsc00 := F.hSchedCell s.castSucc 0
  have hsc01 := F.hSchedCell s.castSucc 1
  have hsc10 := F.hSchedCell s.succ 0
  have hsc11 := F.hSchedCell s.succ 1
  have hp48_e : evalIntRV rv env M₀ (.var (.param 48 .w64)) = some (pBase L 48 : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, hp48]
  have hcx_e : evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some (s.val : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, hcx]
  have ht0 : evalIntRV rv env M₀ t0 = some ((pBase L 48 + (s.val * 2) * 4 : ℕ) : ℤ) := by
    dsimp only [t0]
    have hm := evalIntRV_mulWide_u32 hcx_e (evalIntRV_const_local 8) (by have := s.isLt; omega) (by decide)
    rw [evalIntRV_add64 (bas := .s) hp48_e hm, Option.some.injEq]
    have h1 : (pBase L 48 : ℤ) + ((s.val * 8 : ℕ) : ℤ) = ((pBase L 48 + (s.val * 2) * 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show pBase L 48 + (s.val * 2) * 4 < 2 ^ 64 by have := hsc00.2.1; simp at this; omega))
  have ht1 : evalIntRV rv env M₀ t1 = some (i.schedule_meta s.castSucc 0 : ℤ) :=
    evalIntRV_initCell_w32 ht0 (by simpa using hsc00.1)
  have ht2 : evalIntRV rv env M₀ t2 = some ((pBase L 48 + ((s.val + 1) * 2) * 4 : ℕ) : ℤ) := by
    dsimp only [t2]
    rw [evalIntRV_add64 (bas := .b) ht0 (evalIntRV_const_local 8), Option.some.injEq]
    have h1 : ((pBase L 48 + (s.val * 2) * 4 : ℕ) : ℤ) + 8 = ((pBase L 48 + ((s.val + 1) * 2) * 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show pBase L 48 + ((s.val + 1) * 2) * 4 < 2 ^ 64 by have := hsc10.2.1; simp at this; omega))
  have ht3 : evalIntRV rv env M₀ t3 = some (i.schedule_meta s.succ 0 : ℤ) :=
    evalIntRV_initCell_w32 ht2 (by simpa using hsc10.1)
  have ht4 : evalIntRV rv env M₀ t4 = some ((pBase L 48 + (s.val * 2 + 1) * 4 : ℕ) : ℤ) := by
    dsimp only [t4]
    rw [evalIntRV_add64 (bas := .b) ht0 (evalIntRV_const_local 4), Option.some.injEq]
    have h1 : ((pBase L 48 + (s.val * 2) * 4 : ℕ) : ℤ) + 4 = ((pBase L 48 + (s.val * 2 + 1) * 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show pBase L 48 + (s.val * 2 + 1) * 4 < 2 ^ 64 by have := hsc01.2.1; simp at this; omega))
  have ht5 : evalIntRV rv env M₀ t5 = some ((i.schedule_meta s.castSucc 1 * 4 : ℕ) : ℤ) := by
    dsimp only [t5]
    have hi := evalIntRV_initCell_w32 ht4 (by simpa using hsc01.1)
    rw [evalIntRV_shl32 (bas := .b) (k := 2) hi (by decide), Option.some.injEq]
    have hlt : toNat0 (i.schedule_meta s.castSucc 1) * 4 < 2 ^ 32 := by have := hb.1.2.2; omega
    exact_mod_cast Nat.mod_eq_of_lt hlt
  have ht6 : evalIntRV rv env M₀ t6 = some ((pBase L 48 + ((s.val + 1) * 2 + 1) * 4 : ℕ) : ℤ) := by
    dsimp only [t6]
    rw [evalIntRV_add64 (bas := .b) ht2 (evalIntRV_const_local 4), Option.some.injEq]
    have h1 : ((pBase L 48 + ((s.val + 1) * 2) * 4 : ℕ) : ℤ) + 4 = ((pBase L 48 + ((s.val + 1) * 2 + 1) * 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show pBase L 48 + ((s.val + 1) * 2 + 1) * 4 < 2 ^ 64 by have := hsc11.2.1; simp at this; omega))
  have ht7 : evalIntRV rv env M₀ t7 = some ((i.schedule_meta s.succ 1 * 4 : ℕ) : ℤ) := by
    dsimp only [t7]
    have hi := evalIntRV_initCell_w32 ht6 (by simpa using hsc11.1)
    rw [evalIntRV_shl32 (bas := .b) (k := 2) hi (by decide), Option.some.injEq]
    have hlt : toNat0 (i.schedule_meta s.succ 1) * 4 < 2 ^ 32 := by have := hb.2.2.1; omega
    exact_mod_cast Nat.mod_eq_of_lt hlt
  have hsq_lt : toNat0 (i.schedule_meta s.castSucc 0) < 2 ^ 31 := by obtain ⟨hsq, _, _⟩ := hb.1; omega
  have heq_lt : toNat0 (i.schedule_meta s.succ 0) < 2 ^ 31 := by rcases hb.2.1 with h | ⟨h, _⟩ <;> omega
  have hsp_lt : toNat0 (i.schedule_meta s.castSucc 1) * 4 < 2 ^ 31 := by have := hb.1.2.2; omega
  have hesp_lt : toNat0 (i.schedule_meta s.succ 1) * 4 < 2 ^ 31 := by have := hb.2.2.1; omega
  have ht8 : evalIntRV rv env M₀ t8 = some (if i.schedule_meta s.castSucc 0 = i.schedule_meta s.succ 0 ∧
      i.schedule_meta s.castSucc 1 = i.schedule_meta s.succ 1 then 1 else 0) := by
    dsimp only [t8]
    have he1 := evalIntRV_setp_s32 (c := .eq) ht1 ht3 hsq_lt heq_lt
    have he2 := evalIntRV_setp_s32 (c := .eq) ht5 ht7 hsp_lt hesp_lt
    rw [evalIntRV_pbin_and he1 he2, Option.some.injEq]
    simp only [Cmp.eval, decide_eq_true_eq]
    by_cases h1 : i.schedule_meta s.castSucc 0 = i.schedule_meta s.succ 0 <;>
    by_cases h2 : i.schedule_meta s.castSucc 1 = i.schedule_meta s.succ 1 <;>
      simp [h1, h2]
  have ht9 : evalIntRV rv env M₀ t9 = some (if i.schedule_meta s.castSucc 0 = i.schedule_meta s.succ 0 ∧
      i.schedule_meta s.castSucc 1 = i.schedule_meta s.succ 1 then 0 else 1) := by
    dsimp only [t9]; rw [evalIntRV_pnot ht8, Option.some.injEq]; split_ifs <;> rfl
  have ht69 : evalIntRV rv env M₀ t69 = some (if i.schedule_meta s.castSucc 0 = i.schedule_meta s.succ 0 ∧
      i.schedule_meta s.castSucc 1 = i.schedule_meta s.succ 1 then 0 else 1) := by
    dsimp only [t69]
    have hsel : evalIntRV rv env M₀ (.app3 .selp t8 (.const 1) (.const 0)) =
        some (if i.schedule_meta s.castSucc 0 = i.schedule_meta s.succ 0 ∧
          i.schedule_meta s.castSucc 1 = i.schedule_meta s.succ 1 then 1 else 0) := by
      split_ifs with h
      · rw [if_pos h] at ht8
        exact evalIntRV_selp (vb := 0) ht8 (fun _ => rfl) (fun hc => absurd rfl hc)
      · rw [if_neg h] at ht8
        exact evalIntRV_selp (va := 1) ht8 (fun hc => by omega) (fun _ => rfl)
    rw [evalIntRV_pnot hsel, Option.some.injEq]; split_ifs <;> rfl
  exact ⟨ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht69⟩

/-! ## 5. Writes Land, Output Places, One Writer, Active Coverage, and Inactive Unwritten -/

private def loop343 : LoopSummary :=
  { depth := 0, trips := SymTerm.var (Var.ctaTrips 343), tripsHold := SymTerm.const 1, site := 343, entry := t9 }

private theorem eval_math_write_common {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : Sm90PagedMqaLogitsIn 𝕜 sz.B sz.Nn sz.H sz.D sz.NP sz.BS sz.MB sz.S} {rv : RunVal 𝕜}
    (F : PreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i) (hRun : SafePagedMqaRun L sz i rv)
    {cid : Dim3} {t iter : ℕ}
    (hcx_lt : cid.x < sz.S) (ht_lt : t < 640)
    (hit : LoopSummary.InIterationRV rv (some loop343) (LoopSummary.bindOuters (threadEnv L cid t) [] 0) M₀ iter)
    (hgd : HoldsInRV rv (nestedIterBoxEnvRV L cid t (some loop343) [] iter none 0) M₀ t14) :
    let env := nestedIterBoxEnvRV L cid t (some loop343) [] iter none 0
    ∃ (q : Fin sz.B) (sp : ℕ), sp < i.toPagedMqaLogitsIn.splits 256 q ∧
      t < 512 ∧
      let col0 := sp * 256 + (t / 128) * 64 + ((t / 32) % 4) * 16 + (t % 32) / 4
      col0 + 8 < i.toPagedMqaLogitsIn.splits 256 q * 256 ∧
      col0 + 8 < sz.L ∧
      evalIntRV rv env M₀ t26 = some (q.val : ℤ) ∧
      evalIntRV rv env M₀ t16 = some ((sp * 4 : ℕ) : ℤ) ∧
      evalIntRV rv env M₀ t31 = some (col0 : ℤ) ∧
      evalIntRV rv env M₀ t34 = some ((col0 + 8 : ℕ) : ℤ) ∧
      evalIntRV rv env M₀ t25 = some (((pBase L 24 : ℤ) + ((q.val : ℤ) * (sz.L : ℤ) + (col0 : ℤ)) * 4) % 2 ^ 64) ∧
      evalIntRV rv env M₀ t32 = some (((pBase L 24 : ℤ) + ((q.val : ℤ) * (sz.L : ℤ) + ((col0 + 8 : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
  set env := nestedIterBoxEnvRV L cid t (some loop343) [] iter none 0
  let s : Fin sz.S := ⟨cid.x, hcx_lt⟩
  obtain ⟨hnone, h343, _, _⟩ := hRun
  obtain ⟨n343, hn343, _, hiter343⟩ := h343 s
  -- From `hit`, `iter < n343`
  dsimp only [LoopSummary.InIterationRV, loop343] at hit
  obtain ⟨n, hn, hlt_n⟩ := hit
  have hn_eq : evalIntRV rv (LoopSummary.bindOuters (threadEnv L cid t) [] 0) M₀ (.var (.ctaTrips 343)) = some (n343 : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, LoopSummary.bindOuters, threadEnv, s, hn343]
  rw [hn_eq, Option.some.injEq] at hn; subst hn
  have hit_lt : iter < n343 := by exact_mod_cast hlt_n
  obtain ⟨q, sp, hsp_lt, hq_c, hkv_c, _⟩ := hiter343 iter hit_lt
  -- From `hgd : HoldsInRV rv env M₀ t14`, deduce `t < 512`
  have htid_e : evalIntRV rv env M₀ (.var .tid) = some (t : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
      LoopSummary.bindOuters, threadEnv, loop343]
  have ht10 : evalIntRV rv env M₀ t10 = some ((t / 32 : ℕ) : ℤ) := by
    dsimp only [t10]; exact evalIntRV_shr32 (k := 5) htid_e (by omega) (by decide)
  have ht_lt512 : t < 512 := by
    have h13 := (holdsInRV_pbin_and_elim hgd).2
    have h12 := (holdsInRV_pbin_and_elim h13).2
    have h1 := evalIntRV_eq_one_of_holds h12
    dsimp only [t12] at h1
    rw [evalIntRV_setp_u32 (c := .lt) ht10 (evalIntRV_const_local 16), Option.some.injEq] at h1
    simp only [Cmp.eval, decide_eq_true_eq] at h1
    split_ifs at h1 <;> omega
  -- Splits bound: `splits(256, q) * 256 ≤ sz.L`
  have hNn := F.hNn
  have hL_pos := F.hL_pos
  have hL_div := F.hL_div
  have hsplits_le : i.toPagedMqaLogitsIn.splits 256 q * 256 ≤ sz.L := by
    dsimp only [PagedMqaLogitsIn.splits, GetElem.getElem]
    set c : ℕ := i.context_lens q ⟨0, by omega⟩
    have hcl : c ≤ sz.L := (F.hValid.2 q ⟨0, by omega⟩).1
    have hget : Tensor.getOr (i.toPagedMqaLogitsIn.context_lens q) (sz.Nn - 1) 0 = c := by
      have hsub : sz.Nn - 1 = 0 := by omega
      rw [hsub]; simp only [Tensor.getOr, show (0 : ℕ) < sz.Nn by omega, ↓reduceDIte]; rfl
    change max 1 ((Tensor.getOr (i.toPagedMqaLogitsIn.context_lens q) (sz.Nn - 1) 0 + 256 - 1) / 256) * 256 ≤ sz.L
    rw [hget]
    have hL256 : 256 ≤ sz.L := by omega
    have hdiv : (c + 256 - 1) / 256 * 256 ≤ sz.L := by
      have h1 : sz.L = (sz.L / 256) * 256 := by omega
      have h2 : (c + 256 - 1) / 256 ≤ sz.L / 256 := by omega
      nlinarith
    rcases le_total 1 ((c + 256 - 1) / 256) with hm | hm
    · rw [max_eq_right hm]; exact hdiv
    · rw [max_eq_left hm]; omega
  have hL_lt : sz.L < 2 ^ 31 := hSafe.2.2.1
  have hB_lt : sz.B < 2 ^ 31 := by have := hSafe.2.1; omega
  have hsp256_lt : (sp + 1) * 256 ≤ sz.L := by
    have : (sp + 1) * 256 ≤ i.toPagedMqaLogitsIn.splits 256 q * 256 := Nat.mul_le_mul_right 256 (by omega)
    omega
  set wg := t / 128
  set warpInWg := (t / 32) % 4
  set laneDiv4 := (t % 32) / 4
  set col0 := sp * 256 + wg * 64 + warpInWg * 16 + laneDiv4
  have hcol8_sp : col0 + 8 < i.toPagedMqaLogitsIn.splits 256 q * 256 := by
    have hle : (sp + 1) * 256 ≤ i.toPagedMqaLogitsIn.splits 256 q * 256 := Nat.mul_le_mul_right 256 (by omega)
    dsimp [col0, wg, warpInWg, laneDiv4]; omega
  have hcol8_L : col0 + 8 < sz.L := lt_of_lt_of_le hcol8_sp hsplits_le
  -- Evaluate `t15`, `t16`, `t17`, `t19`, `t20`, `t21`, `t22`, `t23`, `t24`, `t25`, `t26`, `t31`, `t32`, `t34`
  have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, loop343]
  have hit_e : evalIntRV rv env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
      LoopSummary.bindOuters, loop343]
  have hp4_e : evalIntRV rv env M₀ (.var (.param 4 .w32)) = some (sz.L : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
      LoopSummary.bindOuters, threadEnv, loop343, F.hload_4]
  have hp24_e : evalIntRV rv env M₀ (.var (.param 24 .w64)) = some (pBase L 24 : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
      LoopSummary.bindOuters, threadEnv, loop343, F.hload_24]
  have ht15 : evalIntRV rv env M₀ t15 = some (q.val : ℤ) :=
    evalIntRV_carriedCta (hnone _ _ _ _ _) hcx_e (evalIntRV_const_local 0) hit_e hq_c
  have ht16 : evalIntRV rv env M₀ t16 = some ((sp * 4 : ℕ) : ℤ) :=
    evalIntRV_carriedCta (hnone _ _ _ _ _) hcx_e (evalIntRV_const_local 0) hit_e hkv_c
  have ht17 : evalIntRV rv env M₀ t17 = some ((t / 32 * 32 : ℕ) : ℤ) := by
    dsimp only [t17]
    rw [evalIntRV_shl32 (bas := .u) (k := 5) ht10 (by decide), Option.some.injEq]
    exact_mod_cast Nat.mod_eq_of_lt (by omega : t / 32 * 32 < 2 ^ 32)
  have ht19 : evalIntRV rv env M₀ t19 = some (wg : ℤ) := by
    dsimp only [t19]
    have hgt : evalIntRV rv env M₀ (.app2 (.setp .gt ⟨.u, .w32⟩) t17 (.const 511)) = some 0 := by
      rw [evalIntRV_setp_u32 (c := .gt) ht17 (evalIntRV_const_local 511), Option.some.injEq]
      simp only [Cmp.eval, decide_eq_true_eq]
      split_ifs <;> omega
    have hsh := evalIntRV_shr32 (k := 2) ht10 (by omega) (by decide)
    rw [show t / 32 / 2 ^ 2 = wg by dsimp [wg]; omega] at hsh
    exact evalIntRV_selp (va := 0) hgt (fun hc => by omega) (fun _ => hsh)
  have ht20 : evalIntRV rv env M₀ t20 = some ((warpInWg * 16 : ℕ) : ℤ) := by
    dsimp only [t20]
    have hsh := evalIntRV_shl32 (bas := .b) (k := 4) (ck := 4) ht10 (by decide)
    rw [Nat.mod_eq_of_lt (by omega : t / 32 * 2 ^ 4 < 2 ^ 32)] at hsh
    rw [evalIntRV_and32 hsh (evalIntRV_const_local 48) (by omega) (by decide), Option.some.injEq]
    exact_mod_cast nat_shl4_and_48 (t / 32) (by omega)
  have ht21 : evalIntRV rv env M₀ t21 = some (((sp * 4 + wg) * 64 + warpInWg * 16 : ℕ) : ℤ) := by
    dsimp only [t21]
    have ha := evalIntRV_add32 (bas := .s) ht16 ht19
    rw [show ((sp * 4 : ℕ) : ℤ) + (wg : ℤ) = ((sp * 4 + wg : ℕ) : ℤ) by push_cast; rfl,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show sp * 4 + wg < 2 ^ 32 by dsimp [wg]; omega))] at ha
    have hsh := evalIntRV_shl32 (bas := .b) (k := 6) (ck := 6) ha (by decide)
    rw [Nat.mod_eq_of_lt (by dsimp [wg]; omega : (sp * 4 + wg) * 2 ^ 6 < 2 ^ 32)] at hsh
    rw [evalIntRV_or32 hsh ht20 (by dsimp [wg]; omega) (by dsimp [warpInWg]; omega), Option.some.injEq]
    exact_mod_cast nat_or_mul64_add (sp * 4 + wg) (warpInWg * 16) (by dsimp [warpInWg]; omega)
  have ht22 : evalIntRV rv env M₀ t22 = some ((q.val * sz.L + ((sp * 4 + wg) * 64 + warpInWg * 16) : ℕ) : ℤ) := by
    dsimp only [t22]
    have hm := evalIntRV_mulWide_u32 ht15 hp4_e (by have := q.isLt; omega) (by omega)
    have hcv := evalIntRV_cvtData_u32_u64 ht21 (by dsimp [wg, warpInWg]; omega)
    rw [evalIntRV_add64 (bas := .s) hm hcv, Option.some.injEq]
    have hsum : ((q.val * sz.L : ℕ) : ℤ) + (((sp * 4 + wg) * 64 + warpInWg * 16 : ℕ) : ℤ) =
        ((q.val * sz.L + ((sp * 4 + wg) * 64 + warpInWg * 16) : ℕ) : ℤ) := by push_cast; rfl
    rw [hsum]
    have hlt64 : q.val * sz.L + ((sp * 4 + wg) * 64 + warpInWg * 16) < 2 ^ 64 := by
      have hcell := F.hLogitsCell q ⟨col0, by omega⟩
      dsimp [col0] at hcell; omega
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt64)
  have ht23 : evalIntRV rv env M₀ t23 = some ((t % 32 : ℕ) : ℤ) := by
    dsimp only [t23]; exact evalIntRV_rem_u32 htid_e (evalIntRV_const_local 32) (by omega) (by decide) (by decide)
  have ht24 : evalIntRV rv env M₀ t24 = some (laneDiv4 : ℤ) := by
    dsimp only [t24]
    have hsh := evalIntRV_shr32 (k := 2) ht23 (by omega) (by decide)
    exact evalIntRV_cvt_u32_u64 hsh (by omega)
  have ht25 : evalIntRV rv env M₀ t25 =
      some (((pBase L 24 : ℤ) + ((q.val : ℤ) * (sz.L : ℤ) + (col0 : ℤ)) * 4) % 2 ^ 64) := by
    dsimp only [t25]
    have ha := evalIntRV_add64 (bas := .s) ht22 ht24
    have hsh := evalIntRV_shl64 (bas := .b) (k := 2) (ck := 2) ha (by decide)
    rw [evalIntRV_add64 (bas := .s) hp24_e hsh, Option.some.injEq]
    simp only [int_add_mod_left, int_add_mod_right, int_mul_mod_left, int_mul_mod_right]
    congr 1; dsimp [col0]; push_cast; ring
  have ht32 : evalIntRV rv env M₀ t32 =
      some (((pBase L 24 : ℤ) + ((q.val : ℤ) * (sz.L : ℤ) + ((col0 + 8 : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    dsimp only [t32]
    rw [evalIntRV_add64 (bas := .b) ht25 (evalIntRV_const_local 32), Option.some.injEq, int_add_mod_left]
    congr 1; push_cast; ring
  have ht26 : evalIntRV rv env M₀ t26 = some (q.val : ℤ) :=
    evalIntRV_cvt_u32_u64 ht15 (by have := q.isLt; omega)
  have ht27 : evalIntRV rv env M₀ t27 = some ((warpInWg * 16 : ℕ) : ℤ) :=
    evalIntRV_cvt_u32_u64 ht20 (by dsimp [warpInWg]; omega)
  have ht28 : evalIntRV rv env M₀ t28 = some ((sp * 256 : ℕ) : ℤ) := by
    dsimp only [t28]
    have hcv := evalIntRV_cvt_u32_u64 ht16 (by omega)
    rw [evalIntRV_mulLo64 (bas := .s) hcv (evalIntRV_const_local 64), Option.some.injEq]
    have h1 : ((sp * 4 : ℕ) : ℤ) * 64 = ((sp * 256 : ℕ) : ℤ) := by push_cast; ring
    rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show sp * 256 < 2 ^ 64 by omega))
  have ht29 : evalIntRV rv env M₀ t29 = some (wg : ℤ) :=
    evalIntRV_cvt_u32_u64 ht19 (by dsimp [wg]; omega)
  have ht30 : evalIntRV rv env M₀ t30 = some ((wg * 64 : ℕ) : ℤ) := by
    dsimp only [t30]
    rw [evalIntRV_mulLo64 (bas := .s) ht29 (evalIntRV_const_local 64), Option.some.injEq]
    have h1 : (wg : ℤ) * 64 = ((wg * 64 : ℕ) : ℤ) := by push_cast; rfl
    rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show wg * 64 < 2 ^ 64 by dsimp [wg]; omega))
  have ht31 : evalIntRV rv env M₀ t31 = some (col0 : ℤ) := by
    dsimp only [t31]
    have h1 := evalIntRV_add64 (bas := .s) ht27 ht24
    have h2 := evalIntRV_add64 (bas := .s) h1 ht28
    rw [evalIntRV_add64 (bas := .s) h2 ht30, Option.some.injEq]
    simp only [int_add_mod_left, int_add_mod_right]
    have heq : ((warpInWg * 16 : ℕ) : ℤ) + (laneDiv4 : ℤ) + ((sp * 256 : ℕ) : ℤ) + ((wg * 64 : ℕ) : ℤ) = (col0 : ℤ) := by
      dsimp [col0]; push_cast; ring
    rw [heq]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show col0 < 2 ^ 64 by omega))
  have ht34 : evalIntRV rv env M₀ t34 = some ((col0 + 8 : ℕ) : ℤ) := by
    dsimp only [t34, t33]
    have h0 := evalIntRV_add64 (bas := .s) (evalIntRV_const_local 8) ht27
    have h1 := evalIntRV_add64 (bas := .s) h0 ht24
    have h2 := evalIntRV_add64 (bas := .s) h1 ht28
    rw [evalIntRV_add64 (bas := .s) h2 ht30, Option.some.injEq]
    simp only [int_add_mod_left, int_add_mod_right]
    have heq : (8 : ℤ) + ((warpInWg * 16 : ℕ) : ℤ) + (laneDiv4 : ℤ) + ((sp * 256 : ℕ) : ℤ) + ((wg * 64 : ℕ) : ℤ) = ((col0 + 8 : ℕ) : ℤ) := by
      dsimp [col0]; push_cast; ring
    rw [heq]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show col0 + 8 < 2 ^ 64 by omega))
  exact ⟨q, sp, hsp_lt, ht_lt512, hcol8_sp, hcol8_L, ht26, ht16, ht31, ht34, ht25, ht32⟩

private theorem write_event_lands_gen {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : (memSpec (𝕜 := 𝕜)).Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜}
    (F : PreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i) (hRun : SafePagedMqaRun L sz i rv)
    (isHi : Bool) :
    summary.NestedBoxWriteEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv
      (if isHi then
        { site := 626, guard := t14, addr := t32, bytes := 4, span := 1,
          elem := { view := 0, indices := [t26, SymTerm.const 0, t34] },
          loop := some loop343, atomic := false,
          writerCta := [], writerThread := SymTerm.unknown, writerInst := [], writerDomain := [] }
      else
        { site := 625, guard := t14, addr := t25, bytes := 4, span := 1,
          elem := { view := 0, indices := [t26, SymTerm.const 0, t31] },
          loop := some loop343, atomic := false,
          writerCta := [], writerThread := SymTerm.unknown, writerInst := [], writerDomain := [] }) := by
  unfold StructuralSummary.NestedBoxWriteEventLandsRV
  cases isHi <;> (
    dsimp only
    intro cid t hg
    have hcx_lt : cid.x < sz.S := F.hgx ▸ hg.1
    have ht_lt : t < 640 := hg.2.2.2
    refine ⟨⟨trivial, fun outers hout _ => by
      rcases outers with _ | _
      · rfl
      · cases hout⟩, ?_⟩
    intro outers hout iter hit box hbox hgd layout hlay
    rcases outers with _ | _
    swap; · cases hout
    have hbox0 : box = 0 := by dsimp only [InBox] at hbox; exact hbox
    subst hbox0
    obtain ⟨q, sp, _, _, _, hcol8_L, ht26, _, ht31, ht34, ht25, ht32⟩ :=
      eval_math_write_common F hSafe hRun hcx_lt ht_lt hit hgd
    set col0 := sp * 256 + (t / 128) * 64 + ((t / 32) % 4) * 16 + (t % 32) / 4
    have hNn := F.hNn
    have hint4 := F.hint_4
    have hint24 := F.hint_24
    have hq_lt : q.val < sz.B := q.isLt
    dsimp only [memSpec, MemSpec.of, sm90_fp8_paged_mqa_logits_spec] at hlay
    dsimp only [memSpec, MemSpec.of] at sz s i
    rcases sz with ⟨B, Nn, H, D, NP, BS, MB, L_s, S_s, SPLIT⟩
    dsimp only [Sizes.B, Sizes.Nn, Sizes.L] at hNn hq_lt hcol8_L hint4 hint24 hlay
    subst hNn
    cases hlay)
  · -- `site 625` (`col0`)
    refine ⟨_, rfl, _, rfl, [(q.val : ℤ), 0, (col0 : ℤ)],
      by simp [ViewElem.indicesAtRV, ht26, ht31, evalIntRV_const_local], _, ht25, by decide, by decide,
      Or.inl fun j hj => ?_⟩
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of, Spec.Shape.InShape]
    refine ⟨⟨⟨by omega, show (q.val : ℤ) < B by omega⟩, ⟨by decide, show (0 : ℤ) < 1 by decide⟩, ⟨by omega, show (col0 : ℤ) < L_s by omega⟩, trivial⟩, ?_⟩
    intro e he; rcases e with ⟨eb, et, ep, ⟨⟩⟩
    change [((eb : ℕ) : ℤ), ((et : ℕ) : ℤ), ((ep : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
    obtain ⟨heb, het, hep⟩ := he
    refine ⟨(pBase L 24 : ℤ) + ((q.val : ℤ) * (L_s : ℤ) + (col0 : ℤ)) * 4, .float .fp32, .w32, ?_, rfl, rfl, rfl, Or.inl rfl⟩
    dsimp only [memSpec, MemSpec.of]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, FloatFormat.regWidth?, FloatFormat.fp32,
      Width.bytes, Option.bind_some, hint4, hint24, heb, het, hep]
  · -- `site 626` (`col0 + 8`)
    refine ⟨_, rfl, _, rfl, [(q.val : ℤ), 0, ((col0 + 8 : ℕ) : ℤ)],
      by simp [ViewElem.indicesAtRV, ht26, ht34, evalIntRV_const_local], _, ht32, by decide, by decide,
      Or.inl fun j hj => ?_⟩
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of, Spec.Shape.InShape]
    refine ⟨⟨⟨by omega, show (q.val : ℤ) < B by omega⟩, ⟨by decide, show (0 : ℤ) < 1 by decide⟩, ⟨by omega, show ((col0 + 8 : ℕ) : ℤ) < L_s by omega⟩, trivial⟩, ?_⟩
    intro e he; rcases e with ⟨eb, et, ep, ⟨⟩⟩
    change [((eb : ℕ) : ℤ), ((et : ℕ) : ℤ), ((ep : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he
    obtain ⟨heb, het, hep⟩ := he
    refine ⟨(pBase L 24 : ℤ) + ((q.val : ℤ) * (L_s : ℤ) + ((col0 + 8 : ℕ) : ℤ)) * 4, .float .fp32, .w32, ?_, rfl, rfl, rfl, Or.inl rfl⟩
    dsimp only [memSpec, MemSpec.of]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, FloatFormat.regWidth?, FloatFormat.fp32,
      Width.bytes, Option.bind_some, hint4, hint24, heb, het, hep]

theorem writes_land_under :
    ∀ L M₀ sz s i rv, SafePagedMqaLaunch L sz i → SafePagedMqaRun L sz i rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfiesRV L M₀ rv → ∀ w ∈ summary.writes, summary.NestedBoxWriteEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv w := by
  intro L M₀ sz s i rv hSafe hRun hL hT hM hSp hpre _ w hw
  have F := extract_pre_facts hL hT hM hSp hpre
  dsimp only [summary] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact write_event_lands_gen F hSafe hRun false
  · exact write_event_lands_gen F hSafe hRun true
  · exact write_event_lands_gen F hSafe hRun false
  · exact write_event_lands_gen F hSafe hRun true
  · exact write_event_lands_gen F hSafe hRun false
  · exact write_event_lands_gen F hSafe hRun true
  · exact write_event_lands_gen F hSafe hRun false
  · exact write_event_lands_gen F hSafe hRun true

private theorem writes_in_shape_under :
    ∀ w ∈ summary.writes, ∀ L M₀ sz s i rv,
      SafePagedMqaLaunch L sz i → SafePagedMqaRun L sz i rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfiesRV L M₀ rv →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ o, layout.outputs[w.elem.view]? = some o →
      ∀ cid t outers iter box, InGrid L summary.ntid cid t →
      LoopSummary.InOuterLoopsRV rv w.loop (threadEnv L cid t) M₀ outers →
      LoopSummary.InIterationRV rv w.loop (LoopSummary.bindOuters (threadEnv L cid t) outers 0) M₀ iter →
      InBox w.boxElems box →
      HoldsInRV rv (nestedIterBoxEnvRV L cid t w.loop outers iter w.boxElems box) M₀ w.guard →
      ∀ idx, w.elem.indicesAtRV rv (nestedIterBoxEnvRV L cid t w.loop outers iter w.boxElems box) M₀ = some idx →
      o.shape.InShape idx := by
  intro w hw L M₀ sz s i rv hSafe hRun hL hT hM hSp hpre _ layout hlay o ho cid t outers iter box hg hout hit hbox hgd idx hidx
  have F := extract_pre_facts hL hT hM hSp hpre
  have hcx_lt : cid.x < sz.S := F.hgx ▸ hg.1
  have ht_lt : t < 640 := hg.2.2.2
  have hNn := F.hNn
  dsimp only [summary] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
    rcases outers with _ | _; swap; · cases hout
    have hbox0 : box = 0 := hbox; subst hbox0
    obtain ⟨q, sp, _, _, _, hcol8_L, ht26, _, ht31, ht34, _, _⟩ :=
      eval_math_write_common F hSafe hRun hcx_lt ht_lt hit hgd
    dsimp only [loop343] at ht26 ht31 ht34
    have hq_lt := q.isLt
    dsimp only [memSpec, MemSpec.of, sm90_fp8_paged_mqa_logits_spec] at hlay
    dsimp only [memSpec, MemSpec.of] at sz s i
    rcases sz with ⟨B, Nn, H, D, NP, BS, MB, L_s, S_s, SPLIT⟩
    dsimp only [Sizes.B, Sizes.Nn, Sizes.L] at hNn hq_lt hcol8_L hlay
    subst hNn; cases hlay
    change some _ = some o at ho; injection ho with ho; subst ho
    simp only [ViewElem.indicesAtRV, ht26, ht31, ht34, evalIntRV_const_local, List.mapM, List.mapM.loop,
      Bind.bind, Option.bind_some, Pure.pure, Option.pure_def, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, Option.some.injEq] at hidx
    subst hidx
    simp only [Spec.TensorLayout.of, Spec.Shape.InShape]
    exact ⟨⟨by omega, show (q.val : ℤ) < B by omega⟩, ⟨by decide, show (0 : ℤ) < 1 by decide⟩,
      ⟨by omega, show _ < (L_s : ℤ) by omega⟩, trivial⟩)

theorem output_places_under :
    ∀ L M₀ M₁ sz s i rv, SafePagedMqaLaunch L sz i → SafePagedMqaRun L sz i rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfiesRV L M₀ rv → summary.NestedBoxWritesPlacedRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv →
      CellsReadInMemory ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L M₀ →
      summary.NestedBoxPreservesUnwrittenRV L M₀ M₁ rv →
      ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
        ∀ idx : view.shape.Index,
          eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₁ (view.var[idx] + f_layout[idx]) =
            eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.var[idx] + f_layout[idx]) := by
  intro L M₀ M₁ sz s i rv hSafe hRun hL hT hM hSp hpre hcuts hplaced hcells hpres
  exact summary.outputPlacesNestedBoxRV_of_noPadding (S := memSpec (𝕜 := 𝕜))
    (Safe := fun L' M₀' sz' rv' => ∀ s' i',
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz') (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L').pre s' i' M₀' →
      SafePagedMqaLaunch L' sz' i' ∧ SafePagedMqaRun L' sz' i' rv')
    (by
      intro w hw L' M₀' sz' s' i' rv' hS' hL' hT' hM' hSp' hpre' hcuts' layout hlay o ho cid t outers iter box hg hout hit hbox hgd idx hidx
      obtain ⟨hSafe', hRun'⟩ := hS' s' i' hpre'
      refine ⟨0, ?_, ?_⟩
      · dsimp only [summary] at hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · rw [bumpLast_zero_local]
        exact writes_in_shape_under w hw L' M₀' sz' s' i' rv' hSafe' hRun' hL' hT' hM' hSp' hpre' hcuts'
          layout hlay o ho cid t outers iter box hg hout hit hbox hgd idx hidx)
    L M₀ M₁ sz s i rv
    (fun s' i' hpre' => by
      -- Note: `i'` equals `i` on `context_lens` & `schedule_meta` in `M₀`, which is all `SafePagedMqaLaunch`/`SafePagedMqaRun` use!
      have F0 := extract_pre_facts hL hT hM hSp hpre
      have F1 := extract_pre_facts hL hT hM hSp hpre'
      have hNn := F0.hNn
      have hctx_eq : ∀ b t, i'.context_lens b t = i.context_lens b t := by
        intro b t
        have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by have := t.isLt; omega)
        subst ht0
        have h0 := (F0.hCtxCell b (by omega)).1
        have h1 := (F1.hCtxCell b (by omega)).1
        rw [h0, Option.some.injEq, Val.int.injEq, Nat.cast_inj] at h1; exact h1.symm
      have hsch_eq : ∀ s0 c0, i'.schedule_meta s0 c0 = i.schedule_meta s0 c0 := by
        intro s0 c0
        have h0 := (F0.hSchedCell s0 c0).1
        have h1 := (F1.hSchedCell s0 c0).1
        rw [h0, Option.some.injEq, Val.int.injEq, Nat.cast_inj] at h1; exact h1.symm
      have hsp_eq : ∀ q, i'.toPagedMqaLogitsIn.splits 256 q = i.toPagedMqaLogitsIn.splits 256 q := by
        intro q
        dsimp only [memSpec, MemSpec.of] at i'
        dsimp only [PagedMqaLogitsIn.splits, GetElem.getElem]
        have hsub : sz.Nn - 1 = 0 := by omega
        rw [hsub]; simp only [Tensor.getOr, show (0 : ℕ) < sz.Nn by omega, ↓reduceDIte]
        have heq := hctx_eq q ⟨0, by omega⟩
        change max 1 ((i'.context_lens q ⟨0, by omega⟩ + 256 - 1) / 256) = max 1 ((i.context_lens q ⟨0, by omega⟩ + 256 - 1) / 256)
        rw [heq]
      refine ⟨⟨?_, hSafe.2⟩, hRun.1, ?_, ?_, hRun.2.2.2⟩
      · obtain ⟨b, t, hpos⟩ := hSafe.1; exact ⟨b, t, by rw [hctx_eq]; exact hpos⟩
      · intro s0; obtain ⟨n, hn, h0, hit⟩ := hRun.2.1 s0
        refine ⟨n, hn, fun h => h0 (by simpa [hsch_eq] using h), fun it hlt => ?_⟩
        obtain ⟨q, sp, hsp, h1, h2, h3⟩ := hit it hlt
        exact ⟨q, sp, by rw [hsp_eq]; exact hsp, h1, h2, h3⟩
      · intro q sp hsp
        obtain ⟨s0, it, n, hne, hn, hlt, h1, h2⟩ := hRun.2.2.1 q sp (by rw [← hsp_eq]; exact hsp)
        exact ⟨s0, it, n, fun h => hne (by simpa [hsch_eq] using h), hn, hlt, h1, h2⟩)
    hL hT hM hSp hpre hcuts hplaced hcells hpres

theorem one_writer_under :
    ∀ L M₀ sz s i rv, SafePagedMqaLaunch L sz i → SafePagedMqaRun L sz i rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfiesRV L M₀ rv → summary.NestedBoxWritesPlacedRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv →
      ∀ w₁ ∈ summary.writes, summary.NestedBoxOneWriterWithRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv w₁ := by
  intro L M₀ sz s i rv hSafe hRun hL hT hM hSp hpre hcuts hplaced
  exact summary.oneWriterNestedBoxRV_of_span1_noPadding (S := memSpec (𝕜 := 𝕜))
    (Safe := fun L' M₀' sz' rv' => ∀ s' i',
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz') (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L').pre s' i' M₀' →
      SafePagedMqaLaunch L' sz' i' ∧ SafePagedMqaRun L' sz' i' rv')
    (by
      intro w hw; dsimp only [summary] at hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (by
      intro w₁ hw₁ w₂ hw₂ _; dsimp only [summary] at hw₁ hw₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
      rcases hw₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hw₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (fun _ _ sz' _ _ _ => ⟨_, rfl⟩)
    (by
      intro w hw L' M₀' sz' s' i' rv' hS' hL' hT' hM' hSp' hpre' hcuts' layout hlay o ho cid t outers iter box hg hout hit hbox hgd idx hidx
      obtain ⟨hSafe', hRun'⟩ := hS' s' i' hpre'
      exact writes_in_shape_under w hw L' M₀' sz' s' i' rv' hSafe' hRun' hL' hT' hM' hSp' hpre' hcuts'
        layout hlay o ho cid t outers iter box hg hout hit hbox hgd idx hidx)
    L M₀ sz s i rv
    (fun s' i' hpre' => by
      have F0 := extract_pre_facts hL hT hM hSp hpre
      have F1 := extract_pre_facts hL hT hM hSp hpre'
      have hNn := F0.hNn
      have hctx_eq : ∀ b t, i'.context_lens b t = i.context_lens b t := by
        intro b t
        have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by have := t.isLt; omega)
        subst ht0
        have h0 := (F0.hCtxCell b (by omega)).1; have h1 := (F1.hCtxCell b (by omega)).1
        rw [h0, Option.some.injEq, Val.int.injEq, Nat.cast_inj] at h1; exact h1.symm
      have hsch_eq : ∀ s0 c0, i'.schedule_meta s0 c0 = i.schedule_meta s0 c0 := by
        intro s0 c0
        have h0 := (F0.hSchedCell s0 c0).1; have h1 := (F1.hSchedCell s0 c0).1
        rw [h0, Option.some.injEq, Val.int.injEq, Nat.cast_inj] at h1; exact h1.symm
      have hsp_eq : ∀ q, i'.toPagedMqaLogitsIn.splits 256 q = i.toPagedMqaLogitsIn.splits 256 q := by
        intro q
        dsimp only [memSpec, MemSpec.of] at i'
        dsimp only [PagedMqaLogitsIn.splits, GetElem.getElem]
        have hsub : sz.Nn - 1 = 0 := by omega
        rw [hsub]; simp only [Tensor.getOr, show (0 : ℕ) < sz.Nn by omega, ↓reduceDIte]
        have heq := hctx_eq q ⟨0, by omega⟩
        change max 1 ((i'.context_lens q ⟨0, by omega⟩ + 256 - 1) / 256) = max 1 ((i.context_lens q ⟨0, by omega⟩ + 256 - 1) / 256)
        rw [heq]
      refine ⟨⟨?_, hSafe.2⟩, hRun.1, ?_, ?_, hRun.2.2.2⟩
      · obtain ⟨b, t, hpos⟩ := hSafe.1; exact ⟨b, t, by rw [hctx_eq]; exact hpos⟩
      · intro s0; obtain ⟨n, hn, h0, hit⟩ := hRun.2.1 s0
        refine ⟨n, hn, fun h => h0 (by simpa [hsch_eq] using h), fun it hlt => ?_⟩
        obtain ⟨q, sp, hsp, h1, h2, h3⟩ := hit it hlt
        exact ⟨q, sp, by rw [hsp_eq]; exact hsp, h1, h2, h3⟩
      · intro q sp hsp
        obtain ⟨s0, it, n, hne, hn, hlt, h1, h2⟩ := hRun.2.2.1 q sp (by rw [← hsp_eq]; exact hsp)
        exact ⟨s0, it, n, fun h => hne (by simpa [hsch_eq] using h), hn, hlt, h1, h2⟩)
    hL hT hM hSp hpre hcuts hplaced

/-- Every active output element `(b, 0, p)` (`p < splits(256, b) * 256`) is covered by a guarded write. -/
theorem active_elements_written_under {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜}
    (hSafe : SafePagedMqaLaunch L sz i) (hRun : SafePagedMqaRun L sz i rv)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L) (hT : TmaMapsFit L) (hM : MemIntFits M₀)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀)
    (b : Fin sz.B) (p : Fin sz.L) (hact : ActivePagedElem i b p) :
    let idx : List ℤ := [(b.val : ℤ), 0, (p.val : ℤ)]
    ∃ w ∈ summary.writes, w.elem.view = 0 ∧ ∃ cid t outers iter box,
      InGrid L summary.ntid cid t ∧
      LoopSummary.InOuterLoopsRV rv w.loop (threadEnv L cid t) M₀ outers ∧
      LoopSummary.InIterationRV rv w.loop (LoopSummary.bindOuters (threadEnv L cid t) outers 0) M₀ iter ∧
      InBox w.boxElems box ∧
      HoldsInRV rv (nestedIterBoxEnvRV L cid t w.loop outers iter w.boxElems box) M₀ w.guard ∧
      runPos idx w.span < w.span ∧
      (w.elem.indicesAtRV rv (nestedIterBoxEnvRV L cid t w.loop outers iter w.boxElems box) M₀).map
        (bumpLast · (runPos idx w.span)) = some idx := by
  have F := extract_pre_facts hL hT hM hSp hpre
  set sp := p.val / 256
  set rem := p.val % 256
  set wg := rem / 64
  set warpInWg := (rem % 64) / 16
  set sub16 := rem % 16
  set laneDiv4 := sub16 % 8
  set t := wg * 128 + warpInWg * 32 + laneDiv4 * 4
  have hsp_lt : sp < i.toPagedMqaLogitsIn.splits 256 b := by
    dsimp [sp]; dsimp [ActivePagedElem] at hact; omega
  obtain ⟨sm, iter, n343, hne_sm, hn343, hit_lt, hq_c, hkv_c⟩ := hRun.2.2.1 b sp hsp_lt
  set cid : Dim3 := ⟨sm.val, 0, 0⟩
  have hgrid : InGrid L summary.ntid cid t :=
    ⟨by rw [F.hgx]; exact sm.isLt, by rw [F.hgy]; dsimp [cid]; omega, by rw [F.hgz]; dsimp [cid]; omega,
     by dsimp [summary, t, wg, warpInWg, laneDiv4, sub16, rem]; omega⟩
  have hit_pf : LoopSummary.InIterationRV rv (some loop343) (LoopSummary.bindOuters (threadEnv L cid t) [] 0) M₀ iter := by
    refine ⟨n343, ?_, by exact_mod_cast hit_lt⟩
    simp [evalIntRV, evalRunVal, withRunVal, LoopSummary.bindOuters, threadEnv, cid, loop343, hn343]
  set env := nestedIterBoxEnvRV L cid t (some loop343) [] iter none 0
  have hsched := eval_sched_terms (rv := rv) (env := env) (s := sm) F hSafe
    (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, loop343, F.hload_48])
    (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, loop343, cid])
  have ht9_1 : evalIntRV rv env M₀ t9 = some 1 := by rw [hsched.2.2.2.2.2.2.2.2.2.1, if_neg hne_sm]
  have htid_e : evalIntRV rv env M₀ (.var .tid) = some (t : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
      LoopSummary.bindOuters, threadEnv, loop343]
  have ht10 : evalIntRV rv env M₀ t10 = some ((t / 32 : ℕ) : ℤ) := by
    dsimp only [t10]; exact evalIntRV_shr32 (k := 5) htid_e (by dsimp [t, wg, warpInWg, laneDiv4, sub16, rem]; omega) (by decide)
  have ht13_1 : evalIntRV rv env M₀ t13 = some 1 := by
    dsimp only [t13, t11, t12]
    have h1 : evalIntRV rv env M₀ (.app2 (.setp .ne ⟨.s, .w32⟩) t10 (.const 16)) = some 1 := by
      rw [evalIntRV_setp_s32 (c := .ne) ht10 (evalIntRV_const_local 16) (by dsimp [t, wg, warpInWg, laneDiv4, sub16, rem]; omega) (by decide), Option.some.injEq]
      simp only [Cmp.eval, decide_eq_true_eq]
      split_ifs with hc
      · rfl
      · exfalso; dsimp [t, wg, warpInWg, laneDiv4, sub16, rem] at hc; omega
    have h2 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.u, .w32⟩) t10 (.const 16)) = some 1 := by
      rw [evalIntRV_setp_u32 (c := .lt) ht10 (evalIntRV_const_local 16), Option.some.injEq]
      simp only [Cmp.eval, decide_eq_true_eq]
      split_ifs with hc
      · rfl
      · exfalso; dsimp [t, wg, warpInWg, laneDiv4, sub16, rem] at hc; omega
    exact evalIntRV_pbin_and_intro h1 h2
  have hgd14 : HoldsInRV rv env M₀ t14 := holdsInRV_of_evalIntRV (evalIntRV_pbin_and_intro ht9_1 ht13_1)
  obtain ⟨q', sp', _, _, _, _, ht26, ht16', ht31, ht34, _, _⟩ :=
    eval_math_write_common F hSafe hRun sm.isLt (by dsimp [t, wg, warpInWg, laneDiv4, sub16, rem]; omega) hit_pf hgd14
  -- Show `q' = b` and `sp' = sp` from `hq_c` / `hkv_c`
  have hq'_eq : q'.val = b.val := by
    have ht15_b : evalIntRV rv env M₀ t15 = some (b.val : ℤ) :=
      evalIntRV_carriedCta (hRun.1 _ _ _ _ _)
        (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, loop343, cid])
        (evalIntRV_const_local 0)
        (by simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, loop343])
        hq_c
    have ht26_b : evalIntRV rv env M₀ t26 = some (b.val : ℤ) := evalIntRV_cvt_u32_u64 ht15_b (by have := b.isLt; have := hSafe.2.1; omega)
    rw [ht26_b, Option.some.injEq, Nat.cast_inj] at ht26; exact ht26.symm
  have hsp'_eq : sp' = sp := by
    have ht16_sp : evalIntRV rv env M₀ t16 = some ((sp * 4 : ℕ) : ℤ) :=
      evalIntRV_carriedCta (hRun.1 _ _ _ _ _)
        (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, loop343, cid])
        (evalIntRV_const_local 0)
        (by simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, loop343])
        hkv_c
    rw [ht16_sp, Option.some.injEq, Nat.cast_inj] at ht16'; omega
  dsimp only [loop343] at hit_pf hgd14 ht26 ht31 ht34
  by_cases hsub : sub16 < 8
  · dsimp only [summary]
    refine ⟨_, List.Mem.head _, rfl, cid, t, [], iter, 0, hgrid, rfl, hit_pf, rfl, hgd14, by simp [runPos], ?_⟩
    have hp_eq : sp' * 256 + (t / 128) * 64 + ((t / 32) % 4) * 16 + (t % 32) / 4 = p.val := by
      rw [hsp'_eq]; dsimp [t, wg, warpInWg, laneDiv4, sub16, rem, sp]; omega
    rw [hq'_eq] at ht26; rw [hp_eq] at ht31
    simp [ViewElem.indicesAtRV, ht26, ht31, evalIntRV_const_local, runPos, bumpLast_zero_local]
  · dsimp only [summary]
    refine ⟨_, List.Mem.tail _ (List.Mem.head _), rfl, cid, t, [], iter, 0, hgrid, rfl, hit_pf, rfl, hgd14, by simp [runPos], ?_⟩
    have hp_eq : sp' * 256 + (t / 128) * 64 + ((t / 32) % 4) * 16 + (t % 32) / 4 + 8 = p.val := by
      rw [hsp'_eq]; dsimp [t, wg, warpInWg, laneDiv4, sub16, rem, sp]; omega
    rw [hq'_eq] at ht26; rw [hp_eq] at ht34
    simp [ViewElem.indicesAtRV, ht26, ht34, evalIntRV_const_local, runPos, bumpLast_zero_local]

/-- Every inactive output element `(b, 0, p)` (`splits(256, b) * 256 ≤ p < L`) is never overlapped
by any guarded write. -/
theorem inactive_elements_unwritten_under {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜}
    (hSafe : SafePagedMqaLaunch L sz i) (hRun : SafePagedMqaRun L sz i rv)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L) (hT : TmaMapsFit L) (hM : MemIntFits M₀)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀)
    (b : Fin sz.B) (p : Fin sz.L) (hinact : ¬ ActivePagedElem i b p) :
    ∀ w ∈ summary.writes, ∀ cid t outers iter box,
      ¬ w.NestedBoxOverlapsRV L M₀ summary.ntid rv cid t outers iter box
        (pBase L 24 + (b.val * sz.L + p.val) * 4) 4 := by
  have F := extract_pre_facts hL hT hM hSp hpre
  intro w hw cid t outers iter box hov
  obtain ⟨hg, hout, hit, hbox, hgd, start, hstart, hlt1, hlt2⟩ := hov
  have hcx_lt : cid.x < sz.S := F.hgx ▸ hg.1
  have ht_lt : t < 640 := hg.2.2.2
  dsimp only [summary] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  have hcell_b := F.hLogitsCell b p
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
    rcases outers with _ | _; swap; · cases hout
    have hbox0 : box = 0 := hbox; subst hbox0
    obtain ⟨q, sp, _, _, hcol8_sp, hcol8_L, _, _, _, _, ht25, ht32⟩ :=
      eval_math_write_common F hSafe hRun hcx_lt ht_lt hit hgd
    dsimp only [loop343] at ht25 ht32
    set col0 := sp * 256 + (t / 128) * 64 + ((t / 32) % 4) * 16 + (t % 32) / 4
    first
    | (rw [ht25, Option.some.injEq] at hstart
       have hcell_q := F.hLogitsCell q ⟨col0, by omega⟩
       dsimp only at hcell_q
       have hstart_nat : start.toNat = pBase L 24 + (q.val * sz.L + col0) * 4 := by
         rw [← hstart]
         have h1 : ((pBase L 24 : ℤ) + ((q.val : ℤ) * (sz.L : ℤ) + (col0 : ℤ)) * 4) =
             ((pBase L 24 + (q.val * sz.L + col0) * 4 : ℕ) : ℤ) := by push_cast; ring
         rw [h1, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (by omega : pBase L 24 + (q.val * sz.L + col0) * 4 < 2 ^ 64))]
         rfl
       dsimp only at hlt1 hlt2
       rw [hstart_nat] at hlt1 hlt2
       have heq_idx : q.val * sz.L + col0 = b.val * sz.L + p.val := by omega
       have hq_eq : q = b := Fin.ext (by
         have h1 : (q.val * sz.L + col0) / sz.L = q.val := by
           rw [Nat.mul_comm q.val sz.L, Nat.mul_add_div F.hL_pos, Nat.div_eq_of_lt (by omega : col0 < sz.L), add_zero]
         have h2 : (b.val * sz.L + p.val) / sz.L = b.val := by
           rw [Nat.mul_comm b.val sz.L, Nat.mul_add_div F.hL_pos, Nat.div_eq_of_lt p.isLt, add_zero]
         rw [← h1, heq_idx, h2])
       subst hq_eq
       have hcol_eq : col0 = p.val := by omega
       exact hinact (by dsimp [ActivePagedElem]; omega))
    | (rw [ht32, Option.some.injEq] at hstart
       have hcell_q := F.hLogitsCell q ⟨col0 + 8, by omega⟩
       dsimp only at hcell_q
       have hstart_nat : start.toNat = pBase L 24 + (q.val * sz.L + (col0 + 8)) * 4 := by
         rw [← hstart]
         have h1 : ((pBase L 24 : ℤ) + ((q.val : ℤ) * (sz.L : ℤ) + ((col0 + 8 : ℕ) : ℤ)) * 4) =
             ((pBase L 24 + (q.val * sz.L + (col0 + 8)) * 4 : ℕ) : ℤ) := by push_cast; ring
         rw [h1, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (by omega : pBase L 24 + (q.val * sz.L + (col0 + 8)) * 4 < 2 ^ 64))]
         rfl
       dsimp only at hlt1 hlt2
       rw [hstart_nat] at hlt1 hlt2
       have heq_idx : q.val * sz.L + (col0 + 8) = b.val * sz.L + p.val := by omega
       have hq_eq : q = b := Fin.ext (by
         have h1 : (q.val * sz.L + (col0 + 8)) / sz.L = q.val := by
           rw [Nat.mul_comm q.val sz.L, Nat.mul_add_div F.hL_pos, Nat.div_eq_of_lt (by omega : col0 + 8 < sz.L), add_zero]
         have h2 : (b.val * sz.L + p.val) / sz.L = b.val := by
           rw [Nat.mul_comm b.val sz.L, Nat.mul_add_div F.hL_pos, Nat.div_eq_of_lt p.isLt, add_zero]
         rw [← h1, heq_idx, h2])
       subst hq_eq
       have hcol_eq : col0 + 8 = p.val := by omega
       exact hinact (by dsimp [ActivePagedElem]; omega)))

/-! ## 6. All 108 Global Reads Land (`read_events_land_under`) -/

private def loop183 : LoopSummary :=
  { depth := 0, trips := SymTerm.var (Var.ctaTrips 183), tripsHold := SymTerm.const 1, site := 183, entry := t69 }

private def loop183Pred : LoopSummary :=
  { depth := 0, trips := t93, tripsHold := SymTerm.const 1, site := 183, entry := t69 }

/-- Reads of `schedule_meta` (`view 7`, sites `100, 101`, slots `0..3`): 48 reads total. -/
private theorem read_sched_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : (memSpec (𝕜 := 𝕜)).Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜}
    (F : PreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i)
    (site : ℕ) (gd : SymTerm) (slot : Fin 4) :
    summary.NestedBoxReadEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv
      { site := site, guard := gd,
        addr := if slot = 0 then t0 else if slot = 1 then t4 else if slot = 2 then t2 else t6,
        bytes := 4, loop := none,
        lift := .elems { view := 7, indices :=
          if slot = 0 then [t36, t37]
          else if slot = 1 then [t39, t40]
          else if slot = 2 then [t42, t43]
          else [t45, t46] } 1,
        cells := [] } := by
  unfold StructuralSummary.NestedBoxReadEventLandsRV
  dsimp only
  intro cid t hg
  refine ⟨trivial, ?_⟩
  intro outers hout iter _ box hbox _ layout hlay
  rcases outers with _ | _; swap; · cases hout
  have hbox0 : box = 0 := hbox; subst hbox0
  have hcx_lt : cid.x < sz.S := F.hgx ▸ hg.1
  have hS_lt : sz.S < 2 ^ 30 := hSafe.2.2.2.2.1
  set env := nestedIterBoxEnvRV L cid t none [] iter none 0
  let sm : Fin sz.S := ⟨cid.x, hcx_lt⟩
  have hsched := eval_sched_terms (rv := rv) (env := env) (s := sm) F hSafe
    (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, F.hload_48])
    (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, sm])
  have hcx_e : evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
      LoopSummary.bindOuters, threadEnv]
  have ht35 : evalIntRV rv env M₀ t35 = some ((cid.x * 2 : ℕ) : ℤ) := by
    dsimp only [t35]
    rw [evalIntRV_mulLo64 (bas := .s) hcx_e (evalIntRV_const_local 2), Option.some.injEq]
    have h1 : (cid.x : ℤ) * 2 = ((cid.x * 2 : ℕ) : ℤ) := by push_cast; rfl
    rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show cid.x * 2 < 2 ^ 64 by omega))
  have hint48 := F.hint_48
  have hsc00 := F.hSchedCell sm.castSucc 0
  have hsc01 := F.hSchedCell sm.castSucc 1
  have hsc10 := F.hSchedCell sm.succ 0
  have hsc11 := F.hSchedCell sm.succ 1
  dsimp only [memSpec, MemSpec.of, sm90_fp8_paged_mqa_logits_spec] at hlay
  dsimp only [memSpec, MemSpec.of] at sz s i
  rcases sz with ⟨B, Nn, H, D, NP, BS, MB, L_s, S_s, SPLIT⟩
  dsimp only [Sizes.S] at hcx_lt hS_lt hlay
  cases hlay
  fin_cases slot <;> simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · -- slot 0: `(cid.x, 0)`, `t0`, `[t36, t37]`
    have ht36 : evalIntRV rv env M₀ t36 = some (cid.x : ℤ) := by
      dsimp only [t36]; rw [evalIntRV_div_s64 ht35 (evalIntRV_const_local 2) (by omega) (by decide) (by decide)]
      congr 1; exact_mod_cast (show cid.x * 2 / 2 = cid.x by omega)
    have ht37 : evalIntRV rv env M₀ t37 = some 0 := by
      dsimp only [t37]; rw [evalIntRV_rem_s64 ht35 (evalIntRV_const_local 2) (by omega) (by decide) (by decide)]
      congr 1; exact_mod_cast (show cid.x * 2 % 2 = 0 by omega)
    refine ⟨_, rfl, [(cid.x : ℤ), 0], by simp [ViewElem.indicesAtRV, ht36, ht37], _, hsched.1, by decide, ?_⟩
    intro j hj; have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of, Spec.Shape.InShape]
    refine ⟨Or.inr ⟨⟨by omega, show (cid.x : ℤ) < S_s + 1 by omega⟩, ⟨by decide, by decide⟩, trivial⟩, ?_⟩
    intro e he; rcases e with ⟨es, ec, ⟨⟩⟩
    change [((es : ℕ) : ℤ), ((ec : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he; obtain ⟨hes, hec⟩ := he
    refine ⟨(pBase L 48 : ℤ) + ((cid.x : ℤ) * 2 + 0) * 4, .int .w32 false, .w32, Or.inl ⟨_, rfl, ?_⟩, rfl, rfl, ?_, Or.inl trivial⟩
    · dsimp only [memSpec, MemSpec.of]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, Width.bytes, Option.bind_some, hint48, hes, hec]
    · have h1 : (pBase L 48 : ℤ) + ((cid.x : ℤ) * 2 + 0) * 4 = ((pBase L 48 + (cid.x * 2) * 4 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show pBase L 48 + (cid.x * 2) * 4 < 2 ^ 64 by have := hsc00.2.1; simp [sm] at this; omega))]
  · -- slot 1: `(cid.x, 1)`, `t4`, `[t39, t40]`
    have ht38 : evalIntRV rv env M₀ t38 = some ((1 + cid.x * 2 : ℕ) : ℤ) := by
      dsimp only [t38]; rw [evalIntRV_add64 (bas := .s) (evalIntRV_const_local 1) ht35, Option.some.injEq]
      have h1 : (1 : ℤ) + ((cid.x * 2 : ℕ) : ℤ) = ((1 + cid.x * 2 : ℕ) : ℤ) := by push_cast; rfl
      rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show 1 + cid.x * 2 < 2 ^ 64 by omega))
    have ht39 : evalIntRV rv env M₀ t39 = some (cid.x : ℤ) := by
      dsimp only [t39]; rw [evalIntRV_div_s64 ht38 (evalIntRV_const_local 2) (by omega) (by decide) (by decide)]
      congr 1; exact_mod_cast (show (1 + cid.x * 2) / 2 = cid.x by omega)
    have ht40 : evalIntRV rv env M₀ t40 = some 1 := by
      dsimp only [t40]; rw [evalIntRV_rem_s64 ht38 (evalIntRV_const_local 2) (by omega) (by decide) (by decide)]
      congr 1; exact_mod_cast (show (1 + cid.x * 2) % 2 = 1 by omega)
    refine ⟨_, rfl, [(cid.x : ℤ), 1], by simp [ViewElem.indicesAtRV, ht39, ht40], _, hsched.2.2.2.2.1, by decide, ?_⟩
    intro j hj; have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of, Spec.Shape.InShape]
    refine ⟨Or.inr ⟨⟨by omega, show (cid.x : ℤ) < S_s + 1 by omega⟩, ⟨by decide, by decide⟩, trivial⟩, ?_⟩
    intro e he; rcases e with ⟨es, ec, ⟨⟩⟩
    change [((es : ℕ) : ℤ), ((ec : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he; obtain ⟨hes, hec⟩ := he
    refine ⟨(pBase L 48 : ℤ) + ((cid.x : ℤ) * 2 + 1) * 4, .int .w32 false, .w32, Or.inl ⟨_, rfl, ?_⟩, rfl, rfl, ?_, Or.inl trivial⟩
    · dsimp only [memSpec, MemSpec.of]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, Width.bytes, Option.bind_some, hint48, hes, hec]
    · have h1 : (pBase L 48 : ℤ) + ((cid.x : ℤ) * 2 + 1) * 4 = ((pBase L 48 + (cid.x * 2 + 1) * 4 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show pBase L 48 + (cid.x * 2 + 1) * 4 < 2 ^ 64 by have := hsc01.2.1; simp [sm] at this; omega))]
  · -- slot 2: `(cid.x + 1, 0)`, `t2`, `[t42, t43]`
    have ht41 : evalIntRV rv env M₀ t41 = some ((2 + cid.x * 2 : ℕ) : ℤ) := by
      dsimp only [t41]; rw [evalIntRV_add64 (bas := .s) (evalIntRV_const_local 2) ht35, Option.some.injEq]
      have h1 : (2 : ℤ) + ((cid.x * 2 : ℕ) : ℤ) = ((2 + cid.x * 2 : ℕ) : ℤ) := by push_cast; rfl
      rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show 2 + cid.x * 2 < 2 ^ 64 by omega))
    have ht42 : evalIntRV rv env M₀ t42 = some ((cid.x + 1 : ℕ) : ℤ) := by
      dsimp only [t42]; rw [evalIntRV_div_s64 ht41 (evalIntRV_const_local 2) (by omega) (by decide) (by decide)]
      congr 1; exact_mod_cast (show (2 + cid.x * 2) / 2 = cid.x + 1 by omega)
    have ht43 : evalIntRV rv env M₀ t43 = some 0 := by
      dsimp only [t43]; rw [evalIntRV_rem_s64 ht41 (evalIntRV_const_local 2) (by omega) (by decide) (by decide)]
      congr 1; exact_mod_cast (show (2 + cid.x * 2) % 2 = 0 by omega)
    refine ⟨_, rfl, [((cid.x + 1 : ℕ) : ℤ), 0], by simp [ViewElem.indicesAtRV, ht42, ht43], _, hsched.2.2.1, by decide, ?_⟩
    intro j hj; have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of, Spec.Shape.InShape]
    refine ⟨Or.inr ⟨⟨by omega, show ((cid.x + 1 : ℕ) : ℤ) < S_s + 1 by omega⟩, ⟨by decide, by decide⟩, trivial⟩, ?_⟩
    intro e he; rcases e with ⟨es, ec, ⟨⟩⟩
    change [((es : ℕ) : ℤ), ((ec : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he; obtain ⟨hes, hec⟩ := he
    refine ⟨(pBase L 48 : ℤ) + (((cid.x + 1 : ℕ) : ℤ) * 2 + 0) * 4, .int .w32 false, .w32, Or.inl ⟨_, rfl, ?_⟩, rfl, rfl, ?_, Or.inl trivial⟩
    · dsimp only [memSpec, MemSpec.of]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, Width.bytes, Option.bind_some, hint48, hes, hec]
    · have h1 : (pBase L 48 : ℤ) + (((cid.x + 1 : ℕ) : ℤ) * 2 + 0) * 4 = ((pBase L 48 + ((cid.x + 1) * 2) * 4 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show pBase L 48 + ((cid.x + 1) * 2) * 4 < 2 ^ 64 by have := hsc10.2.1; simp [sm] at this; omega))]
  · -- slot 3: `(cid.x + 1, 1)`, `t6`, `[t45, t46]`
    have ht44 : evalIntRV rv env M₀ t44 = some ((3 + cid.x * 2 : ℕ) : ℤ) := by
      dsimp only [t44]; rw [evalIntRV_add64 (bas := .s) (evalIntRV_const_local 3) ht35, Option.some.injEq]
      have h1 : (3 : ℤ) + ((cid.x * 2 : ℕ) : ℤ) = ((3 + cid.x * 2 : ℕ) : ℤ) := by push_cast; rfl
      rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show 3 + cid.x * 2 < 2 ^ 64 by omega))
    have ht45 : evalIntRV rv env M₀ t45 = some ((cid.x + 1 : ℕ) : ℤ) := by
      dsimp only [t45]; rw [evalIntRV_div_s64 ht44 (evalIntRV_const_local 2) (by omega) (by decide) (by decide)]
      congr 1; exact_mod_cast (show (3 + cid.x * 2) / 2 = cid.x + 1 by omega)
    have ht46 : evalIntRV rv env M₀ t46 = some 1 := by
      dsimp only [t46]; rw [evalIntRV_rem_s64 ht44 (evalIntRV_const_local 2) (by omega) (by decide) (by decide)]
      congr 1; exact_mod_cast (show (3 + cid.x * 2) % 2 = 1 by omega)
    refine ⟨_, rfl, [((cid.x + 1 : ℕ) : ℤ), 1], by simp [ViewElem.indicesAtRV, ht45, ht46], _, hsched.2.2.2.2.2.2.1, by decide, ?_⟩
    intro j hj; have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of, Spec.Shape.InShape]
    refine ⟨Or.inr ⟨⟨by omega, show ((cid.x + 1 : ℕ) : ℤ) < S_s + 1 by omega⟩, ⟨by decide, by decide⟩, trivial⟩, ?_⟩
    intro e he; rcases e with ⟨es, ec, ⟨⟩⟩
    change [((es : ℕ) : ℤ), ((ec : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he; obtain ⟨hes, hec⟩ := he
    refine ⟨(pBase L 48 : ℤ) + (((cid.x + 1 : ℕ) : ℤ) * 2 + 1) * 4, .int .w32 false, .w32, Or.inl ⟨_, rfl, ?_⟩, rfl, rfl, ?_, Or.inl trivial⟩
    · dsimp only [memSpec, MemSpec.of]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, Width.bytes, Option.bind_some, hint48, hes, hec]
    · have h1 : (pBase L 48 : ℤ) + (((cid.x + 1 : ℕ) : ℤ) * 2 + 1) * 4 = ((pBase L 48 + ((cid.x + 1) * 2 + 1) * 4 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show pBase L 48 + ((cid.x + 1) * 2 + 1) * 4 < 2 ^ 64 by have := hsc11.2.1; simp [sm] at this; omega))]

/-- Helper to finish any `context_lens[q, 0]` (`view 5`) read once `q < sz.B` and `addr` / `idx` are evaluated. -/
private theorem finish_ctx_read {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : (memSpec (𝕜 := 𝕜)).Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜}
    {env : Var → Option (Val 𝕜)} {addrT idxT : SymTerm} {q : ℕ}
    (F : PreFacts L M₀ sz i) (hq_lt : q < sz.B)
    (hidx : evalIntRV rv env M₀ idxT = some (q : ℤ))
    (haddr : evalIntRV rv env M₀ addrT = some ((pBase L 16 + q * 4 : ℕ) : ℤ))
    {layout : Layout _ _ _} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view, layout.inputs[5]? = some view ∧
      ∃ idx, ({ view := 5, indices := [idxT, SymTerm.const 0] } : ViewElem).indicesAtRV rv env M₀ = some idx ∧
      ∃ start, evalIntRV rv env M₀ addrT = some start ∧ 0 < 1 ∧
        ∀ j : ℕ, j < 1 → ((view.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L ∧
            ∃ p w_t, view.BufferCell (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L p w_t ∧
              1 * w_t.bytes = 4 ∧ start = (p - j * w_t.bytes) % 2 ^ 64) ∨
          view.shape.InShape (bumpLast idx j)) ∧
        ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
          ∃ p target w_t, StructuralSummary.TensorLayoutElemPtrAt view (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ e p target ∧
            target.ptxWidth = some w_t ∧ 1 * w_t.bytes = 4 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
            (1 = 1 ∨ (p - j * w_t.bytes) % 4 = 0 ∧ (∃ f, target = .float f) ∧
              ∃ x : ExtReal 𝕜, (⌞(view.tensor (s, i))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  have hNn := F.hNn
  have hint16 := F.hint_16
  have hctx := F.hCtxCell ⟨q, hq_lt⟩ (by omega)
  dsimp only [memSpec, MemSpec.of, sm90_fp8_paged_mqa_logits_spec] at hlay
  dsimp only [memSpec, MemSpec.of] at sz s i
  rcases sz with ⟨B, Nn, H, D, NP, BS, MB, L_s, S_s, SPLIT⟩
  dsimp only [Sizes.B, Sizes.Nn] at hNn hq_lt hlay
  subst hNn; cases hlay
  refine ⟨_, rfl, [(q : ℤ), 0], by simp [ViewElem.indicesAtRV, hidx, evalIntRV_const_local], _, haddr, by decide, ?_⟩
  intro j hj; have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
  simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of, Spec.Shape.InShape]
  refine ⟨Or.inr ⟨⟨by omega, show (q : ℤ) < B by omega⟩, ⟨by decide, show (0 : ℤ) < 1 by decide⟩, trivial⟩, ?_⟩
  intro e he; rcases e with ⟨eb, et, ⟨⟩⟩
  change [((eb : ℕ) : ℤ), ((et : ℕ) : ℤ)] = _ at he
  simp only [List.cons.injEq, Nat.cast_inj, and_true] at he; obtain ⟨heb, het⟩ := he
  refine ⟨(pBase L 16 : ℤ) + (q : ℤ) * 4, .int .w32 false, .w32, Or.inl ⟨_, rfl, ?_⟩, rfl, rfl, ?_, Or.inl trivial⟩
  · dsimp only [memSpec, MemSpec.of]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, Width.bytes, Option.bind_some, hint16, heb, het]
  · have h1 : (pBase L 16 : ℤ) + (q : ℤ) * 4 = ((pBase L 16 + q * 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show pBase L 16 + q * 4 < 2 ^ 64 by have := hctx.2.1; dsimp only at this; omega))]

/-- Initial `context_lens[start_q, 0]` read (`site 106`, 12 copies): safe under `SafePagedMqaLaunch`
(excludes all-zero `context_lens` OOB bug). -/
private theorem read_ctx_init_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : (memSpec (𝕜 := 𝕜)).Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜}
    (F : PreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i) (gd : SymTerm) :
    summary.NestedBoxReadEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv
      { site := 106, guard := gd, addr := t47, bytes := 4, loop := none,
        lift := .elems { view := 5, indices := [t48, SymTerm.const 0] } 1, cells := [] } := by
  unfold StructuralSummary.NestedBoxReadEventLandsRV; dsimp only
  intro cid t hg; refine ⟨trivial, ?_⟩
  intro outers hout iter _ box hbox _ layout hlay
  rcases outers with _ | _; swap; · cases hout
  have hbox0 : box = 0 := hbox; subst hbox0
  have hcx_lt : cid.x < sz.S := F.hgx ▸ hg.1
  let sm : Fin sz.S := ⟨cid.x, hcx_lt⟩
  set env := nestedIterBoxEnvRV L cid t none [] iter none 0
  have hsched := eval_sched_terms (rv := rv) (env := env) (s := sm) F hSafe
    (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, F.hload_48])
    (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, sm])
  have hsb := sched_bounds F hSafe sm
  obtain ⟨hsq_lt, _, _⟩ := hsb.1
  set sq : ℕ := toNat0 (i.schedule_meta sm.castSucc 0)
  have hB_lt : sz.B < 2 ^ 31 := by have := hSafe.2.1; omega
  have hp16_e : evalIntRV rv env M₀ (.var (.param 16 .w64)) = some (pBase L 16 : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
      LoopSummary.bindOuters, threadEnv, F.hload_16]
  have ht48 : evalIntRV rv env M₀ t48 = some (sq : ℤ) :=
    evalIntRV_cvt_u32_u64 (v := sq) hsched.2.1 (by omega)
  have ht47 : evalIntRV rv env M₀ t47 = some ((pBase L 16 + sq * 4 : ℕ) : ℤ) := by
    dsimp only [t47]
    have hm := evalIntRV_mulWide_u32 (va := sq) hsched.2.1 (evalIntRV_const_local 4) (by omega) (by decide)
    rw [evalIntRV_add64 (bas := .s) hp16_e hm, Option.some.injEq]
    have h1 : (pBase L 16 : ℤ) + ((sq * 4 : ℕ) : ℤ) =
        ((pBase L 16 + sq * 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h1]
    have hctx := F.hCtxCell ⟨sq, hsq_lt⟩ (by have := F.hNn; omega)
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show pBase L 16 + sq * 4 < 2 ^ 64 by have := hctx.2.1; dsimp only at this; omega))
  exact finish_ctx_read F hsq_lt ht48 ht47 hlay

/-- Helper: from `¬ ((q + 1 ≥u eq) ∧ ((q + 1 ≠ eq) ∨ (esp * 4 == 0)))` and `eq < B ∨ (eq = B ∧ esp = 0)`,
deduce `q + 1 < B`. -/
private theorem next_q_lt_of_not_done {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {qT eqT espT : SymTerm} {q eq esp B : ℕ}
    (hq_lt31 : q + 1 < 2 ^ 31) (heq_lt31 : eq < 2 ^ 31) (hesp_lt31 : esp * 4 < 2 ^ 31)
    (heq_bd : eq < B ∨ (eq = B ∧ esp = 0))
    (hq : evalIntRV rv env M₀ qT = some ((q + 1 : ℕ) : ℤ))
    (heq : evalIntRV rv env M₀ eqT = some (eq : ℤ))
    (hesp : evalIntRV rv env M₀ espT = some ((esp * 4 : ℕ) : ℤ))
    (hnot : HoldsInRV rv env M₀ (.app1 .pnot (.app2 (.pbin .and)
      (.app2 (.setp .ge ⟨.u, .w32⟩) qT eqT)
      (.app2 (.pbin .or) (.app2 (.setp .ne ⟨.s, .w32⟩) qT eqT) (.app2 (.setp .eq ⟨.s, .w32⟩) espT (.const 0)))))) :
    q + 1 < B := by
  have h1 := evalIntRV_eq_one_of_holds hnot
  have hge := evalIntRV_setp_u32 (c := .ge) hq heq
  have hne := evalIntRV_setp_s32 (c := .ne) hq heq hq_lt31 heq_lt31
  have hz := evalIntRV_setp_s32 (c := .eq) hesp (evalIntRV_const_local 0) hesp_lt31 (by decide)
  have hor := evalIntRV_pbin_or hne hz
  have hand := evalIntRV_pbin_and hge hor
  rw [evalIntRV_pnot hand, Option.some.injEq] at h1
  simp only [Cmp.eval, decide_eq_true_eq, decide_eq_false_iff_not] at h1
  rcases heq_bd with hlt | ⟨rfl, rfl⟩ <;> by_contra hc <;>
    (simp [show (eq : ℤ) ≤ ((q + 1 : ℕ) : ℤ) by omega] at h1; omega)

/-- Prologue `context_lens[start_q + 1, 0]` reads (`site 139`, 16 copies: 8 with `t65`, 8 with `t68`). -/
private theorem read_ctx_next_init_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : (memSpec (𝕜 := 𝕜)).Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜}
    (F : PreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i) (gd : SymTerm)
    (hgd_elim : ∀ env, HoldsInRV rv env M₀ gd → HoldsInRV rv env M₀ t65 ∨ HoldsInRV rv env M₀ t68) :
    summary.NestedBoxReadEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv
      { site := 139, guard := gd, addr := t66, bytes := 4, loop := none,
        lift := .elems { view := 5, indices := [t67, SymTerm.const 0] } 1, cells := [] } := by
  unfold StructuralSummary.NestedBoxReadEventLandsRV; dsimp only
  intro cid t hg; refine ⟨trivial, ?_⟩
  intro outers hout iter _ box hbox hgd layout hlay
  rcases outers with _ | _; swap; · cases hout
  have hbox0 : box = 0 := hbox; subst hbox0
  have hcx_lt : cid.x < sz.S := F.hgx ▸ hg.1
  let sm : Fin sz.S := ⟨cid.x, hcx_lt⟩
  set env := nestedIterBoxEnvRV L cid t none [] iter none 0
  have hsched := eval_sched_terms (rv := rv) (env := env) (s := sm) F hSafe
    (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, F.hload_48])
    (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, sm])
  have hsb := sched_bounds F hSafe sm
  obtain ⟨hsq_lt, _, _⟩ := hsb.1
  set sq : ℕ := toNat0 (i.schedule_meta sm.castSucc 0)
  set eq : ℕ := toNat0 (i.schedule_meta sm.succ 0)
  set esp : ℕ := toNat0 (i.schedule_meta sm.succ 1)
  have hB_lt : sz.B < 2 ^ 31 := by have := hSafe.2.1; omega
  have hL_lt : sz.L < 2 ^ 31 := hSafe.2.2.1
  have ht63 : evalIntRV rv env M₀ t63 = some ((sq + 1 : ℕ) : ℤ) := by
    dsimp only [t63]
    rw [evalIntRV_add32 (bas := .s) hsched.2.1 (evalIntRV_const_local 1), Option.some.injEq]
    have h1 : (sq : ℤ) + 1 = ((sq + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show sq + 1 < 2 ^ 32 by omega))
  have hsq1_lt : sq + 1 < sz.B := by
    rcases hgd_elim env hgd with h65 | h68
    · have h64 := evalIntRV_eq_one_of_holds (holdsInRV_pbin_and_elim h65).2
      dsimp only [t64] at h64
      rw [evalIntRV_setp_u32 (c := .lt) (va := sq + 1) (vb := eq) ht63 hsched.2.2.2.1, Option.some.injEq] at h64
      simp only [Cmp.eval, decide_eq_true_eq] at h64
      have hlt_eq : sq + 1 < eq := by split_ifs at h64 <;> omega
      rcases hsb.2.1 with h | ⟨h, _⟩ <;> omega
    · have hnot := evalIntRV_eq_one_of_holds (holdsInRV_pbin_and_elim h68).2
      dsimp only [t51] at hnot
      have heq_lt31 : eq < 2 ^ 31 := by rcases hsb.2.1 with h | ⟨h, _⟩ <;> omega
      have hesp_lt31 : esp * 4 < 2 ^ 31 := by have := hsb.2.2.1; omega
      have hne := evalIntRV_setp_s32 (c := .ne) (va := sq + 1) (vb := eq) ht63 hsched.2.2.2.1 (by omega) heq_lt31
      have hz := evalIntRV_setp_s32 (c := .eq) (va := esp * 4) hsched.2.2.2.2.2.2.2.1 (evalIntRV_const_local 0) hesp_lt31 (by decide)
      rw [evalIntRV_pnot (evalIntRV_pbin_or hne hz), Option.some.injEq] at hnot
      simp only [Cmp.eval, decide_eq_true_eq, decide_eq_false_iff_not] at hnot
      have hnot' : sq + 1 = eq ∧ esp * 4 ≠ 0 := by
        by_cases h1 : ((sq + 1 : ℕ) : ℤ) = (eq : ℤ) <;>
        by_cases h2 : ((esp * 4 : ℕ) : ℤ) = 0 <;>
          simp [h1, h2] at hnot <;> omega
      rcases hsb.2.1 with h | ⟨heqB, hesp0⟩ <;> omega
  have hp16_e : evalIntRV rv env M₀ (.var (.param 16 .w64)) = some (pBase L 16 : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
      LoopSummary.bindOuters, threadEnv, F.hload_16]
  have ht67 : evalIntRV rv env M₀ t67 = some ((sq + 1 : ℕ) : ℤ) := by
    dsimp only [t67]
    have ht48 : evalIntRV rv env M₀ t48 = some (sq : ℤ) :=
      evalIntRV_cvt_u32_u64 (v := sq) hsched.2.1 (by omega)
    rw [evalIntRV_add64 (bas := .s) (evalIntRV_const_local 1) ht48, Option.some.injEq]
    have h1 : (1 : ℤ) + (sq : ℤ) = ((sq + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show sq + 1 < 2 ^ 64 by omega))
  have ht66 : evalIntRV rv env M₀ t66 = some ((pBase L 16 + (sq + 1) * 4 : ℕ) : ℤ) := by
    dsimp only [t66]
    have hm := evalIntRV_mulWide_u32 (va := sq + 1) ht63 (evalIntRV_const_local 4) (by omega) (by decide)
    rw [evalIntRV_add64 (bas := .s) hp16_e hm, Option.some.injEq]
    have h1 : (pBase L 16 : ℤ) + (((sq + 1) * 4 : ℕ) : ℤ) =
        ((pBase L 16 + (sq + 1) * 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h1]
    have hctx := F.hCtxCell ⟨sq + 1, hsq1_lt⟩ (by have := F.hNn; omega)
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show pBase L 16 + (sq + 1) * 4 < 2 ^ 64 by have := hctx.2.1; dsimp only at this; omega))
  exact finish_ctx_read F hsq1_lt ht67 ht66 hlay

/-- Loop `context_lens[q + 1, 0]` reads: `site 359` (math loop `343`, 4 copies) and `site 317` (TMA loop `183`, 8 copies). -/
private theorem read_ctx_loop343_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : (memSpec (𝕜 := 𝕜)).Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜}
    (F : PreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i) (hRun : SafePagedMqaRun L sz i rv) :
    summary.NestedBoxReadEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv
      { site := 359, guard := t53, addr := t54, bytes := 4, loop := some loop343,
        lift := .elems { view := 5, indices := [t55, SymTerm.const 0] } 1, cells := [] } := by
  unfold StructuralSummary.NestedBoxReadEventLandsRV; dsimp only
  intro cid t hg
  refine ⟨⟨trivial, fun outers hout _ => by cases outers with | nil => rfl | cons _ _ => cases hout⟩, ?_⟩
  intro outers hout iter hit box hbox hgd layout hlay
  rcases outers with _ | _; swap; · cases hout
  have hbox0 : box = 0 := hbox; subst hbox0
  have hcx_lt : cid.x < sz.S := F.hgx ▸ hg.1
  let sm : Fin sz.S := ⟨cid.x, hcx_lt⟩
  obtain ⟨n343, hn343, _, hiter343⟩ := hRun.2.1 sm
  dsimp only [LoopSummary.InIterationRV, loop343] at hit
  obtain ⟨n, hn, hlt_n⟩ := hit
  have hn_eq : evalIntRV rv (LoopSummary.bindOuters (threadEnv L cid t) [] 0) M₀ (.var (.ctaTrips 343)) = some (n343 : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, LoopSummary.bindOuters, threadEnv, sm, hn343]
  rw [hn_eq, Option.some.injEq] at hn; subst hn
  obtain ⟨q, _, _, hq_c, _, _⟩ := hiter343 iter (by exact_mod_cast hlt_n)
  set env := nestedIterBoxEnvRV L cid t (some loop343) [] iter none 0
  have hsched := eval_sched_terms (rv := rv) (env := env) (s := sm) F hSafe
    (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, loop343, F.hload_48])
    (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, loop343, sm])
  have hsb := sched_bounds F hSafe sm
  have hB_lt : sz.B < 2 ^ 31 := by have := hSafe.2.1; omega
  have hL_lt : sz.L < 2 ^ 31 := hSafe.2.2.1
  have ht15 : evalIntRV rv env M₀ t15 = some (q.val : ℤ) :=
    evalIntRV_carriedCta (hRun.1 _ _ _ _ _)
      (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, loop343, sm])
      (evalIntRV_const_local 0)
      (by simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, loop343])
      hq_c
  have ht50 : evalIntRV rv env M₀ t50 = some ((q.val + 1 : ℕ) : ℤ) := by
    dsimp only [t50]; rw [evalIntRV_add32 (bas := .s) ht15 (evalIntRV_const_local 1), Option.some.injEq]
    have h1 : (q.val : ℤ) + 1 = ((q.val + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show q.val + 1 < 2 ^ 32 by have := q.isLt; omega))
  have hnot52 : HoldsInRV rv env M₀ (.app1 .pnot t52) := (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim hgd).1).2).2
  have hq1_lt : q.val + 1 < sz.B :=
    next_q_lt_of_not_done (eq := toNat0 (i.schedule_meta sm.succ 0)) (esp := toNat0 (i.schedule_meta sm.succ 1))
      (by have := q.isLt; omega) (by rcases hsb.2.1 with h | ⟨h, _⟩ <;> omega)
      (by have := hsb.2.2.1; omega) hsb.2.1 ht50 hsched.2.2.2.1 hsched.2.2.2.2.2.2.2.1 hnot52
  have hp16_e : evalIntRV rv env M₀ (.var (.param 16 .w64)) = some (pBase L 16 : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
      LoopSummary.bindOuters, threadEnv, loop343, F.hload_16]
  have ht55 : evalIntRV rv env M₀ t55 = some ((q.val + 1 : ℕ) : ℤ) := by
    dsimp only [t55]
    have ht26 : evalIntRV rv env M₀ t26 = some (q.val : ℤ) := evalIntRV_cvt_u32_u64 ht15 (by have := q.isLt; omega)
    rw [evalIntRV_add64 (bas := .s) (evalIntRV_const_local 1) ht26, Option.some.injEq]
    have h1 : (1 : ℤ) + (q.val : ℤ) = ((q.val + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show q.val + 1 < 2 ^ 64 by omega))
  have ht54 : evalIntRV rv env M₀ t54 = some ((pBase L 16 + (q.val + 1) * 4 : ℕ) : ℤ) := by
    dsimp only [t54]
    have hm := evalIntRV_mulWide_u32 ht50 (evalIntRV_const_local 4) (by omega) (by decide)
    rw [evalIntRV_add64 (bas := .s) hp16_e hm, Option.some.injEq]
    have h1 : (pBase L 16 : ℤ) + (((q.val + 1) * 4 : ℕ) : ℤ) = ((pBase L 16 + (q.val + 1) * 4 : ℕ) : ℤ) := by push_cast; rfl
    rw [h1]
    have hctx := F.hCtxCell ⟨q.val + 1, hq1_lt⟩ (by have := F.hNn; omega)
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show pBase L 16 + (q.val + 1) * 4 < 2 ^ 64 by have := hctx.2.1; dsimp only at this; omega))
  exact finish_ctx_read F hq1_lt ht55 ht54 hlay

private theorem read_ctx_loop183_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : (memSpec (𝕜 := 𝕜)).Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜}
    (F : PreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i) (hRun : SafePagedMqaRun L sz i rv)
    (gd : SymTerm) (hgd_elim : ∀ env, HoldsInRV rv env M₀ gd → HoldsInRV rv env M₀ t91) :
    summary.NestedBoxReadEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv
      { site := 317, guard := gd, addr := t92, bytes := 4, loop := some loop183Pred,
        lift := .elems { view := 5, indices := [t94, SymTerm.const 0] } 1, cells := [] } := by
  unfold StructuralSummary.NestedBoxReadEventLandsRV; dsimp only
  intro cid t hg
  refine ⟨⟨trivial, fun outers hout _ => by cases outers with | nil => rfl | cons _ _ => cases hout⟩, ?_⟩
  intro outers hout iter hit box hbox hgd layout hlay
  rcases outers with _ | _; swap; · cases hout
  have hbox0 : box = 0 := hbox; subst hbox0
  have hcx_lt : cid.x < sz.S := F.hgx ▸ hg.1
  let sm : Fin sz.S := ⟨cid.x, hcx_lt⟩
  obtain ⟨n183, hn183, _, hiter183⟩ := hRun.2.2.2 sm
  dsimp only [LoopSummary.InIterationRV, loop183Pred] at hit
  obtain ⟨n, hn, hlt_n⟩ := hit
  have hn_eq : evalIntRV rv (LoopSummary.bindOuters (threadEnv L cid t) [] 0) M₀ t93 = some (max ((n183 : ℤ) - 1) 0) := by
    dsimp only [t93]
    have htr : evalIntRV rv (LoopSummary.bindOuters (threadEnv L cid t) [] 0) M₀ (.var (.ctaTrips 183)) = some (n183 : ℤ) := by
      simp [evalIntRV, evalRunVal, withRunVal, LoopSummary.bindOuters, threadEnv, sm, hn183]
    have hsub := evalIntRV_zbin (op := .sub) htr (evalIntRV_const_local 1)
    rw [evalIntRV_zbin (op := .max) hsub (evalIntRV_const_local 0)]; rfl
  rw [hn_eq, Option.some.injEq] at hn; subst hn
  have hit_lt : iter < n183 := by omega
  obtain ⟨_, _, _, ⟨q', hq'_c⟩, _⟩ := hiter183 iter hit_lt
  set env := nestedIterBoxEnvRV L cid t (some loop183Pred) [] iter none 0
  have hsched := eval_sched_terms (rv := rv) (env := env) (s := sm) F hSafe
    (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, loop183Pred, F.hload_48])
    (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, loop183Pred, sm])
  have hsb := sched_bounds F hSafe sm
  have hB_lt : sz.B < 2 ^ 31 := by have := hSafe.2.1; omega
  have hL_lt : sz.L < 2 ^ 31 := hSafe.2.2.1
  have ht85 : evalIntRV rv env M₀ t85 = some (q'.val : ℤ) :=
    evalIntRV_carriedCta (hRun.1 _ _ _ _ _)
      (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, loop183Pred, sm])
      (evalIntRV_const_local 0)
      (by simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, loop183Pred])
      hq'_c
  have ht89 : evalIntRV rv env M₀ t89 = some ((q'.val + 1 : ℕ) : ℤ) := by
    dsimp only [t89]; rw [evalIntRV_add32 (bas := .s) ht85 (evalIntRV_const_local 1), Option.some.injEq]
    have h1 : (q'.val : ℤ) + 1 = ((q'.val + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show q'.val + 1 < 2 ^ 32 by have := q'.isLt; omega))
  have hnot90 : HoldsInRV rv env M₀ (.app1 .pnot t90) := (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim (hgd_elim env hgd)).2).2
  have hq1_lt : q'.val + 1 < sz.B :=
    next_q_lt_of_not_done (eq := toNat0 (i.schedule_meta sm.succ 0)) (esp := toNat0 (i.schedule_meta sm.succ 1))
      (by have := q'.isLt; omega) (by rcases hsb.2.1 with h | ⟨h, _⟩ <;> omega)
      (by have := hsb.2.2.1; omega) hsb.2.1 ht89 hsched.2.2.2.1 hsched.2.2.2.2.2.2.2.1 hnot90
  have hp16_e : evalIntRV rv env M₀ (.var (.param 16 .w64)) = some (pBase L 16 : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
      LoopSummary.bindOuters, threadEnv, loop183Pred, F.hload_16]
  have ht94 : evalIntRV rv env M₀ t94 = some ((q'.val + 1 : ℕ) : ℤ) := by
    dsimp only [t94]
    have hcv := evalIntRV_cvt_u32_u64 ht85 (by have := q'.isLt; omega)
    rw [evalIntRV_add64 (bas := .s) (evalIntRV_const_local 1) hcv, Option.some.injEq]
    have h1 : (1 : ℤ) + (q'.val : ℤ) = ((q'.val + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show q'.val + 1 < 2 ^ 64 by omega))
  have ht92 : evalIntRV rv env M₀ t92 = some ((pBase L 16 + (q'.val + 1) * 4 : ℕ) : ℤ) := by
    dsimp only [t92]
    have hm := evalIntRV_mulWide_u32 ht89 (evalIntRV_const_local 4) (by omega) (by decide)
    rw [evalIntRV_add64 (bas := .s) hp16_e hm, Option.some.injEq]
    have h1 : (pBase L 16 : ℤ) + (((q'.val + 1) * 4 : ℕ) : ℤ) = ((pBase L 16 + (q'.val + 1) * 4 : ℕ) : ℤ) := by push_cast; rfl
    rw [h1]
    have hctx := F.hCtxCell ⟨q'.val + 1, hq1_lt⟩ (by have := F.hNn; omega)
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show pBase L 16 + (q'.val + 1) * 4 < 2 ^ 64 by have := hctx.2.1; dsimp only at this; omega))
  exact finish_ctx_read F hq1_lt ht94 ht92 hlay

/-- Reads of `block_table` (`view 6`, `site 255`, 8 copies in loop `183`: 2 with `t80/t84`, 6 with `t104/t105`). -/
private theorem read_bt_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : (memSpec (𝕜 := 𝕜)).Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜}
    (F : PreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i) (hRun : SafePagedMqaRun L sz i rv)
    (useT19 : Bool) (gd : SymTerm)
    (hgd_elim : ∀ env, HoldsInRV rv env M₀ gd →
      (if useT19 then HoldsInRV rv env M₀ t102 ∧ HoldsInRV rv env M₀ t96
       else HoldsInRV rv env M₀ t76 ∧ HoldsInRV rv env M₀ t56)) :
    summary.NestedBoxReadEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv
      { site := 255, guard := gd,
        addr := if useT19 then t104 else t80, bytes := 4, loop := some loop183,
        lift := .elems { view := 6, indices := [t81, if useT19 then t105 else t84] } 1, cells := [] } := by
  unfold StructuralSummary.NestedBoxReadEventLandsRV; dsimp only
  intro cid t hg
  refine ⟨⟨trivial, fun outers hout _ => by cases outers with | nil => rfl | cons _ _ => cases hout⟩, ?_⟩
  intro outers hout iter hit box hbox hgd layout hlay
  rcases outers with _ | _; swap; · cases hout
  have hbox0 : box = 0 := hbox; subst hbox0
  have hcx_lt : cid.x < sz.S := F.hgx ▸ hg.1
  have ht_lt : t < 640 := hg.2.2.2
  let sm : Fin sz.S := ⟨cid.x, hcx_lt⟩
  obtain ⟨n183, hn183, _, hiter183⟩ := hRun.2.2.2 sm
  dsimp only [LoopSummary.InIterationRV, loop183] at hit
  obtain ⟨n, hn, hlt_n⟩ := hit
  have hn_eq : evalIntRV rv (LoopSummary.bindOuters (threadEnv L cid t) [] 0) M₀ (.var (.ctaTrips 183)) = some (n183 : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, LoopSummary.bindOuters, threadEnv, sm, hn183]
  rw [hn_eq, Option.some.injEq] at hn; subst hn
  obtain ⟨⟨q, hq_c⟩, ⟨kv, hkv_lt, hkv_c⟩, ⟨nb, hnb_le, hnb_c⟩, _⟩ := hiter183 iter (by exact_mod_cast hlt_n)
  set env := nestedIterBoxEnvRV L cid t (some loop183) [] iter none 0
  have hB_lt : sz.B < 2 ^ 31 := by have := hSafe.2.1; omega
  have hL_lt : sz.L < 2 ^ 31 := hSafe.2.2.1
  have hMB_lt : sz.MB < 2 ^ 30 := hSafe.2.2.2.1
  have hbt_bd : sz.B * pU32 L 8 + sz.MB < 2 ^ 62 := hSafe.2.2.2.2.2
  have htid_e : evalIntRV rv env M₀ (.var .tid) = some (t : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
      LoopSummary.bindOuters, threadEnv, loop183]
  have ht10 : evalIntRV rv env M₀ t10 = some ((t / 32 : ℕ) : ℤ) := by
    dsimp only [t10]; exact evalIntRV_shr32 (k := 5) htid_e (by omega) (by decide)
  have ht17 : evalIntRV rv env M₀ t17 = some ((t / 32 * 32 : ℕ) : ℤ) := by
    dsimp only [t17]
    rw [evalIntRV_shl32 (bas := .u) (k := 5) ht10 (by decide), Option.some.injEq]
    exact_mod_cast Nat.mod_eq_of_lt (by omega : t / 32 * 32 < 2 ^ 32)
  have ht_ge512 : 512 ≤ t := by
    have hel := hgd_elim env hgd
    cases useT19
    · simp only [Bool.false_eq_true, ↓reduceIte] at hel
      have h56 := evalIntRV_eq_one_of_holds hel.2
      dsimp only [t56, t11] at h56
      rw [evalIntRV_pnot (evalIntRV_setp_s32 (c := .ne) ht10 (evalIntRV_const_local 16) (by omega) (by decide)), Option.some.injEq] at h56
      simp only [Cmp.eval, decide_eq_true_eq] at h56
      split_ifs at h56 <;> omega
    · simp only [↓reduceIte] at hel
      have hnot12 := evalIntRV_eq_one_of_holds (holdsInRV_pbin_and_elim hel.2).2
      dsimp only [t12] at hnot12
      rw [evalIntRV_pnot (evalIntRV_setp_u32 (c := .lt) ht10 (evalIntRV_const_local 16)), Option.some.injEq] at hnot12
      simp only [Cmp.eval, decide_eq_true_eq] at hnot12
      split_ifs at hnot12 <;> omega
  set woff := t / 32 - 16
  have hwoff_lt : woff < 4 := by dsimp [woff]; omega
  have ht18 : evalIntRV rv env M₀ t18 = some (woff : ℤ) := by
    dsimp only [t18]
    have ha := evalIntRV_add32 (bas := .s) ht17 (evalIntRV_const_local 4294966784)
    have hmod : (((t / 32 * 32 : ℕ) : ℤ) + 4294966784) % 2 ^ 32 = ((woff * 32 : ℕ) : ℤ) := by
      have h1 : ((t / 32 * 32 : ℕ) : ℤ) + 4294966784 = ((woff * 32 : ℕ) : ℤ) + 1 * 2 ^ 32 := by
        dsimp [woff]; push_cast; omega
      rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show woff * 32 < 2 ^ 32 by omega))]
    rw [hmod] at ha
    rw [evalIntRV_shr32 (k := 5) ha (by omega) (by decide), Option.some.injEq]
    exact_mod_cast (show woff * 32 / 2 ^ 5 = woff by omega)
  have ht19 : evalIntRV rv env M₀ t19 = some (woff : ℤ) := by
    dsimp only [t19]
    have hgt : evalIntRV rv env M₀ (.app2 (.setp .gt ⟨.u, .w32⟩) t17 (.const 511)) = some 1 := by
      rw [evalIntRV_setp_u32 (c := .gt) ht17 (evalIntRV_const_local 511), Option.some.injEq]
      simp only [Cmp.eval, decide_eq_true_eq]; split_ifs <;> omega
    exact evalIntRV_selp (vb := 0) hgt (fun _ => ht18) (fun hc => absurd rfl hc)
  have ht23 : evalIntRV rv env M₀ t23 = some ((t % 32 : ℕ) : ℤ) := by
    dsimp only [t23]; exact evalIntRV_rem_u32 htid_e (evalIntRV_const_local 32) (by omega) (by decide) (by decide)
  have ht73 : evalIntRV rv env M₀ t73 = some (((t % 32) * 4 : ℕ) : ℤ) := by
    dsimp only [t73]
    rw [evalIntRV_shl32 (bas := .b) (k := 2) ht23 (by decide), Option.some.injEq]
    exact_mod_cast Nat.mod_eq_of_lt (by omega : (t % 32) * 2 ^ 2 < 2 ^ 32)
  have hcx_e : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, loop183]
  have hit_e : evalIntRV rv env M₀ (.var (.iter 0)) = some (iter : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
      LoopSummary.bindOuters, loop183]
  have ht77 : evalIntRV rv env M₀ t77 = some (q.val : ℤ) :=
    evalIntRV_carriedCta (hRun.1 _ _ _ _ _) hcx_e (evalIntRV_const_local 0) hit_e hq_c
  have ht70 : evalIntRV rv env M₀ t70 = some (kv : ℤ) :=
    evalIntRV_carriedCta (hRun.1 _ _ _ _ _) hcx_e (evalIntRV_const_local 0) hit_e hkv_c
  have ht75 : evalIntRV rv env M₀ t75 = some (nb : ℤ) :=
    evalIntRV_carriedCta (hRun.1 _ _ _ _ _) hcx_e (evalIntRV_const_local 0) hit_e hnb_c
  set kIdx := woff + (t % 32) * 4 + kv
  have hkIdx_lt32 : kIdx < 2 ^ 32 := by dsimp [kIdx]; omega
  have ht74 : evalIntRV rv env M₀ t74 = some (kIdx : ℤ) := by
    dsimp only [t74]
    have ha := evalIntRV_add32 (bas := .s) ht18 ht73
    rw [evalIntRV_add32 (bas := .s) ha ht70, Option.some.injEq, int_add_mod_left]
    have h1 : (woff : ℤ) + (((t % 32) * 4 : ℕ) : ℤ) + (kv : ℤ) = (kIdx : ℤ) := by dsimp [kIdx]
    rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hkIdx_lt32)
  have ht101 : evalIntRV rv env M₀ t101 = some (kIdx : ℤ) := by
    dsimp only [t101]
    have ha := evalIntRV_add32 (bas := .s) ht19 ht73
    rw [evalIntRV_add32 (bas := .s) ha ht70, Option.some.injEq, int_add_mod_left]
    have h1 : (woff : ℤ) + (((t % 32) * 4 : ℕ) : ℤ) + (kv : ℤ) = (kIdx : ℤ) := by dsimp [kIdx]
    rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hkIdx_lt32)
  have hkIdx_lt_MB : kIdx < sz.MB := by
    have hel := hgd_elim env hgd
    cases useT19
    · simp only [Bool.false_eq_true, ↓reduceIte] at hel
      have hnot := evalIntRV_eq_one_of_holds (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim hel.1).2).2
      rw [evalIntRV_pnot (evalIntRV_setp_u32 (c := .ge) ht74 ht75), Option.some.injEq] at hnot
      simp only [Cmp.eval, decide_eq_true_eq] at hnot
      have hlt : kIdx < nb := by split_ifs at hnot <;> omega
      omega
    · simp only [↓reduceIte] at hel
      have hnot := evalIntRV_eq_one_of_holds (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim hel.1).2).2
      rw [evalIntRV_pnot (evalIntRV_setp_u32 (c := .ge) ht101 ht75), Option.some.injEq] at hnot
      simp only [Cmp.eval, decide_eq_true_eq] at hnot
      have hlt : kIdx < nb := by split_ifs at hnot <;> omega
      omega
  have hp8_e : evalIntRV rv env M₀ (.var (.param 8 .w32)) = some (pU32 L 8 : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
      LoopSummary.bindOuters, threadEnv, loop183, F.hload_8]
  have hp32_e : evalIntRV rv env M₀ (.var (.param 32 .w64)) = some (pBase L 32 : ℤ) := by
    simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
      LoopSummary.bindOuters, threadEnv, loop183, F.hload_32]
  have hq_str_lt : q.val * pU32 L 8 + kIdx < 2 ^ 62 := by
    have hmul : q.val * pU32 L 8 ≤ sz.B * pU32 L 8 := Nat.mul_le_mul_right _ (by have := q.isLt; omega)
    omega
  have ht78 : evalIntRV rv env M₀ t78 = some ((q.val * pU32 L 8 : ℕ) : ℤ) := by
    dsimp only [t78]
    have h1 := evalIntRV_cvtData_u32_u64 ht77 (by have := q.isLt; omega)
    have h2 := evalIntRV_cvt_u32_u64 hp8_e F.hbtStr_lt
    rw [evalIntRV_mulLo64 (bas := .s) h1 h2, Option.some.injEq]
    have heq : (q.val : ℤ) * (pU32 L 8 : ℤ) = ((q.val * pU32 L 8 : ℕ) : ℤ) := by push_cast; rfl
    rw [heq]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show q.val * pU32 L 8 < 2 ^ 64 by omega))
  have ht81 : evalIntRV rv env M₀ t81 = some (q.val : ℤ) := evalIntRV_cvt_u32_u64 ht77 (by have := q.isLt; omega)
  have ht82 : evalIntRV rv env M₀ t82 = some (((t % 32) * 4 : ℕ) : ℤ) := by
    dsimp only [t82]
    have hcv := evalIntRV_cvt_u32_u64 ht23 (by omega)
    rw [evalIntRV_mulLo64 (bas := .s) hcv (evalIntRV_const_local 4), Option.some.injEq]
    have h1 : ((t % 32 : ℕ) : ℤ) * 4 = (((t % 32) * 4 : ℕ) : ℤ) := by push_cast; rfl
    rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show (t % 32) * 4 < 2 ^ 64 by omega))
  have ht83 : evalIntRV rv env M₀ t83 = some (kv : ℤ) := evalIntRV_cvt_u32_u64 ht70 (by omega)
  have ht84 : evalIntRV rv env M₀ t84 = some (kIdx : ℤ) := by
    dsimp only [t84]
    have h1 := evalIntRV_add64 (bas := .s) ht82 (evalIntRV_cvt_u32_u64 ht18 (by omega))
    rw [evalIntRV_add64 (bas := .s) h1 ht83, Option.some.injEq, int_add_mod_left]
    have heq : (((t % 32) * 4 : ℕ) : ℤ) + (woff : ℤ) + (kv : ℤ) = (kIdx : ℤ) := by dsimp [kIdx]; push_cast; ring
    rw [heq]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show kIdx < 2 ^ 64 by omega))
  have ht105 : evalIntRV rv env M₀ t105 = some (kIdx : ℤ) := by
    dsimp only [t105]
    have h1 := evalIntRV_add64 (bas := .s) ht82 ht83
    have ht29 : evalIntRV rv env M₀ t29 = some (woff : ℤ) := evalIntRV_cvt_u32_u64 ht19 (by omega)
    rw [evalIntRV_add64 (bas := .s) h1 ht29, Option.some.injEq, int_add_mod_left]
    have heq : (((t % 32) * 4 : ℕ) : ℤ) + (kv : ℤ) + (woff : ℤ) = (kIdx : ℤ) := by dsimp [kIdx]; push_cast; ring
    rw [heq]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show kIdx < 2 ^ 64 by omega))
  have ht80 : evalIntRV rv env M₀ t80 = some (((pBase L 32 : ℤ) + ((q.val : ℤ) * (pU32 L 8 : ℤ) + (kIdx : ℤ)) * 4) % 2 ^ 64) := by
    dsimp only [t80, t79]
    have ha := evalIntRV_add64 (bas := .s) ht78 (evalIntRV_cvtData_u32_u64 ht74 hkIdx_lt32)
    have hsh := evalIntRV_shl64 (bas := .b) (k := 2) (ck := 2) ha (by decide)
    rw [evalIntRV_add64 (bas := .s) hp32_e hsh, Option.some.injEq]
    simp only [int_add_mod_left, int_add_mod_right, int_mul_mod_left, int_mul_mod_right]
    congr 1
  have ht104 : evalIntRV rv env M₀ t104 = some (((pBase L 32 : ℤ) + ((q.val : ℤ) * (pU32 L 8 : ℤ) + (kIdx : ℤ)) * 4) % 2 ^ 64) := by
    dsimp only [t104, t103]
    have ha := evalIntRV_add64 (bas := .s) ht78 (evalIntRV_cvtData_u32_u64 ht101 hkIdx_lt32)
    have hsh := evalIntRV_shl64 (bas := .b) (k := 2) (ck := 2) ha (by decide)
    rw [evalIntRV_add64 (bas := .s) hp32_e hsh, Option.some.injEq]
    simp only [int_add_mod_left, int_add_mod_right, int_mul_mod_left, int_mul_mod_right]
    congr 1
  have hint8 := F.hint_8
  have hint32 := F.hint_32
  have hq_lt : q.val < sz.B := q.isLt
  dsimp only [memSpec, MemSpec.of, sm90_fp8_paged_mqa_logits_spec] at hlay
  dsimp only [memSpec, MemSpec.of] at sz s i
  rcases sz with ⟨B, Nn, H, D, NP, BS, MB, L_s, S_s, SPLIT⟩
  dsimp only [Sizes.B, Sizes.MB] at hq_lt hkIdx_lt_MB hlay
  cases hlay
  have haddr_ev : evalIntRV rv env M₀ (if useT19 then t104 else t80) =
      some (((pBase L 32 : ℤ) + ((q.val : ℤ) * (pU32 L 8 : ℤ) + (kIdx : ℤ)) * 4) % 2 ^ 64) := by
    cases useT19 <;> simpa using (by assumption)
  have hidx_ev : evalIntRV rv env M₀ (if useT19 then t105 else t84) = some (kIdx : ℤ) := by
    cases useT19 <;> simpa using (by assumption)
  refine ⟨_, rfl, [(q.val : ℤ), (kIdx : ℤ)], by simp [ViewElem.indicesAtRV, ht81, hidx_ev], _, haddr_ev, by decide, ?_⟩
  intro j hj; have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
  simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of, Spec.Shape.InShape]
  refine ⟨Or.inr ⟨⟨by omega, show (q.val : ℤ) < B by omega⟩, ⟨by omega, show (kIdx : ℤ) < MB by omega⟩, trivial⟩, ?_⟩
  intro e he; rcases e with ⟨eb, ek, ⟨⟩⟩
  change [((eb : ℕ) : ℤ), ((ek : ℕ) : ℤ)] = _ at he
  simp only [List.cons.injEq, Nat.cast_inj, and_true] at he; obtain ⟨heb, hek⟩ := he
  refine ⟨(pBase L 32 : ℤ) + ((q.val : ℤ) * (pU32 L 8 : ℤ) + (kIdx : ℤ)) * 4, .int .w32 false, .w32,
    Or.inl ⟨_, rfl, ?_⟩, rfl, rfl, rfl, Or.inl trivial⟩
  dsimp only [memSpec, MemSpec.of]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, Width.bytes, Option.bind_some, hint8, hint32, heb, hek]

/-- TMA reads of `q` (`view 0`, `site 162` prologue & `site 232` loop `183`). -/
private theorem read_q_tma_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : (memSpec (𝕜 := 𝕜)).Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜}
    (F : PreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i) (hRun : SafePagedMqaRun L sz i rv)
    (inLoop : Bool) :
    summary.NestedBoxReadEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv
      (if inLoop then
        { site := 232, guard := SymTerm.app2 (.pbin .and) t141 (SymTerm.app2 (.pbin .and) t115 t143),
          addr := t144, bytes := 1, loop := some loop183, boxElems := some 8192,
          lift := .elems { view := 0, indices := [
            SymTerm.app2 (.ibin .div ⟨.s, .w64⟩) t146 (.const 64), SymTerm.const 0,
            SymTerm.app2 (.ibin .rem ⟨.s, .w64⟩) t146 (.const 64), t120] } 1, cells := [] }
      else
        { site := 162, guard := SymTerm.app2 (.pbin .and) t69 (SymTerm.app2 (.pbin .and) t115 t119),
          addr := t124, bytes := 1, loop := none, boxElems := some 8192,
          lift := .elems { view := 0, indices := [
            SymTerm.app2 (.ibin .div ⟨.s, .w64⟩) t127 (.const 64), SymTerm.const 0,
            SymTerm.app2 (.ibin .rem ⟨.s, .w64⟩) t127 (.const 64), t120] } 1, cells := [] }) := by
  unfold StructuralSummary.NestedBoxReadEventLandsRV
  cases inLoop <;> (
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro cid t hg
    have hcx_lt : cid.x < sz.S := F.hgx ▸ hg.1
    let sm : Fin sz.S := ⟨cid.x, hcx_lt⟩
    obtain ⟨mq, hmq, _, hmq_dims, _, hmq_base, sq, hsq, _, hsq_bd⟩ := F.hmq
    have hB64 : sz.B * 64 < 2 ^ 31 := hSafe.2.1
    have hL_lt : sz.L < 2 ^ 31 := hSafe.2.2.1
    have hsb := sched_bounds F hSafe sm)
  · -- Prologue `site 162`
    refine ⟨trivial, ?_⟩
    intro outers hout iter _ box hbox hgd layout hlay
    rcases outers with _ | _; swap; · cases hout
    dsimp only [InBox] at hbox
    set env := nestedIterBoxEnvRV L cid t none [] iter (some 8192) box
    have hsched := eval_sched_terms (rv := rv) (env := env) (s := sm) F hSafe
      (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, F.hload_48])
      (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, sm])
    obtain ⟨hq_lt_B, _, _⟩ := hsb.1
    have hbox_e : evalIntRV rv env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt]
    have ht113 : evalIntRV rv env M₀ t113 = some ((box % 128 : ℕ) : ℤ) :=
      evalIntRV_rem_u32 (vb := 128) hbox_e (evalIntRV_const_local 128) (by omega) (by decide) (by decide)
    have ht117 : evalIntRV rv env M₀ t117 = some ((box / 128 : ℕ) : ℤ) := by
      dsimp only [t117, t116]
      have hd := evalIntRV_div_u32 (vb := 128) hbox_e (evalIntRV_const_local 128) (by omega) (by decide) (by decide)
      rw [evalIntRV_rem_u32 (vb := 64) hd (evalIntRV_const_local 64) (by omega) (by decide) (by decide), Option.some.injEq]
      exact_mod_cast Nat.mod_eq_of_lt (by omega : box / 128 < 64)
    set q : ℕ := toNat0 (i.schedule_meta sm.castSucc 0)
    set row := q * 64 + box / 128
    have ht118 : evalIntRV rv env M₀ t118 = some (row : ℤ) := by
      dsimp only [t118]
      have hsh := evalIntRV_shl32 (bas := .b) (k := 6) (ck := 6) hsched.2.1 (by decide)
      rw [Nat.mod_eq_of_lt (by omega : q * 2 ^ 6 < 2 ^ 32)] at hsh
      rw [evalIntRV_add32 (bas := .s) hsh ht117, Option.some.injEq]
      have h1 : ((q * 2 ^ 6 : ℕ) : ℤ) + ((box / 128 : ℕ) : ℤ) = (row : ℤ) := by dsimp [row]
      rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show row < 2 ^ 32 by dsimp [row]; omega))
    have ht120 : evalIntRV rv env M₀ t120 = some ((box % 128 : ℕ) : ℤ) := evalIntRV_cvt_s32_u64 ht113 (by omega)
    have ht127 : evalIntRV rv env M₀ t127 = some (row : ℤ) := by
      dsimp only [t127, t125, t126]
      have h1 := evalIntRV_cvt_s32_u64 ht117 (by omega)
      have h2 := evalIntRV_cvt_s32_u64 hsched.2.1 (by omega)
      have hm := evalIntRV_mulLo64 (bas := .s) h2 (evalIntRV_const_local 64)
      rw [evalIntRV_add64 (bas := .s) h1 hm, Option.some.injEq, int_add_mod_right]
      have heq : ((box / 128 : ℕ) : ℤ) + (q : ℤ) * 64 = (row : ℤ) := by dsimp [row]; push_cast; ring
      rw [heq]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show row < 2 ^ 64 by dsimp [row]; omega))
    have hdiv64 : evalIntRV rv env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t127 (.const 64)) = some (q : ℤ) := by
      rw [evalIntRV_div_s64 (vb := 64) ht127 (evalIntRV_const_local 64) (by dsimp [row]; omega) (by decide) (by decide)]
      congr 1; exact_mod_cast (show row / 64 = q by dsimp [row]; omega)
    have hrem64 : evalIntRV rv env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t127 (.const 64)) = some ((box / 128 : ℕ) : ℤ) := by
      rw [evalIntRV_rem_s64 (vb := 64) ht127 (evalIntRV_const_local 64) (by dsimp [row]; omega) (by decide) (by decide)]
      congr 1; exact_mod_cast (show row % 64 = box / 128 by dsimp [row]; omega)
    have hbase_e : evalIntRV rv env M₀ (.var (.tmapBase 64)) = some (mq.base : ℤ) := by
      simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, threadEnv, hmq]
    have hstr_e : evalIntRV rv env M₀ (.var (.tmapStride 64 1)) = some (sq : ℤ) := by
      simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, threadEnv, hmq, hsq]
    have haddr : evalIntRV rv env M₀ t124 = some (((mq.base : ℤ) + ((row : ℤ) * (sq / 1 : ℕ) + (box % 128 : ℕ)) * 1) % 2 ^ 64) := by
      dsimp only [t124, t122, t121, t120, t123]
      exact eval_tma_2d_addr_rv (eb := 1) hbase_e hstr_e (by decide) (Nat.mod_one _) hsq_bd hmq_base (by omega) (by dsimp [row]; omega) ht113 ht118
    have hNn := F.hNn; have hH := F.hH; have hD := F.hD
    dsimp only [memSpec, MemSpec.of, sm90_fp8_paged_mqa_logits_spec] at hlay
    dsimp only [memSpec, MemSpec.of] at sz s i
    rcases sz with ⟨B, Nn, H, D, NP, BS, MB, L_s, S_s, SPLIT⟩
    dsimp only [Sizes.B, Sizes.Nn, Sizes.H, Sizes.D] at hNn hH hD hq_lt_B hlay
    subst hNn hH hD; cases hlay
    refine ⟨_, rfl, [(q : ℤ), 0, (box / 128 : ℕ), (box % 128 : ℕ)],
      by simp [ViewElem.indicesAtRV, hdiv64, hrem64, ht120, evalIntRV_const_local], _, haddr, by decide, ?_⟩
    intro j hj; have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of, Spec.Shape.InShape]
    refine ⟨Or.inr ⟨⟨by omega, show (q : ℤ) < B by omega⟩, ⟨by decide, show (0 : ℤ) < 1 by decide⟩,
      ⟨by omega, show ((box / 128 : ℕ) : ℤ) < 64 by omega⟩, ⟨by omega, show ((box % 128 : ℕ) : ℤ) < 128 by omega⟩, trivial⟩, ?_⟩
    intro e he; rcases e with ⟨eb, et, eh, ed, ⟨⟩⟩
    change [((eb : ℕ) : ℤ), ((et : ℕ) : ℤ), ((eh : ℕ) : ℤ), ((ed : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he; obtain ⟨heb, het, heh, hed⟩ := he
    refine ⟨(mq.base : ℤ) + (((q : ℤ) * 64 + ((box / 128 : ℕ) : ℤ)) * (sq / 1 : ℕ) + ((box % 128 : ℕ) : ℤ)) * 1,
      .float .e4m3fn, .w8, Or.inl ⟨_, rfl, ?_⟩, rfl, rfl, ?_, Or.inl trivial⟩
    · dsimp only [memSpec, MemSpec.of]
      have hstr_b : binding ((Layout.Expr.var "tensor_map_q.stride").get (Layout.Expr.lit 1)).toString =
          some (.tensorMap "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_8" 0 (.stride 0 1) (.int .w64 true)) := rfl
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some,
        FloatFormat.regWidth?, FloatFormat.e4m3fn, Width.bytes, Option.bind_some, hstr_b, hmq, hsq, heb, het, heh, hed]
    · congr 1
  · -- Loop 183 `site 232`
    refine ⟨⟨trivial, fun outers hout _ => by cases outers with | nil => rfl | cons _ _ => cases hout⟩, ?_⟩
    intro outers hout iter hit box hbox hgd layout hlay
    rcases outers with _ | _; swap; · cases hout
    dsimp only [InBox] at hbox
    obtain ⟨n183, hn183, _, hiter183⟩ := hRun.2.2.2 sm
    dsimp only [LoopSummary.InIterationRV, loop183] at hit
    obtain ⟨n, hn, hlt_n⟩ := hit
    have hn_eq : evalIntRV rv (LoopSummary.bindOuters (threadEnv L cid t) [] 0) M₀ (.var (.ctaTrips 183)) = some (n183 : ℤ) := by
      simp [evalIntRV, evalRunVal, withRunVal, LoopSummary.bindOuters, threadEnv, sm, hn183]
    rw [hn_eq, Option.some.injEq] at hn; subst hn
    obtain ⟨⟨q, hq_c⟩, _⟩ := hiter183 iter (by exact_mod_cast hlt_n)
    set env := nestedIterBoxEnvRV L cid t (some loop183) [] iter (some 8192) box
    have hsched := eval_sched_terms (rv := rv) (env := env) (s := sm) F hSafe
      (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, loop183, F.hload_48])
      (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, loop183, sm])
    have ht77 : evalIntRV rv env M₀ t77 = some (q.val : ℤ) :=
      evalIntRV_carriedCta (hRun.1 _ _ _ _ _)
        (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, loop183, sm])
        (evalIntRV_const_local 0)
        (by simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, loop183])
        hq_c
    have ht139 : evalIntRV rv env M₀ t139 = some ((q.val + 1 : ℕ) : ℤ) := by
      dsimp only [t139]; rw [evalIntRV_add32 (bas := .s) ht77 (evalIntRV_const_local 1), Option.some.injEq]
      have h1 : (q.val : ℤ) + 1 = ((q.val + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show q.val + 1 < 2 ^ 32 by have := q.isLt; omega))
    have hnot140 : HoldsInRV rv env M₀ (.app1 .pnot t140) := (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim hgd).1).2
    have hq1_lt : q.val + 1 < sz.B :=
      next_q_lt_of_not_done (eq := toNat0 (i.schedule_meta sm.succ 0)) (esp := toNat0 (i.schedule_meta sm.succ 1))
        (by have := q.isLt; omega) (by rcases hsb.2.1 with h | ⟨h, _⟩ <;> omega)
        (by have := hsb.2.2.1; omega) hsb.2.1 ht139 hsched.2.2.2.1 hsched.2.2.2.2.2.2.2.1 hnot140
    have hbox_e : evalIntRV rv env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt]
    have ht113 : evalIntRV rv env M₀ t113 = some ((box % 128 : ℕ) : ℤ) :=
      evalIntRV_rem_u32 (vb := 128) hbox_e (evalIntRV_const_local 128) (by omega) (by decide) (by decide)
    have ht117 : evalIntRV rv env M₀ t117 = some ((box / 128 : ℕ) : ℤ) := by
      dsimp only [t117, t116]
      have hd := evalIntRV_div_u32 (vb := 128) hbox_e (evalIntRV_const_local 128) (by omega) (by decide) (by decide)
      rw [evalIntRV_rem_u32 (vb := 64) hd (evalIntRV_const_local 64) (by omega) (by decide) (by decide), Option.some.injEq]
      exact_mod_cast Nat.mod_eq_of_lt (by omega : box / 128 < 64)
    set row := (q.val + 1) * 64 + box / 128
    have ht142 : evalIntRV rv env M₀ t142 = some (row : ℤ) := by
      dsimp only [t142]
      have hsh := evalIntRV_shl32 (bas := .b) (k := 6) (ck := 6) ht139 (by decide)
      rw [Nat.mod_eq_of_lt (by omega : (q.val + 1) * 2 ^ 6 < 2 ^ 32)] at hsh
      rw [evalIntRV_add32 (bas := .s) hsh ht117, Option.some.injEq]
      have h1 : (((q.val + 1) * 2 ^ 6 : ℕ) : ℤ) + ((box / 128 : ℕ) : ℤ) = (row : ℤ) := by dsimp [row]
      rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show row < 2 ^ 32 by dsimp [row]; omega))
    have ht120 : evalIntRV rv env M₀ t120 = some ((box % 128 : ℕ) : ℤ) := evalIntRV_cvt_s32_u64 ht113 (by omega)
    have ht146 : evalIntRV rv env M₀ t146 = some (row : ℤ) := by
      dsimp only [t146, t145, t125]
      have h1 := evalIntRV_cvt_s32_u64 ht77 (by have := q.isLt; omega)
      have hm := evalIntRV_mulLo64 (bas := .s) h1 (evalIntRV_const_local 64)
      have ha1 := evalIntRV_add64 (bas := .s) (evalIntRV_const_local 64) hm
      have h2 := evalIntRV_cvt_s32_u64 ht117 (by omega)
      rw [evalIntRV_add64 (bas := .s) ha1 h2, Option.some.injEq]
      simp only [int_add_mod_left, int_add_mod_right]
      have heq : (64 : ℤ) + (q.val : ℤ) * 64 + ((box / 128 : ℕ) : ℤ) = (row : ℤ) := by dsimp [row]; push_cast; ring
      rw [heq]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show row < 2 ^ 64 by dsimp [row]; omega))
    have hdiv64 : evalIntRV rv env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) t146 (.const 64)) = some ((q.val + 1 : ℕ) : ℤ) := by
      rw [evalIntRV_div_s64 (vb := 64) ht146 (evalIntRV_const_local 64) (by dsimp [row]; omega) (by decide) (by decide)]
      congr 1; exact_mod_cast (show row / 64 = q.val + 1 by dsimp [row]; omega)
    have hrem64 : evalIntRV rv env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t146 (.const 64)) = some ((box / 128 : ℕ) : ℤ) := by
      rw [evalIntRV_rem_s64 (vb := 64) ht146 (evalIntRV_const_local 64) (by dsimp [row]; omega) (by decide) (by decide)]
      congr 1; exact_mod_cast (show row % 64 = box / 128 by dsimp [row]; omega)
    have hbase_e : evalIntRV rv env M₀ (.var (.tmapBase 64)) = some (mq.base : ℤ) := by
      simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, threadEnv, loop183, hmq]
    have hstr_e : evalIntRV rv env M₀ (.var (.tmapStride 64 1)) = some (sq : ℤ) := by
      simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, threadEnv, loop183, hmq, hsq]
    have haddr : evalIntRV rv env M₀ t144 = some (((mq.base : ℤ) + ((row : ℤ) * (sq / 1 : ℕ) + (box % 128 : ℕ)) * 1) % 2 ^ 64) := by
      dsimp only [t144, t122, t121, t120, t123]
      exact eval_tma_2d_addr_rv (eb := 1) hbase_e hstr_e (by decide) (Nat.mod_one _) hsq_bd hmq_base (by omega) (by dsimp [row]; omega) ht113 ht142
    have hNn := F.hNn; have hH := F.hH; have hD := F.hD
    dsimp only [memSpec, MemSpec.of, sm90_fp8_paged_mqa_logits_spec] at hlay
    dsimp only [memSpec, MemSpec.of] at sz s i
    rcases sz with ⟨B, Nn, H, D, NP, BS, MB, L_s, S_s, SPLIT⟩
    dsimp only [Sizes.B, Sizes.Nn, Sizes.H, Sizes.D] at hNn hH hD hq1_lt hlay
    subst hNn hH hD; cases hlay
    refine ⟨_, rfl, [((q.val + 1 : ℕ) : ℤ), 0, (box / 128 : ℕ), (box % 128 : ℕ)],
      by simp [ViewElem.indicesAtRV, hdiv64, hrem64, ht120, evalIntRV_const_local], _, haddr, by decide, ?_⟩
    intro j hj; have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of, Spec.Shape.InShape]
    refine ⟨Or.inr ⟨⟨by omega, show ((q.val + 1 : ℕ) : ℤ) < B by omega⟩, ⟨by decide, show (0 : ℤ) < 1 by decide⟩,
      ⟨by omega, show ((box / 128 : ℕ) : ℤ) < 64 by omega⟩, ⟨by omega, show ((box % 128 : ℕ) : ℤ) < 128 by omega⟩, trivial⟩, ?_⟩
    intro e he; rcases e with ⟨eb, et, eh, ed, ⟨⟩⟩
    change [((eb : ℕ) : ℤ), ((et : ℕ) : ℤ), ((eh : ℕ) : ℤ), ((ed : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he; obtain ⟨heb, het, heh, hed⟩ := he
    refine ⟨(mq.base : ℤ) + ((((q.val + 1 : ℕ) : ℤ) * 64 + ((box / 128 : ℕ) : ℤ)) * (sq / 1 : ℕ) + ((box % 128 : ℕ) : ℤ)) * 1,
      .float .e4m3fn, .w8, Or.inl ⟨_, rfl, ?_⟩, rfl, rfl, ?_, Or.inl trivial⟩
    · dsimp only [memSpec, MemSpec.of]
      have hstr_b : binding ((Layout.Expr.var "tensor_map_q.stride").get (Layout.Expr.lit 1)).toString =
          some (.tensorMap "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_8" 0 (.stride 0 1) (.int .w64 true)) := rfl
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some,
        FloatFormat.regWidth?, FloatFormat.e4m3fn, Width.bytes, Option.bind_some, hstr_b, hmq, hsq, heb, het, heh, hed]
    · congr 1

/-- TMA reads of `weights` (`view 4`, `site 165` prologue & `site 236` loop `183`). -/
private theorem read_w_tma_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : (memSpec (𝕜 := 𝕜)).Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜}
    (F : PreFacts L M₀ sz i) (hSafe : SafePagedMqaLaunch L sz i) (hRun : SafePagedMqaRun L sz i rv)
    (inLoop : Bool) :
    summary.NestedBoxReadEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv
      (if inLoop then
        { site := 236, guard := SymTerm.app2 (.pbin .and) t141 (SymTerm.app2 (.pbin .and) t130 t148),
          addr := t149, bytes := 4, loop := some loop183, boxElems := some 64,
          lift := .elems { view := 4, indices := [
            SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) t145, SymTerm.const 0, t134] } 1, cells := [] }
      else
        { site := 165, guard := SymTerm.app2 (.pbin .and) t69 (SymTerm.app2 (.pbin .and) t130 t133),
          addr := t138, bytes := 4, loop := none, boxElems := some 64,
          lift := .elems { view := 4, indices := [t126, SymTerm.const 0, t134] } 1, cells := [] }) := by
  unfold StructuralSummary.NestedBoxReadEventLandsRV
  cases inLoop <;> (
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro cid t hg
    have hcx_lt : cid.x < sz.S := F.hgx ▸ hg.1
    let sm : Fin sz.S := ⟨cid.x, hcx_lt⟩
    obtain ⟨mw, hmw, _, hmw_dims, _, hmw_base, sw, hsw, hsw_16, hsw_lt⟩ := F.hmw
    have hB64 : sz.B * 64 < 2 ^ 31 := hSafe.2.1
    have hL_lt : sz.L < 2 ^ 31 := hSafe.2.2.1
    have hsb := sched_bounds F hSafe sm)
  · -- Prologue `site 165`
    refine ⟨trivial, ?_⟩
    intro outers hout iter _ box hbox hgd layout hlay
    rcases outers with _ | _; swap; · cases hout
    dsimp only [InBox] at hbox
    set env := nestedIterBoxEnvRV L cid t none [] iter (some 64) box
    have hsched := eval_sched_terms (rv := rv) (env := env) (s := sm) F hSafe
      (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, F.hload_48])
      (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, sm])
    obtain ⟨hsq_lt, _, _⟩ := hsb.1
    set q : ℕ := toNat0 (i.schedule_meta sm.castSucc 0)
    have hbox_e : evalIntRV rv env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt]
    have ht128 : evalIntRV rv env M₀ t128 = some (box : ℤ) := by
      dsimp only [t128]
      rw [evalIntRV_rem_u32 (vb := 64) hbox_e (evalIntRV_const_local 64) (by omega) (by decide) (by decide), Option.some.injEq]
      exact_mod_cast Nat.mod_eq_of_lt hbox
    have ht131 : evalIntRV rv env M₀ t131 = some 0 := by
      dsimp only [t131]
      have hd := evalIntRV_div_u32 (vb := 64) hbox_e (evalIntRV_const_local 64) (by omega) (by decide) (by decide)
      rw [evalIntRV_rem_u32 (vb := 1) hd (evalIntRV_const_local 1) (by omega) (by decide) (by decide), Option.some.injEq]
      exact_mod_cast Nat.mod_one _
    have ht132 : evalIntRV rv env M₀ t132 = some (q : ℤ) := by
      dsimp only [t132]
      rw [evalIntRV_add32 (bas := .s) hsched.2.1 ht131, Option.some.injEq]
      rw [add_zero]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show q < 2 ^ 32 by omega))
    have ht126 : evalIntRV rv env M₀ t126 = some (q : ℤ) := evalIntRV_cvt_s32_u64 hsched.2.1 (by omega)
    have ht134 : evalIntRV rv env M₀ t134 = some (box : ℤ) := evalIntRV_cvt_s32_u64 ht128 (by omega)
    have hbase_e : evalIntRV rv env M₀ (.var (.tmapBase 448)) = some (mw.base : ℤ) := by
      simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, threadEnv, hmw]
    have hstr_e : evalIntRV rv env M₀ (.var (.tmapStride 448 1)) = some (sw : ℤ) := by
      simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, threadEnv, hmw, hsw]
    have haddr : evalIntRV rv env M₀ t138 = some (((mw.base : ℤ) + ((q : ℤ) * (sw / 4 : ℕ) + (box : ℕ)) * 4) % 2 ^ 64) := by
      dsimp only [t138, t136, t135, t134, t137]
      exact eval_tma_2d_addr_rv (eb := 4) hbase_e hstr_e (by decide) (by omega) hsw_lt hmw_base (by omega) (by omega) ht128 ht132
    have hNn := F.hNn; have hH := F.hH
    dsimp only [memSpec, MemSpec.of, sm90_fp8_paged_mqa_logits_spec] at hlay
    dsimp only [memSpec, MemSpec.of] at sz s i
    rcases sz with ⟨B, Nn, H, D, NP, BS, MB, L_s, S_s, SPLIT⟩
    dsimp only [Sizes.B, Sizes.Nn, Sizes.H] at hNn hH hsq_lt hlay
    subst hNn hH; cases hlay
    refine ⟨_, rfl, [(q : ℤ), 0, (box : ℤ)],
      by simp [ViewElem.indicesAtRV, ht126, ht134, evalIntRV_const_local], _, haddr, by decide, ?_⟩
    intro j hj; have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of, Spec.Shape.InShape]
    refine ⟨Or.inr ⟨⟨by omega, show (q : ℤ) < B by omega⟩, ⟨by decide, show (0 : ℤ) < 1 by decide⟩, ⟨by omega, show (box : ℤ) < 64 by omega⟩, trivial⟩, ?_⟩
    intro e he; rcases e with ⟨eb, et, eh, ⟨⟩⟩
    change [((eb : ℕ) : ℤ), ((et : ℕ) : ℤ), ((eh : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he; obtain ⟨heb, het, heh⟩ := he
    refine ⟨(mw.base : ℤ) + ((q : ℤ) * (sw / 4 : ℕ) + (box : ℤ)) * 4, .float .fp32, .w32, Or.inl ⟨_, rfl, ?_⟩, rfl, rfl, rfl, Or.inl trivial⟩
    dsimp only [memSpec, MemSpec.of]
    have hstr_b : binding ((Layout.Expr.var "tensor_map_weights.stride").get (Layout.Expr.lit 1)).toString =
        some (.tensorMap "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_11" 0 (.stride 0 4) (.int .w64 true)) := rfl
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some,
      FloatFormat.regWidth?, FloatFormat.fp32, Width.bytes, Option.bind_some, hstr_b, hmw, hsw, heb, het, heh]
  · -- Loop 183 `site 236`
    refine ⟨⟨trivial, fun outers hout _ => by cases outers with | nil => rfl | cons _ _ => cases hout⟩, ?_⟩
    intro outers hout iter hit box hbox hgd layout hlay
    rcases outers with _ | _; swap; · cases hout
    dsimp only [InBox] at hbox
    obtain ⟨n183, hn183, _, hiter183⟩ := hRun.2.2.2 sm
    dsimp only [LoopSummary.InIterationRV, loop183] at hit
    obtain ⟨n, hn, hlt_n⟩ := hit
    have hn_eq : evalIntRV rv (LoopSummary.bindOuters (threadEnv L cid t) [] 0) M₀ (.var (.ctaTrips 183)) = some (n183 : ℤ) := by
      simp [evalIntRV, evalRunVal, withRunVal, LoopSummary.bindOuters, threadEnv, sm, hn183]
    rw [hn_eq, Option.some.injEq] at hn; subst hn
    obtain ⟨⟨q, hq_c⟩, _⟩ := hiter183 iter (by exact_mod_cast hlt_n)
    set env := nestedIterBoxEnvRV L cid t (some loop183) [] iter (some 64) box
    have hsched := eval_sched_terms (rv := rv) (env := env) (s := sm) F hSafe
      (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, loop183, F.hload_48])
      (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, loop183, sm])
    have ht77 : evalIntRV rv env M₀ t77 = some (q.val : ℤ) :=
      evalIntRV_carriedCta (hRun.1 _ _ _ _ _)
        (by simp [env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, threadEnv, loop183, sm])
        (evalIntRV_const_local 0)
        (by simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, loop183])
        hq_c
    have ht139 : evalIntRV rv env M₀ t139 = some ((q.val + 1 : ℕ) : ℤ) := by
      dsimp only [t139]; rw [evalIntRV_add32 (bas := .s) ht77 (evalIntRV_const_local 1), Option.some.injEq]
      have h1 : (q.val : ℤ) + 1 = ((q.val + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [h1]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show q.val + 1 < 2 ^ 32 by have := q.isLt; omega))
    have hnot140 : HoldsInRV rv env M₀ (.app1 .pnot t140) := (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim hgd).1).2
    have hq1_lt : q.val + 1 < sz.B :=
      next_q_lt_of_not_done (eq := toNat0 (i.schedule_meta sm.succ 0)) (esp := toNat0 (i.schedule_meta sm.succ 1))
        (by have := q.isLt; omega) (by rcases hsb.2.1 with h | ⟨h, _⟩ <;> omega)
        (by have := hsb.2.2.1; omega) hsb.2.1 ht139 hsched.2.2.2.1 hsched.2.2.2.2.2.2.2.1 hnot140
    have hbox_e : evalIntRV rv env M₀ (.var .boxElem) = some (box : ℤ) := by
      simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt]
    have ht128 : evalIntRV rv env M₀ t128 = some (box : ℤ) := by
      dsimp only [t128]
      rw [evalIntRV_rem_u32 (vb := 64) hbox_e (evalIntRV_const_local 64) (by omega) (by decide) (by decide), Option.some.injEq]
      exact_mod_cast Nat.mod_eq_of_lt hbox
    have ht131 : evalIntRV rv env M₀ t131 = some 0 := by
      dsimp only [t131]
      have hd := evalIntRV_div_u32 (vb := 64) hbox_e (evalIntRV_const_local 64) (by omega) (by decide) (by decide)
      rw [evalIntRV_rem_u32 (vb := 1) hd (evalIntRV_const_local 1) (by omega) (by decide) (by decide), Option.some.injEq]
      exact_mod_cast Nat.mod_one _
    have ht147 : evalIntRV rv env M₀ t147 = some ((q.val + 1 : ℕ) : ℤ) := by
      dsimp only [t147]
      rw [evalIntRV_add32 (bas := .s) ht139 ht131, Option.some.injEq]
      rw [add_zero]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show q.val + 1 < 2 ^ 32 by omega))
    have ht145_1 : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) t145) = some ((q.val + 1 : ℕ) : ℤ) := by
      dsimp only [t145]
      have h1 := evalIntRV_cvt_s32_u64 ht77 (by have := q.isLt; omega)
      rw [evalIntRV_add64 (bas := .s) (evalIntRV_const_local 1) h1, Option.some.injEq]
      have heq : (1 : ℤ) + (q.val : ℤ) = ((q.val + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [heq]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (show q.val + 1 < 2 ^ 64 by omega))
    have ht134 : evalIntRV rv env M₀ t134 = some (box : ℤ) := evalIntRV_cvt_s32_u64 ht128 (by omega)
    have hbase_e : evalIntRV rv env M₀ (.var (.tmapBase 448)) = some (mw.base : ℤ) := by
      simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, threadEnv, loop183, hmw]
    have hstr_e : evalIntRV rv env M₀ (.var (.tmapStride 448 1)) = some (sw : ℤ) := by
      simp [evalIntRV, evalRunVal, withRunVal, env, nestedIterBoxEnvRV, boxEnvAt, LoopSummary.envAt,
        LoopSummary.bindOuters, threadEnv, loop183, hmw, hsw]
    have haddr : evalIntRV rv env M₀ t149 = some (((mw.base : ℤ) + (((q.val + 1 : ℕ) : ℤ) * (sw / 4 : ℕ) + (box : ℕ)) * 4) % 2 ^ 64) := by
      dsimp only [t149, t136, t135, t134, t137]
      exact eval_tma_2d_addr_rv (eb := 4) hbase_e hstr_e (by decide) (by omega) hsw_lt hmw_base (by omega) (by omega) ht128 ht147
    have hNn := F.hNn; have hH := F.hH
    dsimp only [memSpec, MemSpec.of, sm90_fp8_paged_mqa_logits_spec] at hlay
    dsimp only [memSpec, MemSpec.of] at sz s i
    rcases sz with ⟨B, Nn, H, D, NP, BS, MB, L_s, S_s, SPLIT⟩
    dsimp only [Sizes.B, Sizes.Nn, Sizes.H] at hNn hH hq1_lt hlay
    subst hNn hH; cases hlay
    refine ⟨_, rfl, [((q.val + 1 : ℕ) : ℤ), 0, (box : ℤ)],
      by simp [ViewElem.indicesAtRV, ht145_1, ht134, evalIntRV_const_local], _, haddr, by decide, ?_⟩
    intro j hj; have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
    simp only [bumpLast, add_zero, Nat.cast_zero, zero_mul, sub_zero, Spec.TensorLayout.of, Spec.Shape.InShape]
    refine ⟨Or.inr ⟨⟨by omega, show ((q.val + 1 : ℕ) : ℤ) < B by omega⟩, ⟨by decide, show (0 : ℤ) < 1 by decide⟩, ⟨by omega, show (box : ℤ) < 64 by omega⟩, trivial⟩, ?_⟩
    intro e he; rcases e with ⟨eb, et, eh, ⟨⟩⟩
    change [((eb : ℕ) : ℤ), ((et : ℕ) : ℤ), ((eh : ℕ) : ℤ)] = _ at he
    simp only [List.cons.injEq, Nat.cast_inj, and_true] at he; obtain ⟨heb, het, heh⟩ := he
    refine ⟨(mw.base : ℤ) + (((q.val + 1 : ℕ) : ℤ) * (sw / 4 : ℕ) + (box : ℤ)) * 4, .float .fp32, .w32, Or.inl ⟨_, rfl, ?_⟩, rfl, rfl, rfl, Or.inl trivial⟩
    dsimp only [memSpec, MemSpec.of]
    have hstr_b : binding ((Layout.Expr.var "tensor_map_weights.stride").get (Layout.Expr.lit 1)).toString =
        some (.tensorMap "_ZN9deep_gemm25sm90_fp8_paged_mqa_logitsILj1ELj64ELj128ELj64ELb0ELb0ELj3ELj3ELj256ELj128ELj512EfEEvjjjPKjPT10_S2_S2_S2_14CUtensorMap_stS5_S5_S5__param_11" 0 (.stride 0 4) (.int .w64 true)) := rfl
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.withBox, Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some,
      FloatFormat.regWidth?, FloatFormat.fp32, Width.bytes, Option.bind_some, hstr_b, hmw, hsw, heb, het, heh]

theorem read_events_land_under :
    ∀ L M₀ sz s i rv, SafePagedMqaLaunch L sz i → SafePagedMqaRun L sz i rv →
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
      (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfiesRV L M₀ rv → ∀ r ∈ summary.reads, summary.NestedBoxReadEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv r := by
  intro L M₀ sz s i rv hSafe hRun hL hT hM hSp hpre _ r hr
  have F := extract_pre_facts hL hT hM hSp hpre
  dsimp only [summary] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- Math warps (4 × 6 reads: 0..23)
  · exact read_sched_lands F hSafe 100 t13 0
  · exact read_sched_lands F hSafe 100 t13 1
  · exact read_sched_lands F hSafe 101 t13 2
  · exact read_sched_lands F hSafe 101 t13 3
  · exact read_ctx_init_lands F hSafe t13
  · exact read_ctx_loop343_lands F hSafe hRun
  · exact read_sched_lands F hSafe 100 t13 0
  · exact read_sched_lands F hSafe 100 t13 1
  · exact read_sched_lands F hSafe 101 t13 2
  · exact read_sched_lands F hSafe 101 t13 3
  · exact read_ctx_init_lands F hSafe t13
  · exact read_ctx_loop343_lands F hSafe hRun
  · exact read_sched_lands F hSafe 100 t13 0
  · exact read_sched_lands F hSafe 100 t13 1
  · exact read_sched_lands F hSafe 101 t13 2
  · exact read_sched_lands F hSafe 101 t13 3
  · exact read_ctx_init_lands F hSafe t13
  · exact read_ctx_loop343_lands F hSafe hRun
  · exact read_sched_lands F hSafe 100 t13 0
  · exact read_sched_lands F hSafe 100 t13 1
  · exact read_sched_lands F hSafe 101 t13 2
  · exact read_sched_lands F hSafe 101 t13 3
  · exact read_ctx_init_lands F hSafe t13
  · exact read_ctx_loop343_lands F hSafe hRun
  -- TMA warp group 1 (`t60`, reads 24..32)
  · exact read_sched_lands F hSafe 100 t60 0
  · exact read_sched_lands F hSafe 100 t60 1
  · exact read_sched_lands F hSafe 101 t60 2
  · exact read_sched_lands F hSafe 101 t60 3
  · exact read_ctx_init_lands F hSafe t60
  · exact read_ctx_next_init_lands F hSafe _ (fun _ h => Or.inl (holdsInRV_pbin_and_elim h).1)
  · exact read_ctx_next_init_lands F hSafe _ (fun _ h => Or.inr (holdsInRV_pbin_and_elim h).1)
  · exact read_bt_lands F hSafe hRun false _ (fun _ h => ⟨(holdsInRV_pbin_and_elim h).1, (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim h).2).1⟩)
  · exact read_ctx_loop183_lands F hSafe hRun _ (fun _ h => (holdsInRV_pbin_and_elim h).1)
  -- TMA warp group 2 (`t95`, reads 33..41)
  · exact read_sched_lands F hSafe 100 t95 0
  · exact read_sched_lands F hSafe 100 t95 1
  · exact read_sched_lands F hSafe 101 t95 2
  · exact read_sched_lands F hSafe 101 t95 3
  · exact read_ctx_init_lands F hSafe t95
  · exact read_ctx_next_init_lands F hSafe _ (fun _ h => Or.inl (holdsInRV_pbin_and_elim h).1)
  · exact read_ctx_next_init_lands F hSafe _ (fun _ h => Or.inr (holdsInRV_pbin_and_elim h).1)
  · exact read_bt_lands F hSafe hRun false _ (fun _ h => ⟨(holdsInRV_pbin_and_elim h).1, (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim h).2).1⟩)
  · exact read_ctx_loop183_lands F hSafe hRun _ (fun _ h => (holdsInRV_pbin_and_elim h).1)
  -- TMA warp group 3 (`t100`, reads 42..50)
  · exact read_sched_lands F hSafe 100 t100 0
  · exact read_sched_lands F hSafe 100 t100 1
  · exact read_sched_lands F hSafe 101 t100 2
  · exact read_sched_lands F hSafe 101 t100 3
  · exact read_ctx_init_lands F hSafe t100
  · exact read_ctx_next_init_lands F hSafe _ (fun _ h => Or.inl (holdsInRV_pbin_and_elim h).1)
  · exact read_ctx_next_init_lands F hSafe _ (fun _ h => Or.inr (holdsInRV_pbin_and_elim h).1)
  · exact read_bt_lands F hSafe hRun true _ (fun _ h => ⟨(holdsInRV_pbin_and_elim h).1, (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim h).2).1).1⟩)
  · exact read_ctx_loop183_lands F hSafe hRun _ (fun _ h => (holdsInRV_pbin_and_elim h).1)
  -- TMA warp group 4 (`t106`, reads 51..59)
  · exact read_sched_lands F hSafe 100 t106 0
  · exact read_sched_lands F hSafe 100 t106 1
  · exact read_sched_lands F hSafe 101 t106 2
  · exact read_sched_lands F hSafe 101 t106 3
  · exact read_ctx_init_lands F hSafe t106
  · exact read_ctx_next_init_lands F hSafe t107 (fun _ h => Or.inl (holdsInRV_pbin_and_elim h).1)
  · exact read_ctx_next_init_lands F hSafe t108 (fun _ h => Or.inr (holdsInRV_pbin_and_elim h).1)
  · exact read_bt_lands F hSafe hRun true t109 (fun _ h => ⟨(holdsInRV_pbin_and_elim h).1, (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim h).2).1).1⟩)
  · exact read_ctx_loop183_lands F hSafe hRun t110 (fun _ h => (holdsInRV_pbin_and_elim h).1)
  -- TMA warp group 5 (`t111`, reads 60..68)
  · exact read_sched_lands F hSafe 100 t111 0
  · exact read_sched_lands F hSafe 100 t111 1
  · exact read_sched_lands F hSafe 101 t111 2
  · exact read_sched_lands F hSafe 101 t111 3
  · exact read_ctx_init_lands F hSafe t111
  · exact read_ctx_next_init_lands F hSafe _ (fun _ h => Or.inl (holdsInRV_pbin_and_elim h).1)
  · exact read_ctx_next_init_lands F hSafe _ (fun _ h => Or.inr (holdsInRV_pbin_and_elim h).1)
  · exact read_bt_lands F hSafe hRun true _ (fun _ h => ⟨(holdsInRV_pbin_and_elim h).1, (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim h).2).1).1⟩)
  · exact read_ctx_loop183_lands F hSafe hRun _ (fun _ h => (holdsInRV_pbin_and_elim h).1)
  -- TMA warp group 6 (`t106`, reads 69..77)
  · exact read_sched_lands F hSafe 100 t106 0
  · exact read_sched_lands F hSafe 100 t106 1
  · exact read_sched_lands F hSafe 101 t106 2
  · exact read_sched_lands F hSafe 101 t106 3
  · exact read_ctx_init_lands F hSafe t106
  · exact read_ctx_next_init_lands F hSafe t107 (fun _ h => Or.inl (holdsInRV_pbin_and_elim h).1)
  · exact read_ctx_next_init_lands F hSafe t108 (fun _ h => Or.inr (holdsInRV_pbin_and_elim h).1)
  · exact read_bt_lands F hSafe hRun true t109 (fun _ h => ⟨(holdsInRV_pbin_and_elim h).1, (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim h).2).1).1⟩)
  · exact read_ctx_loop183_lands F hSafe hRun t110 (fun _ h => (holdsInRV_pbin_and_elim h).1)
  -- TMA warp group 7 (`t112`, reads 78..86)
  · exact read_sched_lands F hSafe 100 t112 0
  · exact read_sched_lands F hSafe 100 t112 1
  · exact read_sched_lands F hSafe 101 t112 2
  · exact read_sched_lands F hSafe 101 t112 3
  · exact read_ctx_init_lands F hSafe t112
  · exact read_ctx_next_init_lands F hSafe _ (fun _ h => Or.inl (holdsInRV_pbin_and_elim h).1)
  · exact read_ctx_next_init_lands F hSafe _ (fun _ h => Or.inr (holdsInRV_pbin_and_elim h).1)
  · exact read_bt_lands F hSafe hRun true _ (fun _ h => ⟨(holdsInRV_pbin_and_elim h).1, (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim h).2).1).1⟩)
  · exact read_ctx_loop183_lands F hSafe hRun _ (fun _ h => (holdsInRV_pbin_and_elim h).1)
  -- TMA warp group 8 (`t106`, reads 87..95)
  · exact read_sched_lands F hSafe 100 t106 0
  · exact read_sched_lands F hSafe 100 t106 1
  · exact read_sched_lands F hSafe 101 t106 2
  · exact read_sched_lands F hSafe 101 t106 3
  · exact read_ctx_init_lands F hSafe t106
  · exact read_ctx_next_init_lands F hSafe t107 (fun _ h => Or.inl (holdsInRV_pbin_and_elim h).1)
  · exact read_ctx_next_init_lands F hSafe t108 (fun _ h => Or.inr (holdsInRV_pbin_and_elim h).1)
  · exact read_bt_lands F hSafe hRun true t109 (fun _ h => ⟨(holdsInRV_pbin_and_elim h).1, (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim h).2).1).1⟩)
  · exact read_ctx_loop183_lands F hSafe hRun t110 (fun _ h => (holdsInRV_pbin_and_elim h).1)
  -- 4 TMA `q` and `weights` reads (reads 96..99)
  · exact read_q_tma_lands F hSafe hRun false
  · exact read_w_tma_lands F hSafe hRun false
  · exact read_q_tma_lands F hSafe hRun true
  · exact read_w_tma_lands F hSafe hRun true
  -- 8 compound-view `kv_cache` / `kv_scales` TMA reads (`lift := .memory`, reads 100..107)
  all_goals exact trivial

/-! ## 7. Full Structural Bundle & Axiom Audit -/

/-- Complete faithful Structural Correctness Bundle for partial-write `sm90_fp8_paged_mqa_logits`
(`0fe5864333`) under `SafePagedMqaLaunch` (excluding the verified all-zero `context_lens` OOB bug)
and `SafePagedMqaRun` (`SM90PagedMQALogitsScheduler` `RunVal` contract). -/
structure PagedMqaStructuralBundle : Prop where
  view_forms : HasViewFormsOfLayout (memSpec (𝕜 := 𝕜))
  output_places : ∀ L M₀ M₁ sz s i rv, SafePagedMqaLaunch L sz i → SafePagedMqaRun L sz i rv →
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
    (memSpec (𝕜 := 𝕜)).pre L M₀ →
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
    summary.CutValSatisfiesRV L M₀ rv → summary.NestedBoxWritesPlacedRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv →
    CellsReadInMemory ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L M₀ →
    summary.NestedBoxPreservesUnwrittenRV L M₀ M₁ rv →
    ∀ layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
      ∀ idx : view.shape.Index,
        eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₁ (view.var[idx] + f_layout[idx]) =
          eval (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L M₀ (view.var[idx] + f_layout[idx])
  cuts_hold : ∀ L M₀ sz s i rv, SafePagedMqaLaunch L sz i → SafePagedMqaRun L sz i rv →
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
    (memSpec (𝕜 := 𝕜)).pre L M₀ →
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
    summary.CutValSatisfiesRV L M₀ rv → ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAtRV L M₀ rv cl
  writes_land : ∀ L M₀ sz s i rv, SafePagedMqaLaunch L sz i → SafePagedMqaRun L sz i rv →
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
    (memSpec (𝕜 := 𝕜)).pre L M₀ →
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
    summary.CutValSatisfiesRV L M₀ rv → ∀ w ∈ summary.writes, summary.NestedBoxWriteEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv w
  one_writer : ∀ L M₀ sz s i rv, SafePagedMqaLaunch L sz i → SafePagedMqaRun L sz i rv →
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
    (memSpec (𝕜 := 𝕜)).pre L M₀ →
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
    summary.CutValSatisfiesRV L M₀ rv → summary.NestedBoxWritesPlacedRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv →
    ∀ w₁ ∈ summary.writes, summary.NestedBoxOneWriterWithRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv w₁
  read_events_land : ∀ L M₀ sz s i rv, SafePagedMqaLaunch L sz i → SafePagedMqaRun L sz i rv →
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
    (memSpec (𝕜 := 𝕜)).pre L M₀ →
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
    summary.CutValSatisfiesRV L M₀ rv → ∀ r ∈ summary.reads, summary.NestedBoxReadEventLandsRV (memSpec (𝕜 := 𝕜)) L M₀ sz s i rv r
  active_elements_written : ∀ L M₀ sz s i rv, SafePagedMqaLaunch L sz i → SafePagedMqaRun L sz i rv →
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
    (memSpec (𝕜 := 𝕜)).pre L M₀ →
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
    ∀ (b : Fin sz.B) (p : Fin sz.L), ActivePagedElem i b p →
      let idx : List ℤ := [(b.val : ℤ), 0, (p.val : ℤ)]
      ∃ w ∈ summary.writes, w.elem.view = 0 ∧ ∃ cid t outers iter box,
        InGrid L summary.ntid cid t ∧
        LoopSummary.InOuterLoopsRV rv w.loop (threadEnv L cid t) M₀ outers ∧
        LoopSummary.InIterationRV rv w.loop (LoopSummary.bindOuters (threadEnv L cid t) outers 0) M₀ iter ∧
        InBox w.boxElems box ∧
        HoldsInRV rv (nestedIterBoxEnvRV L cid t w.loop outers iter w.boxElems box) M₀ w.guard ∧
        runPos idx w.span < w.span ∧
        (w.elem.indicesAtRV rv (nestedIterBoxEnvRV L cid t w.loop outers iter w.boxElems box) M₀).map
          (bumpLast · (runPos idx w.span)) = some idx
  inactive_elements_unwritten : ∀ L M₀ sz s i rv, SafePagedMqaLaunch L sz i → SafePagedMqaRun L sz i rv →
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ →
    (memSpec (𝕜 := 𝕜)).pre L M₀ →
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
    ∀ (b : Fin sz.B) (p : Fin sz.L), ¬ ActivePagedElem i b p →
      ∀ w ∈ summary.writes, ∀ cid t outers iter box,
        ¬ w.NestedBoxOverlapsRV L M₀ summary.ntid rv cid t outers iter box
          (pBase L 24 + (b.val * sz.L + p.val) * 4) 4

theorem all_structural : PagedMqaStructuralBundle (𝕜 := 𝕜) where
  view_forms := view_forms
  output_places := output_places_under
  cuts_hold := cuts_hold
  writes_land := writes_land_under
  one_writer := one_writer_under
  read_events_land := read_events_land_under
  active_elements_written := fun _ _ _ _ _ _ hSafe hRun hL hT hM hSp hpre b p hact =>
    active_elements_written_under hSafe hRun hL hT hM hSp hpre b p hact
  inactive_elements_unwritten := fun _ _ _ _ _ _ hSafe hRun hL hT hM hSp hpre b p hinact =>
    inactive_elements_unwritten_under hSafe hRun hL hT hM hSp hpre b p hinact

end Main

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms cuts_hold
#print axioms output_places_under
#print axioms writes_land_under
#print axioms one_writer_under
#print axioms read_events_land_under
#print axioms active_elements_written_under
#print axioms inactive_elements_unwritten_under
#print axioms all_structural

end DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».Structural

