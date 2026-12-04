import Reconstruct.StructuralReplay
import Reconstruct.StructuralTactic
import Reconstruct.SummaryTactic
import CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel

/-!
# Shared `ProofCore`-Only Structural Proof Infrastructure for FA-3 `FlashAttnFwdCombine`

Zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`.
Provides:
1. `evalIntRV` / `evalRunVal` algebraic, bitwise (`IBin.xor`), truncating-division (`ZBin.tdiv`/`tmod`),
   `FastDivmod`, `Fn1.specElem`, and `FP.setp` (`!= -INFINITY`) lemmas.
2. Exact bit-swizzle & warp-shuffle lemmas for `sLSE` (`kBlockM = 16` and `kBlockM = 8`) and `max_valid_idx`.
3. Parameterized `NonVarlenCfg`, `PreFacts`, `launch_pre_facts`, `view_forms`, and spec view evaluators
   shared across all 27 non-varlen `FlashAttnFwdCombine` instantiations.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

namespace FA_3.FlashAttnFwdCombine.Common

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)

section CoreEval

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 1. `evalIntRV` / `evalRunVal` Evaluators -/

structure EnvAgrees (L : Launch 𝕜) (cid : Dim3) (t : Nat) (env : Var → Option (Val 𝕜)) : Prop where
  htid   : env .tid = some (.int t)
  hcx    : env (.sreg .ctaidX) = some (.int cid.x)
  hcy    : env (.sreg .ctaidY) = some (.int cid.y)
  hcz    : env (.sreg .ctaidZ) = some (.int cid.z)
  hparam : ∀ o w, env (.param o w) = MemRead.load L.param o w

theorem envAgrees_threadEnv (L : Launch 𝕜) (cid : Dim3) (t : Nat) :
    EnvAgrees L cid t (threadEnv L cid t) where
  htid := rfl; hcx := rfl; hcy := rfl; hcz := rfl; hparam _ _ := rfl

theorem envAgrees_envAt (L : Launch 𝕜) (cid : Dim3) (t : Nat)
    (l? : Option LoopSummary) (iter : Nat) :
    EnvAgrees L cid t (LoopSummary.envAt l? (threadEnv L cid t) iter) where
  htid := by cases l? <;> rfl
  hcx := by cases l? <;> rfl
  hcy := by cases l? <;> rfl
  hcz := by cases l? <;> rfl
  hparam _ _ := by cases l? <;> rfl

theorem evalIntRV_env_tid {rv : RunVal 𝕜} {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (he : EnvAgrees L cid t env) :
    evalIntRV rv env M₀ (.var .tid) = some t := by
  simp [evalIntRV, evalRunVal, withRunVal, he.htid]

theorem evalIntRV_env_ctaidX {rv : RunVal 𝕜} {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (he : EnvAgrees L cid t env) :
    evalIntRV rv env M₀ (.var (.sreg .ctaidX)) = some cid.x := by
  simp [evalIntRV, evalRunVal, withRunVal, he.hcx]

theorem evalIntRV_env_ctaidY {rv : RunVal 𝕜} {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (he : EnvAgrees L cid t env) :
    evalIntRV rv env M₀ (.var (.sreg .ctaidY)) = some cid.y := by
  simp [evalIntRV, evalRunVal, withRunVal, he.hcy]

theorem evalIntRV_env_ctaidZ {rv : RunVal 𝕜} {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (he : EnvAgrees L cid t env) :
    evalIntRV rv env M₀ (.var (.sreg .ctaidZ)) = some cid.z := by
  simp [evalIntRV, evalRunVal, withRunVal, he.hcz]

theorem evalIntRV_env_param {rv : RunVal 𝕜} {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (M₀ : Mem 𝕜)
    {o : Nat} {w : Width} {z : ℤ} (h : MemRead.load L.param o w = some (.int z)) :
    evalIntRV rv env M₀ (.var (.param o w)) = some z := by
  simp [evalIntRV, evalRunVal, withRunVal, he.hparam, h]

theorem evalIntRV_iter_envAt {rv : RunVal 𝕜} {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {M₀ : Mem 𝕜} {l : LoopSummary} {iter : Nat} :
    evalIntRV rv (LoopSummary.envAt (some l) (threadEnv L cid t) iter) M₀ (.var (.iter l.depth)) = some iter := by
  simp [evalIntRV, evalRunVal, withRunVal, LoopSummary.envAt]

theorem evalIntRV_outIndex {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {idx : List ℤ}
    {k : Nat} {z : ℤ} (hk : idx[k]? = some z) :
    evalIntRV rv (atIndices (launchEnv L) idx) M₀ (.var (.outIndex k)) = some z := by
  simp [evalIntRV, evalRunVal, withRunVal, atIndices, hk]

theorem evalIntRV_param_atIndices {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {idx : List ℤ}
    {o : Nat} {w : Width} {z : ℤ} (h : MemRead.load L.param o w = some (.int z)) :
    evalIntRV rv (atIndices (launchEnv L) idx) M₀ (.var (.param o w)) = some z := by
  simp [evalIntRV, evalRunVal, withRunVal, atIndices, launchEnv, threadEnv, h]

theorem toSigned_w32_mod (u : ℤ) : toSigned .w32 u % 2 ^ 32 = u % 2 ^ 32 := by
  simp only [toSigned, Width.bits]; split_ifs <;> omega

theorem toSigned_w64_mod (u : ℤ) : toSigned .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
  simp only [toSigned, Width.bits]; split_ifs <;> omega

theorem toSigned_w32_of_lt {z : ℤ} (h : z < 2 ^ 31) : toSigned .w32 z = z := by
  unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega

theorem toSigned_w32_of_ge {z : ℤ} (h : 2 ^ 31 ≤ z) : toSigned .w32 z = z - 2 ^ 32 := by
  unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega

theorem toSigned_w64_of_lt {z : ℤ} (h : z < 2 ^ 63) : toSigned .w64 z = z := by
  unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega

theorem toSigned_w64_ne_zero_of_ne_zero {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ 64) (hne : z ≠ 0) :
    toSigned .w64 z ≠ 0 := by
  unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega

theorem string_append_ne_of_take_ne {pref rest lit : String}
    (h : lit.toList.take pref.toList.length ≠ pref.toList) : pref ++ rest ≠ lit := by
  intro heq; apply h; subst heq
  rw [String.toList_append, List.take_left]

theorem list_lookup_none_of_all_ne {α : Type} {s : String} {xs : List (String × α)}
    (h : ∀ p ∈ xs, s ≠ p.1) : (List.lookup s xs).isSome = false := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    have hne : (s == hd.1) = false := beq_false_of_ne (h hd (List.Mem.head _))
    simp only [List.lookup, hne]
    exact ih (fun p hp => h p (List.Mem.tail _ hp))

theorem list_lookup_append_none {α : Type} (pref rest : String) (xs : List (String × α))
    (h : xs.all (fun p => p.1.toList.take pref.toList.length != pref.toList) = true) :
    (List.lookup (pref ++ rest) xs).isSome = false := by
  apply list_lookup_none_of_all_ne
  intro p hp
  have hne := List.all_eq_true.mp h p hp
  exact string_append_ne_of_take_ne (by simpa using hne)

theorem signedBits_w32_of_lt {z : ℤ} (h : z < 2 ^ 31) : signedBits .w32 z = z := by
  unfold signedBits; simp only [Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega

theorem signedBits_eq_of_nonneg {w : Width} {z n : ℤ}
    (hz0 : 0 ≤ z) (hzw : z < 2 ^ w.bits) (hn0 : 0 ≤ n) (heq : signedBits w z = n) :
    z < 2 ^ (w.bits - 1) ∧ z = n := by
  unfold signedBits at heq
  split_ifs at heq with h
  · exact ⟨h, heq⟩
  · omega

theorem signedBits_w64_exists (z : ℤ) : ∃ k : ℤ, z = signedBits .w64 z + k * 2 ^ 64 := by
  unfold signedBits; simp only [Width.bits, Nat.reduceSub, Int.reducePow]
  by_cases h : z < 9223372036854775808
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩

theorem mul_signedBits_w64_emod (a b : ℤ) :
    (a * b) % 2 ^ 64 = (b * signedBits .w64 a) % 2 ^ 64 := by
  obtain ⟨k, hk⟩ := signedBits_w64_exists a
  set sa := signedBits .w64 a
  refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨k * b, ?_⟩)
  rw [hk]; ring

/-! ### Arithmetic & Bitwise `evalIntRV` Rules -/

theorem evalIntRV_add32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y) :
    evalIntRV rv env M (.app2 (.ibin .add ⟨bas, .w32⟩) a b) = some ((x + y) % 2 ^ 32) := by
  rw [evalIntRV_ibin (op := .add) (t := ⟨bas, .w32⟩) ha hb rfl, Option.some.injEq]
  simp only [ITy.read, Width.bits]
  cases bas <;> simp only [reduceCtorEq, ↓reduceIte]
  rw [Int.add_emod, toSigned_w32_mod x, toSigned_w32_mod y, ← Int.add_emod]

theorem evalIntRV_add32_exact {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (h0 : 0 ≤ x + y) (h1 : x + y < 2 ^ 32) :
    evalIntRV rv env M (.app2 (.ibin .add ⟨bas, .w32⟩) a b) = some (x + y) := by
  rw [evalIntRV_add32 (bas := bas) ha hb, Int.emod_eq_of_lt h0 h1]

theorem evalIntRV_sub32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y) :
    evalIntRV rv env M (.app2 (.ibin .sub ⟨bas, .w32⟩) a b) = some ((x - y) % 2 ^ 32) := by
  rw [evalIntRV_ibin (op := .sub) (t := ⟨bas, .w32⟩) ha hb rfl, Option.some.injEq]
  simp only [ITy.read, Width.bits]
  cases bas <;> simp only [reduceCtorEq, ↓reduceIte]
  rw [Int.sub_emod, toSigned_w32_mod x, toSigned_w32_mod y, ← Int.sub_emod]

theorem evalIntRV_sub32_exact {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (h0 : 0 ≤ x - y) (h1 : x - y < 2 ^ 32) :
    evalIntRV rv env M (.app2 (.ibin .sub ⟨bas, .w32⟩) a b) = some (x - y) := by
  rw [evalIntRV_sub32 (bas := bas) ha hb, Int.emod_eq_of_lt h0 h1]

theorem evalIntRV_mulLo32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y) :
    evalIntRV rv env M (.app2 (.ibin .mulLo ⟨bas, .w32⟩) a b) = some ((x * y) % 2 ^ 32) := by
  rw [evalIntRV_ibin (op := .mulLo) (t := ⟨bas, .w32⟩) ha hb rfl, Option.some.injEq]
  simp only [ITy.read, Width.bits]
  cases bas <;> simp only [reduceCtorEq, ↓reduceIte]
  rw [Int.mul_emod, toSigned_w32_mod x, toSigned_w32_mod y, ← Int.mul_emod]

theorem evalIntRV_mulLo32_exact {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (h0 : 0 ≤ x * y) (h1 : x * y < 2 ^ 32) :
    evalIntRV rv env M (.app2 (.ibin .mulLo ⟨bas, .w32⟩) a b) = some (x * y) := by
  rw [evalIntRV_mulLo32 (bas := bas) ha hb, Int.emod_eq_of_lt h0 h1]

theorem evalIntRV_mulHi_u32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 32) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 32) :
    evalIntRV rv env M (.app2 (.ibin .mulHi ⟨.u, .w32⟩) a b) = some (x * y / 2 ^ 32) := by
  rw [evalIntRV_ibin (op := .mulHi) (t := ⟨.u, .w32⟩) ha hb rfl, Option.some.injEq]
  simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits]
  have h0 : 0 ≤ x * y / 2 ^ 32 := Int.ediv_nonneg (mul_nonneg hx0 hy0) (by norm_num)
  have h1 : x * y / 2 ^ 32 < 2 ^ 32 := Int.ediv_lt_of_lt_mul (by norm_num) (by nlinarith)
  exact Int.emod_eq_of_lt h0 h1

theorem evalIntRV_add64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y) :
    evalIntRV rv env M (.app2 (.ibin .add ⟨bas, .w64⟩) a b) = some ((x + y) % 2 ^ 64) := by
  rw [evalIntRV_ibin (op := .add) (t := ⟨bas, .w64⟩) ha hb rfl, Option.some.injEq]
  simp only [ITy.read, Width.bits]
  cases bas <;> simp only [reduceCtorEq, ↓reduceIte]
  rw [Int.add_emod, toSigned_w64_mod x, toSigned_w64_mod y, ← Int.add_emod]

theorem evalIntRV_add64_exact {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (h0 : 0 ≤ x + y) (h1 : x + y < 2 ^ 64) :
    evalIntRV rv env M (.app2 (.ibin .add ⟨bas, .w64⟩) a b) = some (x + y) := by
  rw [evalIntRV_add64 (bas := bas) ha hb, Int.emod_eq_of_lt h0 h1]

theorem emod_mul_right_mod (a b m : ℤ) : (a % m * b) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

theorem mul_emod_right_mod (a b m : ℤ) : (a * (b % m)) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

theorem holdsInRV_pnot_or_elim_right {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} (h : HoldsInRV rv env M (.app1 .pnot (.app2 (.pbin .or) a b)))
    (hb01 : ∀ v, evalRunVal rv env M b = some v → v = .int 0 ∨ v = .int 1) :
    HoldsInRV rv env M (.app1 .pnot b) := by
  unfold HoldsInRV at h ⊢
  simp only [evalRunVal] at h ⊢
  cases ha : evalRunVal rv env M a with
  | none =>
    rw [ha] at h
    cases hb : evalRunVal rv env M b with
    | none => simp [hb] at h
    | some vb =>
      rw [hb] at h
      rcases hb01 vb hb with rfl | rfl <;>
        simp [Fn1.evalVal, Fn1.isData, Fn1.eval] at h
  | some va =>
    rw [ha] at h
    cases va with
    | int x =>
      by_cases hx1 : x = 1
      · subst hx1; simp [Fn1.evalVal, Fn1.isData, Fn1.eval] at h
      · cases hb : evalRunVal rv env M b with
        | none => simp [hx1, hb] at h
        | some vb =>
          rw [hb] at h
          rcases hb01 vb hb with rfl | rfl
          · simp [Fn1.evalVal, Fn1.isData, Fn1.eval]
          · simp [hx1, Fn2.evalVal, Fn2.isData, Fn2.eval, Fn1.evalVal, Fn1.isData, Fn1.eval] at h
    | num _ _ | pair _ _ =>
      cases hb : evalRunVal rv env M b with
      | none => simp [hb] at h
      | some vb =>
        rw [hb] at h
        rcases hb01 vb hb with rfl | rfl
        · simp [Fn1.evalVal, Fn1.isData, Fn1.eval]
        · simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Scratch.thread,
            Scratch.regs, Scratch.r, RegFile.get, Thread.set, RegFile.set, Thread.next, upd,
            Fn1.evalVal, Fn1.isData, Fn1.eval] at h

theorem evalRunVal_pbin_or_01 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {v : Val 𝕜}
    (h : evalRunVal rv env M (.app2 (.pbin .or) a b) = some v) : v = .int 0 ∨ v = .int 1 := by
  simp only [evalRunVal] at h
  cases ha : evalRunVal rv env M a with
  | none =>
    rw [ha] at h
    cases hb : evalRunVal rv env M b with
    | none => simp [hb] at h
    | some vb =>
      rw [hb] at h
      cases vb with
      | int z =>
        by_cases hz : z = 1
        · subst hz; simp only [Option.some.injEq] at h; exact Or.inr h.symm
        · simp [hz] at h
      | num _ _ | pair _ _ => simp at h
  | some va =>
    rw [ha] at h
    cases va with
    | int x =>
      by_cases hx : x = 1
      · subst hx; simp only [Option.some.injEq] at h; exact Or.inr h.symm
      · cases hb : evalRunVal rv env M b with
        | none => simp [hx, hb] at h
        | some vb =>
          rw [hb] at h
          cases vb with
          | int z =>
            simp [hx, Fn2.evalVal, Fn2.isData, Fn2.eval] at h
            split_ifs at h <;> first | exact Or.inl h.symm | exact Or.inr h.symm
          | num _ _ | pair _ _ =>
            simp [hx, Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Scratch.thread,
              Scratch.regs, Scratch.r, RegFile.get, Thread.set, RegFile.set, Thread.next, upd] at h
            exact Or.inl h.symm
    | num _ _ | pair _ _ =>
      cases hb : evalRunVal rv env M b with
      | none => simp [hb] at h
      | some vb =>
        rw [hb] at h
        simp only [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Scratch.thread,
          Scratch.regs, Scratch.r, RegFile.get, Thread.set, RegFile.set, Thread.next, upd,
          Option.bind_some, Option.some.injEq] at h
        split_ifs at h <;> first | exact Or.inl h.symm | exact Or.inr h.symm

theorem evalIntRV_sub64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y) :
    evalIntRV rv env M (.app2 (.ibin .sub ⟨bas, .w64⟩) a b) = some ((x - y) % 2 ^ 64) := by
  rw [evalIntRV_ibin (op := .sub) (t := ⟨bas, .w64⟩) ha hb rfl, Option.some.injEq]
  simp only [ITy.read, Width.bits]
  cases bas <;> simp only [reduceCtorEq, ↓reduceIte]
  rw [Int.sub_emod, toSigned_w64_mod x, toSigned_w64_mod y, ← Int.sub_emod]

theorem evalIntRV_mulLo64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y) :
    evalIntRV rv env M (.app2 (.ibin .mulLo ⟨bas, .w64⟩) a b) = some ((x * y) % 2 ^ 64) := by
  rw [evalIntRV_ibin (op := .mulLo) (t := ⟨bas, .w64⟩) ha hb rfl, Option.some.injEq]
  simp only [ITy.read, Width.bits]
  cases bas <;> simp only [reduceCtorEq, ↓reduceIte]
  rw [Int.mul_emod, toSigned_w64_mod x, toSigned_w64_mod y, ← Int.mul_emod]

theorem evalIntRV_mulLo64_exact {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (h0 : 0 ≤ x * y) (h1 : x * y < 2 ^ 64) :
    evalIntRV rv env M (.app2 (.ibin .mulLo ⟨bas, .w64⟩) a b) = some (x * y) := by
  rw [evalIntRV_mulLo64 (bas := bas) ha hb, Int.emod_eq_of_lt h0 h1]

theorem evalIntRV_mulWide_s32_exact {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) (h0 : 0 ≤ x * y) (h1 : x * y < 2 ^ 64) :
    evalIntRV rv env M (.app2 (.mulWide ⟨.s, .w32⟩) a b) = some (x * y) := by
  rw [evalIntRV_mulWide (t := ⟨.s, .w32⟩) (by decide) ha hb, Option.some.injEq]
  simp only [ITy.read, ↓reduceIte, Width.bits, toSigned_w32_of_lt hx, toSigned_w32_of_lt hy]
  exact Int.emod_eq_of_lt h0 h1

theorem evalIntRV_shl32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x : ℤ} {k : ℕ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some (k : ℤ))
    (hk : k ≤ 32) :
    evalIntRV rv env M (.app2 (.shl ⟨bas, .w32⟩) a b) = some ((x * 2 ^ k) % 2 ^ 32) := by
  rw [evalIntRV_shl (t := ⟨bas, .w32⟩) ha hb, Option.some.injEq]
  simp only [Width.bits, Int.toNat_natCast, Nat.min_eq_left hk]

theorem evalIntRV_shl32_exact {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x : ℤ} {k : ℕ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some (k : ℤ))
    (hk : k ≤ 32) (h0 : 0 ≤ x * 2 ^ k) (h1 : x * 2 ^ k < 2 ^ 32) :
    evalIntRV rv env M (.app2 (.shl ⟨bas, .w32⟩) a b) = some (x * 2 ^ k) := by
  rw [evalIntRV_shl32 (bas := bas) ha hb hk, Int.emod_eq_of_lt h0 h1]

theorem evalIntRV_shl64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x : ℤ} {k : ℕ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some (k : ℤ))
    (hk : k ≤ 64) :
    evalIntRV rv env M (.app2 (.shl ⟨bas, .w64⟩) a b) = some ((x * 2 ^ k) % 2 ^ 64) := by
  rw [evalIntRV_shl (t := ⟨bas, .w64⟩) ha hb, Option.some.injEq]
  simp only [Width.bits, Int.toNat_natCast, Nat.min_eq_left hk]

theorem evalIntRV_shr_u32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x : ℤ} {k : ℕ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some (k : ℤ))
    (hk : k ≤ 32) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 32) :
    evalIntRV rv env M (.app2 (.shr ⟨.u, .w32⟩) a b) = some (x / 2 ^ k) := by
  rw [evalIntRV_shr (t := ⟨.u, .w32⟩) ha hb, Option.some.injEq]
  simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, Int.toNat_natCast, Nat.min_eq_left hk]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (by positivity))
    (lt_of_le_of_lt (Int.ediv_le_self _ hx0) hxl)

theorem evalIntRV_shr_u32_any {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 32) (hy0 : 0 ≤ y) :
    evalIntRV rv env M (.app2 (.shr ⟨.u, .w32⟩) a b) = some (x / 2 ^ min y.toNat 32) := by
  rw [evalIntRV_shr (t := ⟨.u, .w32⟩) ha hb, Option.some.injEq]
  simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (by positivity))
    (lt_of_le_of_lt (Int.ediv_le_self _ hx0) hxl)

theorem evalIntRV_shr_s32_of_lt {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x : ℤ} {k : ℕ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some (k : ℤ))
    (hk : k ≤ 32) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 31) :
    evalIntRV rv env M (.app2 (.shr ⟨.s, .w32⟩) a b) = some (x / 2 ^ k) := by
  rw [evalIntRV_shr (t := ⟨.s, .w32⟩) ha hb, Option.some.injEq]
  simp only [ITy.read, ↓reduceIte, toSigned_w32_of_lt hxl, Width.bits, Int.toNat_natCast,
    Nat.min_eq_left hk]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (by positivity))
    (lt_of_le_of_lt (Int.ediv_le_self _ hx0) (by omega))

theorem evalIntRV_shr_u64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x : ℤ} {k : ℕ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some (k : ℤ))
    (hk : k ≤ 64) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 64) :
    evalIntRV rv env M (.app2 (.shr ⟨.u, .w64⟩) a b) = some (x / 2 ^ k) := by
  rw [evalIntRV_shr (t := ⟨.u, .w64⟩) ha hb, Option.some.injEq]
  simp only [ITy.read, reduceCtorEq, ↓reduceIte, Width.bits, Int.toNat_natCast, Nat.min_eq_left hk]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (by positivity))
    (lt_of_le_of_lt (Int.ediv_le_self _ hx0) hxl)

theorem evalIntRV_and32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 32) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 32) :
    evalIntRV rv env M (.app2 (.ibin .and ⟨bas, .w32⟩) a b) = some ((x.toNat &&& y.toNat : ℕ) : ℤ) := by
  rw [evalIntRV_ibin (op := .and) (t := ⟨bas, .w32⟩) ha hb rfl, Option.some.injEq]
  simp only [ITy.read, bitsOf, Width.bits]
  have hmx : (if bas = .s then toSigned .w32 x else x) % 2 ^ 32 = x := by
    split_ifs <;> [rw [toSigned_w32_mod]; skip] <;> exact Int.emod_eq_of_lt hx0 hxl
  have hmy : (if bas = .s then toSigned .w32 y else y) % 2 ^ 32 = y := by
    split_ifs <;> [rw [toSigned_w32_mod]; skip] <;> exact Int.emod_eq_of_lt hy0 hyl
  rw [hmx, hmy]
  have hlt : (x.toNat &&& y.toNat) < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

theorem evalIntRV_or32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 32) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 32) :
    evalIntRV rv env M (.app2 (.ibin .or ⟨bas, .w32⟩) a b) = some ((x.toNat ||| y.toNat : ℕ) : ℤ) := by
  rw [evalIntRV_ibin (op := .or) (t := ⟨bas, .w32⟩) ha hb rfl, Option.some.injEq]
  simp only [ITy.read, bitsOf, Width.bits]
  have hmx : (if bas = .s then toSigned .w32 x else x) % 2 ^ 32 = x := by
    split_ifs <;> [rw [toSigned_w32_mod]; skip] <;> exact Int.emod_eq_of_lt hx0 hxl
  have hmy : (if bas = .s then toSigned .w32 y else y) % 2 ^ 32 = y := by
    split_ifs <;> [rw [toSigned_w32_mod]; skip] <;> exact Int.emod_eq_of_lt hy0 hyl
  rw [hmx, hmy]
  have hlt : (x.toNat ||| y.toNat) < 2 ^ 32 := Nat.or_lt_two_pow (by omega) (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

theorem evalIntRV_xor32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 32) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 32) :
    evalIntRV rv env M (.app2 (.ibin .xor ⟨bas, .w32⟩) a b) = some ((x.toNat ^^^ y.toNat : ℕ) : ℤ) := by
  rw [evalIntRV_ibin (op := .xor) (t := ⟨bas, .w32⟩) ha hb rfl, Option.some.injEq]
  simp only [ITy.read, bitsOf, Width.bits]
  have hmx : (if bas = .s then toSigned .w32 x else x) % 2 ^ 32 = x := by
    split_ifs <;> [rw [toSigned_w32_mod]; skip] <;> exact Int.emod_eq_of_lt hx0 hxl
  have hmy : (if bas = .s then toSigned .w32 y else y) % 2 ^ 32 = y := by
    split_ifs <;> [rw [toSigned_w32_mod]; skip] <;> exact Int.emod_eq_of_lt hy0 hyl
  rw [hmx, hmy]
  have hlt : (x.toNat ^^^ y.toNat) < 2 ^ 32 := Nat.xor_lt_two_pow (by omega) (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

theorem evalIntRV_and64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 64) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 64) :
    evalIntRV rv env M (.app2 (.ibin .and ⟨bas, .w64⟩) a b) = some ((x.toNat &&& y.toNat : ℕ) : ℤ) := by
  rw [evalIntRV_ibin (op := .and) (t := ⟨bas, .w64⟩) ha hb rfl, Option.some.injEq]
  simp only [ITy.read, bitsOf, Width.bits]
  have hmx : (if bas = .s then toSigned .w64 x else x) % 2 ^ 64 = x := by
    split_ifs <;> [rw [toSigned_w64_mod]; skip] <;> exact Int.emod_eq_of_lt hx0 hxl
  have hmy : (if bas = .s then toSigned .w64 y else y) % 2 ^ 64 = y := by
    split_ifs <;> [rw [toSigned_w64_mod]; skip] <;> exact Int.emod_eq_of_lt hy0 hyl
  rw [hmx, hmy]
  have hlt : (x.toNat &&& y.toNat) < 2 ^ 64 := lt_of_le_of_lt Nat.and_le_left (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

theorem evalIntRV_or64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 64) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 64) :
    evalIntRV rv env M (.app2 (.ibin .or ⟨bas, .w64⟩) a b) = some ((x.toNat ||| y.toNat : ℕ) : ℤ) := by
  rw [evalIntRV_ibin (op := .or) (t := ⟨bas, .w64⟩) ha hb rfl, Option.some.injEq]
  simp only [ITy.read, bitsOf, Width.bits]
  have hmx : (if bas = .s then toSigned .w64 x else x) % 2 ^ 64 = x := by
    split_ifs <;> [rw [toSigned_w64_mod]; skip] <;> exact Int.emod_eq_of_lt hx0 hxl
  have hmy : (if bas = .s then toSigned .w64 y else y) % 2 ^ 64 = y := by
    split_ifs <;> [rw [toSigned_w64_mod]; skip] <;> exact Int.emod_eq_of_lt hy0 hyl
  rw [hmx, hmy]
  have hlt : (x.toNat ||| y.toNat) < 2 ^ 64 := Nat.or_lt_two_pow (by omega) (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

theorem evalIntRV_div_s32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 31) (hy0 : 0 < y) (hyl : y < 2 ^ 31) :
    evalIntRV rv env M (.app2 (.ibin .div ⟨.s, .w32⟩) a b) = some (x / y) := by
  rw [evalIntRV_ibin (op := .div) (t := ⟨.s, .w32⟩) (r := x.tdiv y) ha hb
    (by simp [IBin.eval, ITy.read, toSigned_w32_of_lt hxl, toSigned_w32_of_lt hyl]; omega),
    Option.some.injEq, Width.bits, Int.tdiv_eq_ediv_of_nonneg hx0]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (by omega))
    (lt_of_le_of_lt (Int.ediv_le_self _ hx0) (by omega))

theorem evalIntRV_rem_s32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 31) (hy0 : 0 < y) (hyl : y < 2 ^ 31) :
    evalIntRV rv env M (.app2 (.ibin .rem ⟨.s, .w32⟩) a b) = some (x % y) := by
  rw [evalIntRV_ibin (op := .rem) (t := ⟨.s, .w32⟩) (r := x.tmod y) ha hb
    (by simp [IBin.eval, ITy.read, toSigned_w32_of_lt hxl, toSigned_w32_of_lt hyl]; omega),
    Option.some.injEq, Width.bits, Int.tmod_eq_emod_of_nonneg hx0]
  exact Int.emod_eq_of_lt (Int.emod_nonneg _ (by omega))
    (lt_trans (Int.emod_lt_of_pos _ hy0) (by omega))

theorem evalIntRV_div_u64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 64) (hy0 : 0 < y) :
    evalIntRV rv env M (.app2 (.ibin .div ⟨.u, .w64⟩) a b) = some (x / y) := by
  rw [evalIntRV_ibin (op := .div) (t := ⟨.u, .w64⟩) (r := x.tdiv y) ha hb
    (by simp [IBin.eval, ITy.read, show y ≠ 0 by omega]),
    Option.some.injEq, Width.bits, Int.tdiv_eq_ediv_of_nonneg hx0]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (by omega))
    (lt_of_le_of_lt (Int.ediv_le_self _ hx0) hxl)

theorem evalIntRV_rem_u64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (hx0 : 0 ≤ x) (hy0 : 0 < y) (hyl : y < 2 ^ 64) :
    evalIntRV rv env M (.app2 (.ibin .rem ⟨.u, .w64⟩) a b) = some (x % y) := by
  rw [evalIntRV_ibin (op := .rem) (t := ⟨.u, .w64⟩) (r := x.tmod y) ha hb
    (by simp [IBin.eval, ITy.read, show y ≠ 0 by omega]),
    Option.some.injEq, Width.bits, Int.tmod_eq_emod_of_nonneg hx0]
  exact Int.emod_eq_of_lt (Int.emod_nonneg _ (by omega)) (lt_trans (Int.emod_lt_of_pos _ hy0) hyl)

theorem evalIntRV_div_s64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 63) (hy0 : 0 < y) (hyl : y < 2 ^ 63) :
    evalIntRV rv env M (.app2 (.ibin .div ⟨.s, .w64⟩) a b) = some (x / y) := by
  rw [evalIntRV_ibin (op := .div) (t := ⟨.s, .w64⟩) (r := x.tdiv y) ha hb
    (by simp [IBin.eval, ITy.read, toSigned_w64_of_lt hxl, toSigned_w64_of_lt hyl]; omega),
    Option.some.injEq, Width.bits, Int.tdiv_eq_ediv_of_nonneg hx0]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (by omega))
    (lt_of_le_of_lt (Int.ediv_le_self _ hx0) (by omega))

theorem evalIntRV_rem_s64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 63) (hy0 : 0 < y) (hyl : y < 2 ^ 63) :
    evalIntRV rv env M (.app2 (.ibin .rem ⟨.s, .w64⟩) a b) = some (x % y) := by
  rw [evalIntRV_ibin (op := .rem) (t := ⟨.s, .w64⟩) (r := x.tmod y) ha hb
    (by simp [IBin.eval, ITy.read, toSigned_w64_of_lt hxl, toSigned_w64_of_lt hyl]; omega),
    Option.some.injEq, Width.bits, Int.tmod_eq_emod_of_nonneg hx0]
  exact Int.emod_eq_of_lt (Int.emod_nonneg _ (by omega))
    (lt_trans (Int.emod_lt_of_pos _ hy0) (by omega))

theorem evalIntRV_max_s32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y) :
    evalIntRV rv env M (.app2 (.ibin .max ⟨.s, .w32⟩) a b) =
      some (max (toSigned .w32 x) (toSigned .w32 y) % 2 ^ 32) := by
  rw [evalIntRV_ibin (op := .max) (t := ⟨.s, .w32⟩) ha hb rfl]
  rfl

theorem evalIntRV_cvt_s32_64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {ds : Bool} {a : SymTerm} {x : ℤ}
    (ha : evalIntRV rv env M a = some x) (h0 : 0 ≤ x) (hlt : x < 2 ^ 31) :
    evalIntRV rv env M (.app1 (.cvt true .w32 ds .w64 .w64) a) = some x := by
  rw [evalIntRV_cvt ha, Option.some.injEq]
  simp only [Width.bits, ↓reduceIte, Int.emod_eq_of_lt h0 (by omega : x < 2 ^ 32),
    toSigned_w32_of_lt hlt, bne_self_eq_false, Bool.and_false, Bool.false_eq_true,
    Int.emod_eq_of_lt h0 (by omega : x < 2 ^ 64)]

theorem evalIntRV_cvt_u64_u32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} {x : ℤ}
    (ha : evalIntRV rv env M a = some x) (h0 : 0 ≤ x) (hlt : x < 2 ^ 32) :
    evalIntRV rv env M (.app1 (.cvt false .w64 false .w32 .w32) a) = some x := by
  rw [evalIntRV_cvt ha, Option.some.injEq]
  simp only [Width.bits, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
    Int.emod_eq_of_lt h0 (by omega : x < 2 ^ 64), Int.emod_eq_of_lt h0 hlt]

theorem evalIntRV_setp_s32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y) :
    evalIntRV rv env M (.app2 (.setp c ⟨.s, .w32⟩) a b) =
      some (if c.eval (toSigned .w32 x) (toSigned .w32 y) then 1 else 0) :=
  evalIntRV_setp (c := c) (t := ⟨.s, .w32⟩) ha hb

theorem evalIntRV_setp_u32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y) :
    evalIntRV rv env M (.app2 (.setp c ⟨.u, .w32⟩) a b) = some (if c.eval x y then 1 else 0) :=
  evalIntRV_setp (c := c) (t := ⟨.u, .w32⟩) ha hb

theorem evalIntRV_setp_s64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y) :
    evalIntRV rv env M (.app2 (.setp c ⟨.s, .w64⟩) a b) =
      some (if c.eval (toSigned .w64 x) (toSigned .w64 y) then 1 else 0) :=
  evalIntRV_setp (c := c) (t := ⟨.s, .w64⟩) ha hb

theorem evalIntRV_setp_u64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c : Cmp} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y) :
    evalIntRV rv env M (.app2 (.setp c ⟨.u, .w64⟩) a b) = some (if c.eval x y then 1 else 0) :=
  evalIntRV_setp (c := c) (t := ⟨.u, .w64⟩) ha hb

/-! ### `ZBin.tdiv` / `ZBin.tmod` & Signed-32 `selp` Wrappers -/

theorem evalIntRV_zbin_tdiv {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y) (hy : y ≠ 0) :
    evalIntRV rv env M (.app2 (.zbin .tdiv .int) a b) = some (x.tdiv y) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Fn2.evalVal, ZBin.evalInt, ZTy.holds, hy]

theorem evalIntRV_zbin_tmod {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y) (hy : y ≠ 0) :
    evalIntRV rv env M (.app2 (.zbin .tmod .int) a b) = some (x.tmod y) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Fn2.evalVal, ZBin.evalInt, ZTy.holds, hy]

theorem evalIntRV_signed32_selp {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} {x : ℤ} (ha : evalIntRV rv env M a = some x) :
    evalIntRV rv env M
      (.app3 .selp (.app2 (.zcmp .le) (.const 2147483648) a)
        (.app2 (.zbin .sub .int) a (.const 4294967296)) a) = some (toSigned .w32 x) := by
  have hc := evalIntRV_zcmp (c := .le) (evalIntRV_const rv env M 2147483648) ha
  have hs := evalIntRV_zbin_sub ha (evalIntRV_const rv env M 4294967296)
  by_cases h1 : (2147483648 : ℤ) ≤ x
  · have hc1 : evalIntRV rv env M (.app2 (.zcmp .le) (.const 2147483648) a) = some 1 := by
      simpa [Cmp.eval, h1] using hc
    rw [toSigned_w32_of_ge h1, evalIntRV, evalRunVal_selp_true hc1]; exact hs
  · have hc0 : evalIntRV rv env M (.app2 (.zcmp .le) (.const 2147483648) a) = some 0 := by
      simpa [Cmp.eval, h1] using hc
    rw [toSigned_w32_of_lt (by omega), evalIntRV, evalRunVal_selp_false hc0 (by decide)]; exact ha

theorem evalIntRV_signed32_selp_u64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} {x : ℤ} (ha : evalIntRV rv env M a = some x) :
    evalIntRV rv env M
      (.app3 .selp (.app2 (.setp .eq ⟨.u, .w64⟩) (.app2 (.zcmp .le) (.const 2147483648) a) (.const 1))
        (.app2 (.zbin .sub .int) a (.const 4294967296)) a) = some (toSigned .w32 x) := by
  have hc0 := evalIntRV_zcmp (c := .le) (evalIntRV_const rv env M 2147483648) ha
  have hc := evalIntRV_setp_u64 (c := .eq) hc0 (evalIntRV_const rv env M 1)
  have hs := evalIntRV_zbin_sub ha (evalIntRV_const rv env M 4294967296)
  by_cases h1 : (2147483648 : ℤ) ≤ x
  · have hc1 : evalIntRV rv env M
        (.app2 (.setp .eq ⟨.u, .w64⟩) (.app2 (.zcmp .le) (.const 2147483648) a) (.const 1)) = some 1 := by
      simpa [Cmp.eval, h1] using hc
    rw [toSigned_w32_of_ge h1, evalIntRV, evalRunVal_selp_true hc1]; exact hs
  · have hc0' : evalIntRV rv env M
        (.app2 (.setp .eq ⟨.u, .w64⟩) (.app2 (.zcmp .le) (.const 2147483648) a) (.const 1)) = some 0 := by
      simpa [Cmp.eval, h1] using hc
    rw [toSigned_w32_of_lt (by omega), evalIntRV, evalRunVal_selp_false hc0' (by decide)]; exact ha

/-! ### `FastDivmod` under `evalIntRV` -/

theorem evalIntRV_fastDivmod {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {dTerm mTerm sTerm nTerm : SymTerm} {d m s n : ℤ}
    (hd : evalIntRV rv env M dTerm = some d)
    (hm : evalIntRV rv env M mTerm = some m)
    (hs : evalIntRV rv env M sTerm = some s)
    (hn : evalIntRV rv env M nTerm = some n)
    (hfdm : 0 < d ∧ d < 2 ^ 31 ∧ 0 ≤ m ∧ m < 2 ^ 32 ∧ 0 ≤ s ∧ s < 32 ∧
      (d = 1 ∨ (d ≤ 2 ^ (s.toNat + 1) ∧ (2 ^ (32 + s.toNat) + d - 1) / d = m)))
    (hn0 : 0 ≤ n) (hnl : n < 2 ^ 31) :
    evalIntRV rv env M
      (.app3 .selp (.app2 (.setp .eq ⟨.s, .w32⟩) dTerm (.const 1))
        nTerm
        (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .mulHi ⟨.u, .w32⟩) nTerm mTerm) sTerm)) =
      some (n / d) := by
  obtain ⟨hd0, hdl, hm0, hml, hs0, hsl, hdiv⟩ := hfdm
  have hcmp := evalIntRV_setp_s32 (c := .eq) hd (evalIntRV_const rv env M 1)
  rw [toSigned_w32_of_lt hdl, toSigned_w32_of_lt (by norm_num)] at hcmp
  by_cases hd1 : d = 1
  · have hcmp1 : evalIntRV rv env M (.app2 (.setp .eq ⟨.s, .w32⟩) dTerm (.const 1)) = some 1 := by
      simpa [Cmp.eval, hd1] using hcmp
    rw [evalIntRV, evalRunVal_selp_true hcmp1]
    have hnd : n / d = n := by rw [hd1, Int.ediv_one]
    rw [hnd]; exact hn
  · have hcmp0 : evalIntRV rv env M (.app2 (.setp .eq ⟨.s, .w32⟩) dTerm (.const 1)) = some 0 := by
      simpa [Cmp.eval, hd1] using hcmp
    obtain ⟨hd_le, hm_eq⟩ := hdiv.resolve_left hd1
    have hmul := evalIntRV_mulHi_u32 hn hm hn0 (by omega) hm0 hml
    have hmul_lt : n * m / 2 ^ 32 < 2 ^ 32 := Int.ediv_lt_of_lt_mul (by norm_num) (by nlinarith)
    have hshr := evalIntRV_shr_u32_any hmul hs
      (Int.ediv_nonneg (mul_nonneg hn0 hm0) (by norm_num)) hmul_lt hs0
    have hmin : min s.toNat 32 = s.toNat := by omega
    rw [hmin] at hshr
    have hlo : (2 : ℤ) ^ (32 + s.toNat) ≤ d * m := by
      rw [← hm_eq]
      have hr := Int.emod_add_mul_ediv (2 ^ (32 + s.toNat) + d - 1) d
      have hr_lt := Int.emod_lt_of_pos (2 ^ (32 + s.toNat) + d - 1) hd0
      linarith
    have hhi : d * m < (2 : ℤ) ^ (32 + s.toNat) + (2 : ℤ) ^ (s.toNat + 1) := by
      rw [← hm_eq]
      have hr := Int.emod_add_mul_ediv (2 ^ (32 + s.toNat) + d - 1) d
      have hr_nn := Int.emod_nonneg (2 ^ (32 + s.toNat) + d - 1) (ne_of_gt hd0)
      linarith
    have hquot : n * m / 2 ^ 32 / 2 ^ s.toNat = n / d :=
      fastDivmod_umulhi_shr_eq_div hn0 hnl hd0 hlo hhi
    rw [evalIntRV, evalRunVal_selp_false hcmp0 (by decide)]
    rw [← hquot]; exact hshr

/-! ### `evalRunVal` Float & `FP.setp` (`!= -INFINITY`) Helpers -/

theorem ofBits_fp32_neginf : FP.ofBits (𝕜 := 𝕜) .fp32 4286578688 = some ⊥ := by
  unfold FP.ofBits FloatFormat.fp32 FloatBits.width FP.negInf; norm_num

theorem evalRunVal_const (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (z : ℤ) :
    evalRunVal rv env M (.const z) = some (.int z) := rfl

theorem evalRunVal_initCell_fp32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} {p : ℤ} {x : ExtReal 𝕜}
    (ha : evalIntRV rv env M a = some (p % 2 ^ 64))
    (hp : 0 ≤ p ∧ p < 2 ^ 64)
    (hload : M.load p.toNat .w32 = some (.num .fp32 x)) :
    evalRunVal rv env M (.app1 (.initCell .w32) a) = some (.num .fp32 x) := by
  rw [Int.emod_eq_of_lt hp.1 hp.2] at ha
  simp [evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha, Fn1.evalVal, hp.1, hload]

theorem evalIntRV_fsetp_ne_num_neginf {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} {x : ExtReal 𝕜}
    (ha : evalRunVal rv env M a = some (.num .fp32 x)) :
    evalIntRV rv env M (.app2 (.fsetp .ne true .f32 false) a (.const 4286578688)) =
      some (if x ≠ ⊥ then 1 else 0) := by
  have hc : FP.setp .ne true .f32 false (.num .fp32 x) (.int 4286578688) = some (decide (x ≠ ⊥)) := by
    simp [FP.setp, FP.elem, FP.ofVal, FTy.packed, FTy.fmt, ofBits_fp32_neginf, Cmp.eval]
  simpa using evalIntRV_fsetp_f32 ha (evalRunVal_const rv env M 4286578688) hc

theorem evalIntRV_fsetp_ne_neginf_neginf {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} (ha : evalRunVal rv env M a = some (.int 4286578688)) :
    evalIntRV rv env M (.app2 (.fsetp .ne true .f32 false) a (.const 4286578688)) = some 0 := by
  have hc : FP.setp (𝕜 := 𝕜) .ne true .f32 false (.int 4286578688) (.int 4286578688) = some false := by
    simp [FP.setp, FP.elem, FP.ofVal, FTy.packed, FTy.fmt, ofBits_fp32_neginf, Cmp.eval]
  simpa using evalIntRV_fsetp_f32 ha (evalRunVal_const rv env M 4286578688) hc

theorem evalIntRV_specElem_0 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {name : String} {ty : SpecElemTy} {z : ℤ}
    (h : rv.spec name [] = some (.int z)) :
    evalIntRV rv env M (.app1 (.specElem name ty) (.const 0)) = some z :=
  evalIntRV_specElem rfl h

theorem evalIntRV_specElem_1 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {name : String} {ty : SpecElemTy} {a : SymTerm} {i v : ℤ}
    (ha : a.eval (fun var => match withRunVal rv env var with | some (.int z) => some z | _ => none) = some i)
    (h : rv.spec name [i] = some (.int v)) :
    evalIntRV rv env M (.app1 (.specElem name ty) (.app2 .idxCons a (.const 0))) = some v := by
  have hi : SymTerm.indexInts (withRunVal rv env) (.app2 .idxCons a (.const 0)) = some [i] := by
    simp only [SymTerm.indexInts, Option.bind_eq_bind]
    exact congrArg (fun o => Option.bind o fun z => some [z]) ha
  exact evalIntRV_specElem hi h

/-! ## 2. Exact Bit-Swizzle, `tid` Tricks, & `max_valid_idx` Inductive Step -/

/-- `kBlockM = 16` `sLSE` 8-bit XOR swizzle (`t192`). -/
def swiz16 (t : Nat) : Nat :=
  ((((t % 16) <<< 4) &&& 240) ||| ((t / 16) &&& 15)) ^^^ (((((t % 16) <<< 4) &&& 240) >>> 4))

/-- Inverse of `swiz16` (`t207`/`t564`). -/
def swiz16Inv (x : Nat) : Nat :=
  let b0 := ((x >>> 0) &&& 1) ^^^ ((x >>> 4) &&& 1)
  let b1 := ((x >>> 1) &&& 1) ^^^ ((x >>> 5) &&& 1)
  let b2 := ((x >>> 2) &&& 1) ^^^ ((x >>> 6) &&& 1)
  let b3 := ((x >>> 3) &&& 1) ^^^ ((x >>> 7) &&& 1)
  let b4 := (x >>> 4) &&& 1
  let b5 := (x >>> 5) &&& 1
  let b6 := (x >>> 6) &&& 1
  let b7 := (x >>> 7) &&& 1
  (((((b0 <<< 0) ^^^ (b1 <<< 1)) ^^^ (b2 <<< 2)) ^^^ (b3 <<< 3)) ^^^
    (b4 <<< 4) ^^^ (b5 <<< 5)) ^^^ (b6 <<< 6) ^^^ (b7 <<< 7)

theorem swiz16_lt_256 : ∀ t : Nat, t < 256 → swiz16 t < 256 := by
  intro t ht
  have : ∀ n : Fin 256, swiz16 n.val < 256 := by decide
  exact this ⟨t, ht⟩

theorem swiz16Inv_swiz16 : ∀ t : Nat, t < 256 → swiz16Inv (swiz16 t) = (t % 16) * 16 + t / 16 := by
  intro t ht
  have : ∀ n : Fin 256, swiz16Inv (swiz16 n.val) = (n.val % 16) * 16 + n.val / 16 := by decide
  exact this ⟨t, ht⟩

theorem swiz16_any_lt_256 (a b : Nat) :
    (((a &&& 240) ||| (b &&& 15)) ^^^ ((a &&& 240) >>> 4)) < 256 := by
  have ha : (a &&& 240) < 2 ^ 8 := lt_of_le_of_lt Nat.and_le_right (by omega)
  have hb : (b &&& 15) < 2 ^ 8 := lt_of_le_of_lt Nat.and_le_right (by omega)
  have hs : ((a &&& 240) >>> 4) < 2 ^ 8 := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  exact Nat.xor_lt_two_pow (Nat.or_lt_two_pow ha hb) hs

theorem swiz16_fwd_of_tw : ∀ t : Nat, t < 256 →
    let tw := (t % 16) * 16 + t / 16
    (((tw &&& 240) ||| (tw &&& 15)) ^^^ ((tw &&& 240) >>> 4)) = swiz16 t := by
  intro t ht
  have : ∀ n : Fin 256,
      let tw := (n.val % 16) * 16 + n.val / 16
      (((tw &&& 240) ||| (tw &&& 15)) ^^^ ((tw &&& 240) >>> 4)) = swiz16 n.val := by decide
  exact this ⟨t, ht⟩

/-- Row-leader thread reconstruction at site 687 (`t19444`, `kBlockM = 16`). -/
def mviRow16Inv (r : Nat) : Nat :=
  let v := (r * 4 + 16384) ^^^ 16384
  (((((v >>> 2) &&& 1) <<< 4) ^^^ (((v >>> 3) &&& 1) <<< 5)) ^^^
    (((v >>> 4) &&& 1) <<< 6)) ^^^ (((v >>> 5) &&& 1) <<< 7)

theorem mviRow16Inv_eq : ∀ r : Nat, r < 16 → mviRow16Inv r = r * 16 := by
  intro r hr
  have : ∀ n : Fin 16, mviRow16Inv n.val = n.val * 16 := by decide
  exact this ⟨r, hr⟩

/-- `kBlockM = 8` `sLSE` 8-bit XOR swizzle. -/
def swiz8 (t : Nat) : Nat :=
  ((((t % 32) <<< 3) &&& 248) ||| ((t / 32) &&& 7)) ^^^ (((t % 32) >>> 2) &&& 7)

/-- Inverse of `swiz8`. -/
def swiz8Inv (x : Nat) : Nat :=
  let b0 := ((x >>> 0) &&& 1) ^^^ ((x >>> 5) &&& 1)
  let b1 := ((x >>> 1) &&& 1) ^^^ ((x >>> 6) &&& 1)
  let b2 := ((x >>> 2) &&& 1) ^^^ ((x >>> 7) &&& 1)
  let b3 := (x >>> 3) &&& 1
  let b4 := (x >>> 4) &&& 1
  let b5 := (x >>> 5) &&& 1
  let b6 := (x >>> 6) &&& 1
  let b7 := (x >>> 7) &&& 1
  (((((b0 <<< 0) ^^^ (b1 <<< 1)) ^^^ (b2 <<< 2)) ^^^ (b3 <<< 3)) ^^^
    (b4 <<< 4) ^^^ (b5 <<< 5)) ^^^ (b6 <<< 6) ^^^ (b7 <<< 7)

theorem swiz8_lt_256 : ∀ t : Nat, t < 256 → swiz8 t < 256 := by
  intro t ht
  have : ∀ n : Fin 256, swiz8 n.val < 256 := by decide
  exact this ⟨t, ht⟩

theorem swiz8Inv_swiz8 : ∀ t : Nat, t < 256 → swiz8Inv (swiz8 t) = (t % 32) * 8 + t / 32 := by
  intro t ht
  have : ∀ n : Fin 256, swiz8Inv (swiz8 n.val) = (n.val % 32) * 8 + n.val / 32 := by decide
  exact this ⟨t, ht⟩

theorem swiz8_any_lt_256 (a b c : Nat) :
    (((a &&& 248) ||| (b &&& 7)) ^^^ (c &&& 7)) < 256 := by
  have ha : (a &&& 248) < 2 ^ 8 := lt_of_le_of_lt Nat.and_le_right (by omega)
  have hb : (b &&& 7) < 2 ^ 8 := lt_of_le_of_lt Nat.and_le_right (by omega)
  have hc : (c &&& 7) < 2 ^ 8 := lt_of_le_of_lt Nat.and_le_right (by omega)
  exact Nat.xor_lt_two_pow (Nat.or_lt_two_pow ha hb) hc

theorem swiz8_fwd_of_tw : ∀ t : Nat, t < 256 →
    let tw := (t % 32) * 8 + t / 32
    ((((tw / 8) <<< 3) &&& 248) ||| (tw &&& 7)) ^^^ (((tw / 8) >>> 2) &&& 7) = swiz8 t := by
  intro t ht
  have : ∀ n : Fin 256,
      let tw := (n.val % 32) * 8 + n.val / 32
      ((((tw / 8) <<< 3) &&& 248) ||| (tw &&& 7)) ^^^ (((tw / 8) >>> 2) &&& 7) = swiz8 n.val := by decide
  exact this ⟨t, ht⟩

/-- Row-leader thread reconstruction for `kBlockM = 8` (`r < 8`). -/
def mviRow8Inv (off r : Nat) : Nat :=
  let v := (r * 4 + off) ^^^ off
  ((((v >>> 2) &&& 1) <<< 5) ^^^ (((v >>> 3) &&& 1) <<< 6)) ^^^ (((v >>> 4) &&& 1) <<< 7)

theorem mviRow8Inv_eq (off : Nat) (hoff : off % 32 = 0) :
    ∀ r : Nat, r < 8 → mviRow8Inv off r = r * 32 := by
  intro r hr
  have hv : ((r * 4 + off) ^^^ off) = r * 4 := by
    obtain ⟨k, hk⟩ : ∃ k, off = 32 * k := ⟨off / 32, by omega⟩
    rw [hk, Nat.add_comm]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor]
    by_cases hi : i < 5
    · have h1 : (32 * k).testBit i = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h32 : 32 * k = 2 ^ i * (2 * (2 ^ (4 - i) * k)) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, show 2 ^ i * 2 = 2 ^ (i + 1) by rw [Nat.pow_succ]]
          rw [← Nat.pow_add, show i + 1 + (4 - i) = 5 by omega]
        rw [h32, Nat.mul_div_cancel_left _ (by positivity)]; simp
      have h2 : (32 * k + r * 4).testBit i = (r * 4).testBit i := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have h32 : 32 * k = 2 ^ i * (2 * (2 ^ (4 - i) * k)) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, show 2 ^ i * 2 = 2 ^ (i + 1) by rw [Nat.pow_succ]]
          rw [← Nat.pow_add, show i + 1 + (4 - i) = 5 by omega]
        rw [h32, Nat.mul_add_div (by positivity)]; simp [Nat.add_mod]
      rw [h1, h2, Bool.xor_false]
    · have h2 : (32 * k + r * 4).testBit i = (32 * k).testBit i := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ i = 32 * 2 ^ (i - 5) := by
          rw [show (32 : ℕ) = 2 ^ 5 by decide, ← Nat.pow_add, show 5 + (i - 5) = i by omega]
        have hq1 : (32 * k + r * 4) / 32 = k := by omega
        have hq2 : (32 * k) / 32 = k := by omega
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hq1, hq2]
      have h1 : (r * 4).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : r * 4 < 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h1, h2, Bool.xor_self]
  dsimp only [mviRow8Inv]; rw [hv]
  have : ∀ n : Fin 8,
      (((((n.val * 4) >>> 2) &&& 1) <<< 5) ^^^ ((((n.val * 4) >>> 3) &&& 1) <<< 6)) ^^^
        ((((n.val * 4) >>> 4) &&& 1) <<< 7) = n.val * 32 := by decide
  exact this ⟨r, hr⟩

/-! ### `DefinedRV` Totality & Short-Circuit / Disjoint-Range Lemmas for O(|DAG|) `sLSE` Replay -/

/-- Pure integer totality of a `SymTerm` under `evalIntRV`. -/
def DefinedRV (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (t : SymTerm) : Prop :=
  ∃ z : ℤ, evalIntRV rv env M t = some z

theorem definedRV_of_exact {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {t : SymTerm} {z : ℤ} (h : evalIntRV rv env M t = some z) :
    DefinedRV rv env M t := ⟨z, h⟩

/-- Syntactic check that a `SymTerm` contains no `Var.iter` (and no env-capturing tensor/reduce ops),
so `evalRunVal` is invariant under `LoopSummary.envAt`. -/
def noIterTerm : SymTerm → Bool
  | .const _ => true
  | .var (.iter _) => false
  | .var _ => true
  | .app1 (.specElem _ _) _ => false
  | .app1 (.initShared _) _ => false
  | .app1 (.cover _) _ => false
  | .app1 _ a => noIterTerm a
  | .app2 (.tripsOf _) _ _ => false
  | .app2 (.pbin _) a b => noIterTerm a && noIterTerm b
  | .app2 (.ibin _ _) a b => noIterTerm a && noIterTerm b
  | .app2 (.shl _) a b => noIterTerm a && noIterTerm b
  | .app2 (.shr _) a b => noIterTerm a && noIterTerm b
  | .app2 (.mulWide _) a b => noIterTerm a && noIterTerm b
  | .app2 (.setp _ _) a b => noIterTerm a && noIterTerm b
  | .app2 (.cutValue _ _) a b => noIterTerm a && noIterTerm b
  | .app2 (.zbin _ _) a b => noIterTerm a && noIterTerm b
  | .app2 (.zcmp _) a b => noIterTerm a && noIterTerm b
  | .app2 _ _ _ => false
  | .app3 .selp c a b => noIterTerm c && noIterTerm a && noIterTerm b
  | .app3 _ _ _ _ => false
  | .unknown => true

private theorem fn2_evalVal_congr_noIter {rv : RunVal 𝕜} {env₁ env₂ : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    (f : Fn2) (hf : match f with
      | .pbin _ | .ibin _ _ | .shl _ | .shr _ | .mulWide _ | .setp _ _ | .cutValue _ _ | .zbin _ _ | .zcmp _ => true
      | _ => false) (va vb : Val 𝕜) :
    Fn2.evalVal (withRunVal rv env₁) M f va vb = Fn2.evalVal (withRunVal rv env₂) M f va vb := by
  cases f <;> simp at hf <;> cases va <;> cases vb <;> rfl

theorem evalRunVal_congr_noIter {rv : RunVal 𝕜} {env₁ env₂ : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    (hagree : ∀ v, (∀ d, v ≠ .iter d) → env₁ v = env₂ v) :
    ∀ e : SymTerm, noIterTerm e = true → evalRunVal rv env₁ M e = evalRunVal rv env₂ M e
  | .const _, _ => rfl
  | .var v, h => by
      have hne : ∀ d, v ≠ .iter d := by intro d heq; subst heq; simp [noIterTerm] at h
      simp only [evalRunVal]
      cases v <;> simp only [withRunVal] <;>
        first | rfl | exact hagree _ hne |
          (rw [hagree (.sreg .ctaidX) (by simp), hagree (.sreg .ctaidY) (by simp), hagree (.sreg .ctaidZ) (by simp)]) |
          (rw [hagree (.sreg .ctaidX) (by simp)])
  | .app1 f a, h => by
      cases f <;> simp only [noIterTerm] at h
      all_goals try (exact absurd h (by decide))
      all_goals simp only [evalRunVal, evalRunVal_congr_noIter hagree a h]
  | .app2 f a b, h => by
      cases f with
      | pbin op =>
        simp only [noIterTerm, Bool.and_eq_true] at h
        have ha := evalRunVal_congr_noIter (rv := rv) (M := M) hagree a h.1
        have hb := evalRunVal_congr_noIter (rv := rv) (M := M) hagree b h.2
        have hfn := fun va vb => fn2_evalVal_congr_noIter (rv := rv) (env₁ := env₁) (env₂ := env₂) (M := M) (.pbin op) rfl va vb
        cases op <;> simp only [evalRunVal, ha, hb, hfn]
      | cutValue _ _ | ibin _ _ | shl _ | shr _ | mulWide _ | setp _ _ | zbin _ _ | zcmp _ =>
        simp only [noIterTerm, Bool.and_eq_true] at h
        have ha := evalRunVal_congr_noIter (rv := rv) (M := M) hagree a h.1
        have hb := evalRunVal_congr_noIter (rv := rv) (M := M) hagree b h.2
        simp only [evalRunVal, ha, hb]
        congr 1; funext va; congr 1; funext vb
        exact fn2_evalVal_congr_noIter _ rfl va vb
      | _ => simp [noIterTerm] at h
  | .app3 f c a b, h => by
      cases f <;> simp only [noIterTerm, Bool.and_eq_true] at h
      all_goals try (exact absurd h (by decide))
      simp only [evalRunVal,
        evalRunVal_congr_noIter hagree c h.1.1,
        evalRunVal_congr_noIter hagree a h.1.2,
        evalRunVal_congr_noIter hagree b h.2]
  | .unknown, _ => rfl

theorem evalRunVal_envAt_of_noIter {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {lp : Option LoopSummary} {iter : ℕ} {e : SymTerm} (h : noIterTerm e = true) :
    evalRunVal rv (LoopSummary.envAt lp env iter) M e = evalRunVal rv env M e :=
  evalRunVal_congr_noIter (fun v hv => by
    cases lp with
    | none => rfl
    | some l =>
      simp only [LoopSummary.envAt, beq_iff_eq]
      rw [if_neg (hv l.depth)]) e h

theorem evalIntRV_envAt_of_noIter {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {lp : Option LoopSummary} {iter : ℕ} {e : SymTerm} (h : noIterTerm e = true) :
    evalIntRV rv (LoopSummary.envAt lp env iter) M e = evalIntRV rv env M e := by
  simp only [evalIntRV, evalRunVal_envAt_of_noIter h]

theorem holdsInRV_envAt_of_noIter {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {lp : Option LoopSummary} {iter : ℕ} {e : SymTerm} (h : noIterTerm e = true) :
    HoldsInRV rv (LoopSummary.envAt lp env iter) M e ↔ HoldsInRV rv env M e := by
  simp only [HoldsInRV, evalRunVal_envAt_of_noIter h]

theorem definedRV_const (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (z : ℤ) :
    DefinedRV rv env M (.const z) := ⟨z, rfl⟩

theorem definedRV_pnot {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm}
    (ha : DefinedRV rv env M a) : DefinedRV rv env M (.app1 .pnot a) := by
  obtain ⟨x, hx⟩ := ha; exact ⟨1 - x, evalIntRV_pnot hx⟩

theorem definedRV_cvt {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    (ss : Bool) (sw : Width) (ds : Bool) (dw rw : Width) {a : SymTerm}
    (ha : DefinedRV rv env M a) : DefinedRV rv env M (.app1 (.cvt ss sw ds dw rw) a) := by
  obtain ⟨x, hx⟩ := ha; exact ⟨_, evalIntRV_cvt hx⟩

theorem definedRV_ibin_total {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {op : IBin} (t : ITy) {a b : SymTerm}
    (htot : op = .add ∨ op = .sub ∨ op = .mulLo ∨ op = .mulHi ∨ op = .and ∨ op = .or ∨ op = .xor ∨ op = .max ∨ op = .min)
    (ha : DefinedRV rv env M a) (hb : DefinedRV rv env M b) :
    DefinedRV rv env M (.app2 (.ibin op t) a b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  rcases htot with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, by simp [evalIntRV, evalRunVal, Option.bind_eq_bind,
      evalRunVal_of_evalIntRV hx, evalRunVal_of_evalIntRV hy, Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval]; rfl⟩

theorem definedRV_shl {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    (t : ITy) {a b : SymTerm} (ha : DefinedRV rv env M a) (hb : DefinedRV rv env M b) :
    DefinedRV rv env M (.app2 (.shl t) a b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb; exact ⟨_, evalIntRV_shl hx hy⟩

theorem definedRV_shr {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    (t : ITy) {a b : SymTerm} (ha : DefinedRV rv env M a) (hb : DefinedRV rv env M b) :
    DefinedRV rv env M (.app2 (.shr t) a b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb; exact ⟨_, evalIntRV_shr hx hy⟩

theorem definedRV_setp {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    (c : Cmp) (t : ITy) {a b : SymTerm} (ha : DefinedRV rv env M a) (hb : DefinedRV rv env M b) :
    DefinedRV rv env M (.app2 (.setp c t) a b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb; exact ⟨_, evalIntRV_setp hx hy⟩

theorem definedRV_pbin {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    (op : PBin) {a b : SymTerm} (ha : DefinedRV rv env M a) (hb : DefinedRV rv env M b) :
    DefinedRV rv env M (.app2 (.pbin op) a b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  cases op
  · exact ⟨_, evalIntRV_pbin_and hx hy⟩
  · exact ⟨_, evalIntRV_pbin_or hx hy⟩
  · exact ⟨_, by simp [evalIntRV, evalRunVal, Option.bind_eq_bind,
      evalRunVal_of_evalIntRV hx, evalRunVal_of_evalIntRV hy, Fn2.evalVal, Fn2.isData, Fn2.eval]; rfl⟩

theorem definedRV_zcmp {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    (c : Cmp) {a b : SymTerm} (ha : DefinedRV rv env M a) (hb : DefinedRV rv env M b) :
    DefinedRV rv env M (.app2 (.zcmp c) a b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb; exact ⟨_, evalIntRV_zcmp hx hy⟩

theorem definedRV_zbin_ring {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {op : ZBin} {a b : SymTerm} (hop : op = .add ∨ op = .sub ∨ op = .mul)
    (ha : DefinedRV rv env M a) (hb : DefinedRV rv env M b) :
    DefinedRV rv env M (.app2 (.zbin op .int) a b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  rcases hop with rfl | rfl | rfl <;>
    exact ⟨_, by simp [evalIntRV, evalRunVal, Option.bind_eq_bind,
      evalRunVal_of_evalIntRV hx, evalRunVal_of_evalIntRV hy, Fn2.evalVal, Fn2.isData, Fn2.eval, ZBin.evalInt, ZTy.holds]; rfl⟩

theorem definedRV_mulWide {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {t : ITy} {a b : SymTerm} (hw : t.width ≠ .w64)
    (ha : DefinedRV rv env M a) (hb : DefinedRV rv env M b) :
    DefinedRV rv env M (.app2 (.mulWide t) a b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb; exact ⟨_, evalIntRV_mulWide hw hx hy⟩

theorem definedRV_selp {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c a b : SymTerm} (hc : DefinedRV rv env M c) (ha : DefinedRV rv env M a) (hb : DefinedRV rv env M b) :
    DefinedRV rv env M (.app3 .selp c a b) := by
  obtain ⟨vc, hvc⟩ := hc; obtain ⟨va, hva⟩ := ha; obtain ⟨vb, hvb⟩ := hb
  by_cases h1 : vc = 1
  · subst h1; exact ⟨va, by rw [evalIntRV, evalRunVal_selp_true hvc]; exact hva⟩
  · exact ⟨vb, by rw [evalIntRV, evalRunVal_selp_false hvc h1]; exact hvb⟩


theorem evalIntRV_and32_any {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y) :
    evalIntRV rv env M (.app2 (.ibin .and ⟨bas, .w32⟩) a b) =
      some ((((x % 2 ^ 32).toNat &&& (y % 2 ^ 32).toNat) : ℕ) : ℤ) := by
  rw [evalIntRV_ibin (op := .and) (t := ⟨bas, .w32⟩) ha hb rfl, Option.some.injEq]
  simp only [ITy.read, bitsOf, Width.bits]
  have hmx : (if bas = .s then toSigned .w32 x else x) % 2 ^ 32 = x % 2 ^ 32 := by
    split_ifs <;> [exact toSigned_w32_mod x; rfl]
  have hmy : (if bas = .s then toSigned .w32 y else y) % 2 ^ 32 = y % 2 ^ 32 := by
    split_ifs <;> [exact toSigned_w32_mod y; rfl]
  rw [hmx, hmy]
  have hlt : ((x % 2 ^ 32).toNat &&& (y % 2 ^ 32).toNat) < 2 ^ 32 :=
    lt_of_le_of_lt Nat.and_le_left (by have := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 2 ^ 32); omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

/-- Any `kBlockM = 16` swizzled write address `((swiz16(a, b) <<< 2) + off)` lies in `[off, off + 1024)`. -/
theorem evalIntRV_swiz16_addr_range {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {bas : Basic} {off : ℤ}
    (ha : DefinedRV rv env M a) (hb : DefinedRV rv env M b)
    (hoff0 : 0 ≤ off) (hoff1 : off + 1024 < 2 ^ 32) :
    let sw := SymTerm.app2 (.ibin .xor ⟨.b, .w32⟩)
      (.app2 (.ibin .or ⟨.b, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) a (.const 240))
        (.app2 (.ibin .and ⟨.b, .w32⟩) b (.const 15)))
      (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) a (.const 240)) (.const 4))
    ∃ v : ℤ, evalIntRV rv env M (.app2 (.ibin .add ⟨bas, .w32⟩)
      (.app2 (.shl ⟨.b, .w32⟩) sw (.const 2)) (.const off)) = some v ∧ off ≤ v ∧ v < off + 1024 := by
  obtain ⟨xa, hxa⟩ := ha; obtain ⟨xb, hxb⟩ := hb
  have ha1 := evalIntRV_and32_any (bas := .b) hxa (evalIntRV_const rv env M 240)
  have hb1 := evalIntRV_and32_any (bas := .b) hxb (evalIntRV_const rv env M 15)
  have ha_nat : ((xa % 2 ^ 32).toNat &&& ((240 : ℤ) % 2 ^ 32).toNat) = (xa % 2 ^ 32).toNat &&& 240 := rfl
  have hb_nat : ((xb % 2 ^ 32).toNat &&& ((15 : ℤ) % 2 ^ 32).toNat) = (xb % 2 ^ 32).toNat &&& 15 := rfl
  rw [ha_nat] at ha1; rw [hb_nat] at hb1
  have ha_lt : ((xa % 2 ^ 32).toNat &&& 240) < 256 := lt_of_le_of_lt Nat.and_le_right (by omega)
  have hb_lt : ((xb % 2 ^ 32).toNat &&& 15) < 256 := lt_of_le_of_lt Nat.and_le_right (by omega)
  have hor := evalIntRV_or32 (bas := .b) ha1 hb1 (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by omega)
  simp only [Int.toNat_natCast] at hor
  have hshr := evalIntRV_shr_u32 (k := 4) ha1 (evalIntRV_const rv env M 4) (by decide) (Int.natCast_nonneg _) (by omega)
  have hshr_nat : (((xa % 2 ^ 32).toNat &&& 240 : ℕ) : ℤ) / (2 : ℤ) ^ 4 = ((((xa % 2 ^ 32).toNat &&& 240) >>> 4 : ℕ) : ℤ) := by
    rw [Nat.shiftRight_eq_div_pow]; norm_cast
  rw [hshr_nat] at hshr
  have hxor := evalIntRV_xor32 (bas := .b) hor hshr
    (Int.natCast_nonneg _) (by have := Nat.or_lt_two_pow (n := 8) ha_lt hb_lt; omega)
    (Int.natCast_nonneg _) (by rw [Nat.shiftRight_eq_div_pow]; omega)
  simp only [Int.toNat_natCast] at hxor
  have hsw_lt := swiz16_any_lt_256 (xa % 2 ^ 32).toNat (xb % 2 ^ 32).toNat
  set s := ((((xa % 2 ^ 32).toNat &&& 240) ||| ((xb % 2 ^ 32).toNat &&& 15)) ^^^ (((xa % 2 ^ 32).toNat &&& 240) >>> 4))
  have hshl := evalIntRV_shl32_exact (bas := .b) (k := 2) hxor (evalIntRV_const rv env M 2) (by decide) (by positivity) (by omega)
  have hadd := evalIntRV_add32_exact (bas := bas) hshl (evalIntRV_const rv env M off) (by omega) (by omega)
  exact ⟨(s : ℤ) * 2 ^ 2 + off, hadd, by omega, by omega⟩

/-- `off = 0` version of `evalIntRV_swiz16_addr_range`. -/
theorem evalIntRV_swiz16_addr0_range {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} (ha : DefinedRV rv env M a) (hb : DefinedRV rv env M b) :
    let sw := SymTerm.app2 (.ibin .xor ⟨.b, .w32⟩)
      (.app2 (.ibin .or ⟨.b, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) a (.const 240))
        (.app2 (.ibin .and ⟨.b, .w32⟩) b (.const 15)))
      (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) a (.const 240)) (.const 4))
    ∃ v : ℤ, evalIntRV rv env M (.app2 (.shl ⟨.b, .w32⟩) sw (.const 2)) = some v ∧ 0 ≤ v ∧ v < 1024 := by
  obtain ⟨xa, hxa⟩ := ha; obtain ⟨xb, hxb⟩ := hb
  have ha1 := evalIntRV_and32_any (bas := .b) hxa (evalIntRV_const rv env M 240)
  have hb1 := evalIntRV_and32_any (bas := .b) hxb (evalIntRV_const rv env M 15)
  have ha_nat : ((xa % 2 ^ 32).toNat &&& ((240 : ℤ) % 2 ^ 32).toNat) = (xa % 2 ^ 32).toNat &&& 240 := rfl
  have hb_nat : ((xb % 2 ^ 32).toNat &&& ((15 : ℤ) % 2 ^ 32).toNat) = (xb % 2 ^ 32).toNat &&& 15 := rfl
  rw [ha_nat] at ha1; rw [hb_nat] at hb1
  have ha_lt : ((xa % 2 ^ 32).toNat &&& 240) < 256 := lt_of_le_of_lt Nat.and_le_right (by omega)
  have hb_lt : ((xb % 2 ^ 32).toNat &&& 15) < 256 := lt_of_le_of_lt Nat.and_le_right (by omega)
  have hor := evalIntRV_or32 (bas := .b) ha1 hb1 (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by omega)
  simp only [Int.toNat_natCast] at hor
  have hshr := evalIntRV_shr_u32 (k := 4) ha1 (evalIntRV_const rv env M 4) (by decide) (Int.natCast_nonneg _) (by omega)
  have hshr_nat : (((xa % 2 ^ 32).toNat &&& 240 : ℕ) : ℤ) / (2 : ℤ) ^ 4 = ((((xa % 2 ^ 32).toNat &&& 240) >>> 4 : ℕ) : ℤ) := by
    rw [Nat.shiftRight_eq_div_pow]; norm_cast
  rw [hshr_nat] at hshr
  have hxor := evalIntRV_xor32 (bas := .b) hor hshr
    (Int.natCast_nonneg _) (by have := Nat.or_lt_two_pow (n := 8) ha_lt hb_lt; omega)
    (Int.natCast_nonneg _) (by rw [Nat.shiftRight_eq_div_pow]; omega)
  simp only [Int.toNat_natCast] at hxor
  have hsw_lt := swiz16_any_lt_256 (xa % 2 ^ 32).toNat (xb % 2 ^ 32).toNat
  set s := ((((xa % 2 ^ 32).toNat &&& 240) ||| ((xb % 2 ^ 32).toNat &&& 15)) ^^^ (((xa % 2 ^ 32).toNat &&& 240) >>> 4))
  have hshl := evalIntRV_shl32_exact (bas := .b) (k := 2) hxor (evalIntRV_const rv env M 2) (by decide) (by positivity) (by omega)
  exact ⟨(s : ℤ) * 2 ^ 2, hshl, by omega, by omega⟩

/-- Two values in disjoint non-negative intervals `< 2^63` compare unequal under `setp.eq.s64`. -/
theorem evalIntRV_setp_eq_s64_zero_of_disjoint {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x y lo1 hi1 lo2 hi2 : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (hx : lo1 ≤ x ∧ x < hi1) (hy : lo2 ≤ y ∧ y < hi2)
    (h1 : 0 ≤ lo1 ∧ hi1 ≤ 2 ^ 63) (h2 : 0 ≤ lo2 ∧ hi2 ≤ 2 ^ 63)
    (hdisj : hi1 ≤ lo2 ∨ hi2 ≤ lo1) :
    evalIntRV rv env M (.app2 (.setp .eq ⟨.s, .w64⟩) a b) = some 0 := by
  rw [evalIntRV_setp_s64 ha hb, toSigned_w64_of_lt (by omega), toSigned_w64_of_lt (by omega)]
  simp only [Cmp.eval, decide_eq_true_eq]
  congr 1; rw [ite_eq_right_iff]; intro h; omega

/-- Fast `by decide` helper for proving `(binding (p ++ "[" ++ k ++ "]")).isSome = false`. -/
theorem lookup_bracket_none {α : Type} {l : List (String × α)} {p s : String}
    (hall : l.all (fun kv => !(kv.1.toList.take (p ++ "[").length == (p ++ "[").toList)) = true) :
    (List.lookup (p ++ "[" ++ s ++ "]") l).isSome = false := by
  induction l with
  | nil => rfl
  | cons kv tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hne : ((p ++ "[" ++ s ++ "]") == kv.1) = false := by
      rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]
      intro heq
      have htk : (p ++ "[" ++ s ++ "]").toList.take (p ++ "[").length = (p ++ "[").toList := by
        rw [String.append_assoc, String.toList_append]
        exact List.take_left
      rw [heq] at htk
      have h1 := hall.1
      rw [htk] at h1
      simp at h1
    simp only [List.lookup, hne]
    exact ih hall.2

/-- `t &&& 4294967280 = (t / 16) * 16` for `t < 256`. -/
theorem nat_and_neg16_lt256 : ∀ t : Nat, t < 256 → (t &&& 4294967280) = (t / 16) * 16 := by
  intro t ht
  have : ∀ n : Fin 256, (n.val &&& 4294967280) = (n.val / 16) * 16 := by decide
  exact this ⟨t, ht⟩

/-- `t &&& 4294967264 = (t / 32) * 32` for `t < 256`. -/
theorem nat_and_neg32_lt256 : ∀ t : Nat, t < 256 → (t &&& 4294967264) = (t / 32) * 32 := by
  intro t ht
  have : ∀ n : Fin 256, (n.val &&& 4294967264) = (n.val / 32) * 32 := by decide
  exact this ⟨t, ht⟩

/-- Warp-XOR lane stays inside `[0, 256)` and preserves `t / 16` for masks `m ∈ {1, 2, 4, 8}`. -/
theorem xor_lt256_div16 : ∀ t : Nat, t < 256 → ∀ m : Nat, m < 16 →
    (t ^^^ m) < 256 ∧ (t ^^^ m) / 16 = t / 16 := by
  intro t ht m hm
  have : ∀ (n : Fin 256) (k : Fin 16), (n.val ^^^ k.val) < 256 ∧ (n.val ^^^ k.val) / 16 = n.val / 16 := by
    decide
  exact this ⟨t, ht⟩ ⟨m, hm⟩

/-- Warp-XOR lane stays inside `[0, 256)` and preserves `t / 32` for masks `m < 32`. -/
theorem xor_lt256_div32 : ∀ t : Nat, t < 256 → ∀ m : Nat, m < 32 →
    (t ^^^ m) < 256 ∧ (t ^^^ m) / 32 = t / 32 := by
  intro t ht m hm
  have : ∀ (n : Fin 256) (k : Fin 32), (n.val ^^^ k.val) < 256 ∧ (n.val ^^^ k.val) / 32 = n.val / 32 := by
    decide
  exact this ⟨t, ht⟩ ⟨m, hm⟩

/-- Signed 32-bit `max` preserves `[-1, hi)` bounds. -/
theorem max_s32_preserves_bounds {x y hi : ℤ}
    (hx : -1 ≤ toSigned .w32 x ∧ toSigned .w32 x < hi)
    (hy : -1 ≤ toSigned .w32 y ∧ toSigned .w32 y < hi)
    (hhi : hi ≤ 2 ^ 31) :
    let z := max (toSigned .w32 x) (toSigned .w32 y) % 2 ^ 32
    0 ≤ z ∧ z < 2 ^ 32 ∧ -1 ≤ toSigned .w32 z ∧ toSigned .w32 z < hi := by
  dsimp only
  have h1 : -1 ≤ max (toSigned .w32 x) (toSigned .w32 y) := le_max_of_le_left hx.1
  have h2 : max (toSigned .w32 x) (toSigned .w32 y) < hi := max_lt hx.2 hy.2
  have hmod0 : 0 ≤ max (toSigned .w32 x) (toSigned .w32 y) % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
  have hmod1 : max (toSigned .w32 x) (toSigned .w32 y) % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
  refine ⟨hmod0, hmod1, ?_, ?_⟩
  · by_cases hneg : max (toSigned .w32 x) (toSigned .w32 y) < 0
    · have hm : max (toSigned .w32 x) (toSigned .w32 y) = -1 := by omega
      rw [hm]; decide
    · have hm : max (toSigned .w32 x) (toSigned .w32 y) % 2 ^ 32 = max (toSigned .w32 x) (toSigned .w32 y) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hm, toSigned_w32_of_lt (by omega)]; omega
  · by_cases hneg : max (toSigned .w32 x) (toSigned .w32 y) < 0
    · have hm : max (toSigned .w32 x) (toSigned .w32 y) = -1 := by omega
      rw [hm]; have : toSigned .w32 ((-1 : ℤ) % 2 ^ 32) = -1 := by decide
      rw [this]; omega
    · have hm : max (toSigned .w32 x) (toSigned .w32 y) % 2 ^ 32 = max (toSigned .w32 x) (toSigned .w32 y) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hm, toSigned_w32_of_lt (by omega)]; omega

/-- Exact `kBlockM = 16` `sLSE` `swiz16Inv` `SymTerm` builder over an input `SymTerm` `x`. -/
def swiz16InvTerm (x : SymTerm) : SymTerm :=
  let u32 : ITy := ⟨.u, .w32⟩
  let b4 := SymTerm.app2 (.ibin .and u32) (.app2 (.shr u32) x (.const 4)) (.const 1)
  let b0 := SymTerm.app2 (.ibin .xor u32) (.app2 (.ibin .and u32) (.app2 (.shr u32) x (.const 0)) (.const 1)) b4
  let b5 := SymTerm.app2 (.ibin .and u32) (.app2 (.shr u32) x (.const 5)) (.const 1)
  let b1 := SymTerm.app2 (.ibin .xor u32) (.app2 (.ibin .and u32) (.app2 (.shr u32) x (.const 1)) (.const 1)) b5
  let p01 := SymTerm.app2 (.ibin .xor u32) (.app2 (.shl u32) b0 (.const 0)) (.app2 (.shl u32) b1 (.const 1))
  let b6 := SymTerm.app2 (.ibin .and u32) (.app2 (.shr u32) x (.const 6)) (.const 1)
  let b2 := SymTerm.app2 (.ibin .xor u32) (.app2 (.ibin .and u32) (.app2 (.shr u32) x (.const 2)) (.const 1)) b6
  let b7 := SymTerm.app2 (.ibin .and u32) (.app2 (.shr u32) x (.const 7)) (.const 1)
  let b3 := SymTerm.app2 (.ibin .xor u32) (.app2 (.ibin .and u32) (.app2 (.shr u32) x (.const 3)) (.const 1)) b7
  let p03 := SymTerm.app2 (.ibin .xor u32) (.app2 (.ibin .xor u32) p01 (.app2 (.shl u32) b2 (.const 2))) (.app2 (.shl u32) b3 (.const 3))
  let p05 := SymTerm.app2 (.ibin .xor u32) (.app2 (.ibin .xor u32) p03 (.app2 (.shl u32) b4 (.const 4))) (.app2 (.shl u32) b5 (.const 5))
  SymTerm.app2 (.ibin .xor u32) (.app2 (.ibin .xor u32) p05 (.app2 (.shl u32) b6 (.const 6))) (.app2 (.shl u32) b7 (.const 7))

theorem evalIntRV_swiz16Inv_of_eq {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {x : SymTerm} {t : Nat} (hx : evalIntRV rv env M x = some (swiz16 t : ℤ)) (ht : t < 256) :
    evalIntRV rv env M (swiz16InvTerm x) = some (((t % 16) * 16 + t / 16 : ℕ) : ℤ) := by
  have hsw : swiz16 t < 256 := swiz16_lt_256 t ht
  have hbit : ∀ k : Nat, k ≤ 32 →
      evalIntRV rv env M (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) x (.const k)) (.const 1)) =
        some ((((swiz16 t >>> k) &&& 1 : ℕ) : ℤ)) := by
    intro k hk
    have hs := evalIntRV_shr_u32 hx (evalIntRV_const rv env M k) hk (Int.natCast_nonneg _) (by omega)
    have hsn : ((swiz16 t : ℤ) / (2 : ℤ) ^ k) = ((swiz16 t >>> k : ℕ) : ℤ) := by
      rw [Nat.shiftRight_eq_div_pow]; norm_cast
    rw [hsn] at hs
    have ha := evalIntRV_and32_any (bas := .u) hs (evalIntRV_const rv env M 1)
    have hlt : swiz16 t >>> k < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have hmod : (((swiz16 t >>> k : ℕ) : ℤ) % 2 ^ 32).toNat = swiz16 t >>> k := by
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt), Int.toNat_natCast]
    have h1 : ((1 : ℤ) % 2 ^ 32).toNat = 1 := rfl
    rw [hmod, h1] at ha
    exact ha
  have hbxor : ∀ (a b : SymTerm) (u v : Nat),
      u < 2 → v < 2 →
      evalIntRV rv env M a = some (u : ℤ) → evalIntRV rv env M b = some (v : ℤ) →
      evalIntRV rv env M (.app2 (.ibin .xor ⟨.u, .w32⟩) a b) = some (((u ^^^ v : ℕ) : ℤ)) := by
    intro a b u v hu hv ha hb
    simpa [Int.toNat_natCast] using evalIntRV_xor32 (bas := .u) ha hb (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by omega)
  have hshl : ∀ (a : SymTerm) (u k : Nat),
      u < 2 → k < 8 →
      evalIntRV rv env M a = some (u : ℤ) →
      evalIntRV rv env M (.app2 (.shl ⟨.u, .w32⟩) a (.const k)) = some (((u <<< k : ℕ) : ℤ)) := by
    intro a u k hu hk ha
    have hpow : (2 : ℤ) ^ k ≤ 2 ^ 7 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hlt2 : (u : ℤ) * 2 ^ k < 2 ^ 32 := by
      have : (u : ℤ) * 2 ^ k ≤ 1 * 2 ^ 7 := mul_le_mul (by omega) hpow (by positivity) (by norm_num)
      linarith
    have hs := evalIntRV_shl32_exact (bas := .u) (k := k) ha (evalIntRV_const rv env M k) (by omega) (by positivity) hlt2
    rw [hs, Option.some.injEq, Nat.shiftLeft_eq]; push_cast; rfl
  have hlt1 : ∀ k, ((swiz16 t >>> k) &&& 1) < 2 := fun k => lt_of_le_of_lt Nat.and_le_right (by omega)
  have hlt_xor : ∀ u v : Nat, u < 2 → v < 2 → (u ^^^ v) < 2 := fun u v hu hv =>
    Nat.xor_lt_two_pow (n := 1) hu hv
  have hlt_shl : ∀ u k : Nat, u < 2 → k < 8 → (u <<< k) < 256 := fun u k hu hk => by
    rw [Nat.shiftLeft_eq]
    have hpow : 2 ^ k ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
    have : u * 2 ^ k ≤ 1 * 2 ^ 7 := Nat.mul_le_mul (by omega) hpow
    omega
  have hb4 := hbit 4 (by decide); have hb5 := hbit 5 (by decide)
  have hb6 := hbit 6 (by decide); have hb7 := hbit 7 (by decide)
  have hb0 := hbxor _ _ _ _ (hlt1 0) (hlt1 4) (hbit 0 (by decide)) hb4
  have hb1 := hbxor _ _ _ _ (hlt1 1) (hlt1 5) (hbit 1 (by decide)) hb5
  have hb2 := hbxor _ _ _ _ (hlt1 2) (hlt1 6) (hbit 2 (by decide)) hb6
  have hb3 := hbxor _ _ _ _ (hlt1 3) (hlt1 7) (hbit 3 (by decide)) hb7
  set v4 := (swiz16 t >>> 4) &&& 1; set v5 := (swiz16 t >>> 5) &&& 1
  set v6 := (swiz16 t >>> 6) &&& 1; set v7 := (swiz16 t >>> 7) &&& 1
  set v0 := ((swiz16 t >>> 0) &&& 1) ^^^ v4; set v1 := ((swiz16 t >>> 1) &&& 1) ^^^ v5
  set v2 := ((swiz16 t >>> 2) &&& 1) ^^^ v6; set v3 := ((swiz16 t >>> 3) &&& 1) ^^^ v7
  have hv0 : v0 < 2 := hlt_xor _ _ (hlt1 0) (hlt1 4)
  have hv1 : v1 < 2 := hlt_xor _ _ (hlt1 1) (hlt1 5)
  have hv2 : v2 < 2 := hlt_xor _ _ (hlt1 2) (hlt1 6)
  have hv3 : v3 < 2 := hlt_xor _ _ (hlt1 3) (hlt1 7)
  have hv4 : v4 < 2 := hlt1 4; have hv5 : v5 < 2 := hlt1 5
  have hv6 : v6 < 2 := hlt1 6; have hv7 : v7 < 2 := hlt1 7
  have hs0 := hshl _ v0 0 hv0 (by decide) hb0
  have hs1 := hshl _ v1 1 hv1 (by decide) hb1
  have hs2 := hshl _ v2 2 hv2 (by decide) hb2
  have hs3 := hshl _ v3 3 hv3 (by decide) hb3
  have hs4 := hshl _ v4 4 hv4 (by decide) hb4
  have hs5 := hshl _ v5 5 hv5 (by decide) hb5
  have hs6 := hshl _ v6 6 hv6 (by decide) hb6
  have hs7 := hshl _ v7 7 hv7 (by decide) hb7
  have hx01 : (v0 <<< 0) ^^^ (v1 <<< 1) < 256 := Nat.xor_lt_two_pow (n := 8) (hlt_shl v0 0 hv0 (by decide)) (hlt_shl v1 1 hv1 (by decide))
  have hx02 : ((v0 <<< 0) ^^^ (v1 <<< 1)) ^^^ (v2 <<< 2) < 256 := Nat.xor_lt_two_pow (n := 8) hx01 (hlt_shl v2 2 hv2 (by decide))
  have hx03 : (((v0 <<< 0) ^^^ (v1 <<< 1)) ^^^ (v2 <<< 2)) ^^^ (v3 <<< 3) < 256 := Nat.xor_lt_two_pow (n := 8) hx02 (hlt_shl v3 3 hv3 (by decide))
  have hx04 : ((((v0 <<< 0) ^^^ (v1 <<< 1)) ^^^ (v2 <<< 2)) ^^^ (v3 <<< 3)) ^^^ (v4 <<< 4) < 256 := Nat.xor_lt_two_pow (n := 8) hx03 (hlt_shl v4 4 hv4 (by decide))
  have hx05 : (((((v0 <<< 0) ^^^ (v1 <<< 1)) ^^^ (v2 <<< 2)) ^^^ (v3 <<< 3)) ^^^ (v4 <<< 4)) ^^^ (v5 <<< 5) < 256 := Nat.xor_lt_two_pow (n := 8) hx04 (hlt_shl v5 5 hv5 (by decide))
  have hx06 : ((((((v0 <<< 0) ^^^ (v1 <<< 1)) ^^^ (v2 <<< 2)) ^^^ (v3 <<< 3)) ^^^ (v4 <<< 4)) ^^^ (v5 <<< 5)) ^^^ (v6 <<< 6) < 256 := Nat.xor_lt_two_pow (n := 8) hx05 (hlt_shl v6 6 hv6 (by decide))
  have hp01 := evalIntRV_xor32 (bas := .u) hs0 hs1 (Int.natCast_nonneg _) (by have := hlt_shl v0 0 hv0 (by decide); omega) (Int.natCast_nonneg _) (by have := hlt_shl v1 1 hv1 (by decide); omega)
  simp only [Int.toNat_natCast] at hp01
  have hp02 := evalIntRV_xor32 (bas := .u) hp01 hs2 (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by have := hlt_shl v2 2 hv2 (by decide); omega)
  simp only [Int.toNat_natCast] at hp02
  have hp03 := evalIntRV_xor32 (bas := .u) hp02 hs3 (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by have := hlt_shl v3 3 hv3 (by decide); omega)
  simp only [Int.toNat_natCast] at hp03
  have hp04 := evalIntRV_xor32 (bas := .u) hp03 hs4 (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by have := hlt_shl v4 4 hv4 (by decide); omega)
  simp only [Int.toNat_natCast] at hp04
  have hp05 := evalIntRV_xor32 (bas := .u) hp04 hs5 (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by have := hlt_shl v5 5 hv5 (by decide); omega)
  simp only [Int.toNat_natCast] at hp05
  have hp06 := evalIntRV_xor32 (bas := .u) hp05 hs6 (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by have := hlt_shl v6 6 hv6 (by decide); omega)
  simp only [Int.toNat_natCast] at hp06
  have hp07 := evalIntRV_xor32 (bas := .u) hp06 hs7 (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by have := hlt_shl v7 7 hv7 (by decide); omega)
  simp only [Int.toNat_natCast, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hp07
  have hinv := swiz16Inv_swiz16 t ht
  dsimp only [swiz16InvTerm]
  rw [hp07, Option.some.injEq]
  exact_mod_cast hinv

theorem definedRV_swiz16Inv {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {x : SymTerm} (hx : DefinedRV rv env M x) : DefinedRV rv env M (swiz16InvTerm x) := by
  have hbit : ∀ k : ℤ, DefinedRV rv env M (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) x (.const k)) (.const 1)) :=
    fun k => definedRV_ibin_total ⟨.u, .w32⟩ (by simp) (definedRV_shr ⟨.u, .w32⟩ hx (definedRV_const rv env M k)) (definedRV_const rv env M 1)
  have hbx : ∀ k1 k2 : ℤ,
      DefinedRV rv env M (.app2 (.ibin .xor ⟨.u, .w32⟩)
        (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) x (.const k1)) (.const 1))
        (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) x (.const k2)) (.const 1))) :=
    fun k1 k2 => definedRV_ibin_total ⟨.u, .w32⟩ (by simp) (hbit k1) (hbit k2)
  have hs : ∀ {a : SymTerm} (k : ℤ), DefinedRV rv env M a →
      DefinedRV rv env M (.app2 (.shl ⟨.u, .w32⟩) a (.const k)) :=
    fun k ha => definedRV_shl ⟨.u, .w32⟩ ha (definedRV_const rv env M k)
  have hx2 : ∀ {a b : SymTerm}, DefinedRV rv env M a → DefinedRV rv env M b →
      DefinedRV rv env M (.app2 (.ibin .xor ⟨.u, .w32⟩) a b) :=
    fun ha hb => definedRV_ibin_total ⟨.u, .w32⟩ (by simp) ha hb
  dsimp only [swiz16InvTerm]
  exact hx2 (hx2 (hx2 (hx2 (hx2 (hx2 (hx2
    (hs 0 (hbx 0 4)) (hs 1 (hbx 1 5))) (hs 2 (hbx 2 6))) (hs 3 (hbx 3 7)))
    (hs 4 (hbit 4))) (hs 5 (hbit 5))) (hs 6 (hbit 6))) (hs 7 (hbit 7))

theorem evalIntRV_swiz16_shr_sub {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {addr : SymTerm} {t : Nat} {off : ℤ}
    (ha : evalIntRV rv env M addr = some ((swiz16 t : ℤ) * 4 + off)) (ht : t < 256)
    (hoff0 : 0 ≤ off) (hoff1 : off + 1024 < 2 ^ 32) :
    evalIntRV rv env M (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨bas, .w32⟩) addr (.const off)) (.const 2)) =
      some (swiz16 t : ℤ) := by
  have hsw := swiz16_lt_256 t ht
  have hsub := evalIntRV_sub32 (bas := bas) ha (evalIntRV_const rv env M off)
  have hsub_eq : ((swiz16 t : ℤ) * 4 + off - off) % 2 ^ 32 = (swiz16 t : ℤ) * 4 := by omega
  rw [hsub_eq] at hsub
  have hshr := evalIntRV_shr_u32 (k := 2) hsub (evalIntRV_const rv env M 2) (by decide) (by omega) (by omega)
  rw [hshr]; congr 1; omega

theorem evalIntRV_swiz16_shr0 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {addr : SymTerm} {t : Nat}
    (ha : evalIntRV rv env M addr = some ((swiz16 t : ℤ) * 4)) (ht : t < 256) :
    evalIntRV rv env M (.app2 (.shr ⟨.u, .w32⟩) addr (.const 2)) = some (swiz16 t : ℤ) := by
  have hsw := swiz16_lt_256 t ht
  have hshr := evalIntRV_shr_u32 (k := 2) ha (evalIntRV_const rv env M 2) (by decide) (by omega) (by omega)
  rw [hshr]; congr 1; omega

theorem evalIntRV_swiz16_adj_lt256 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tc : SymTerm} {v : Nat} (htc : evalIntRV rv env M tc = some (v : ℤ)) (hv : v < 256) :
    evalIntRV rv env M (.app2 (.ibin .add ⟨.s, .w32⟩) tc
      (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tc (.const 31)) (.const 28))) = some (v : ℤ) := by
  have hs1 := evalIntRV_shr_s32_of_lt (k := 31) htc (evalIntRV_const rv env M 31) (by decide) (by omega) (by omega)
  have hz1 : (v : ℤ) / 2 ^ 31 = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [hz1] at hs1
  have hs2 := evalIntRV_shr_u32 (k := 28) hs1 (evalIntRV_const rv env M 28) (by decide) (by omega) (by omega)
  have hz2 : (0 : ℤ) / 2 ^ 28 = 0 := by norm_num
  rw [hz2] at hs2
  have ha := evalIntRV_add32_exact (bas := .s) htc hs2 (by omega) (by omega)
  simpa using ha

theorem evalIntRV_swiz16_row_local {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tc tadj : SymTerm} {t : Nat}
    (htc : evalIntRV rv env M tc = some (((t % 16) * 16 + t / 16 : ℕ) : ℤ))
    (hadj : evalIntRV rv env M tadj = some (((t % 16) * 16 + t / 16 : ℕ) : ℤ)) (ht : t < 256) :
    evalIntRV rv env M (.app2 (.ibin .sub ⟨.s, .w32⟩) tc (.app2 (.ibin .and ⟨.b, .w32⟩) tadj (.const 4294967280))) =
      some ((t / 16 : ℕ) : ℤ) := by
  set tw := (t % 16) * 16 + t / 16
  have htw : tw < 256 := by dsimp only [tw]; omega
  have hand := evalIntRV_and32_any (bas := .b) hadj (evalIntRV_const rv env M 4294967280)
  have htw_mod : ((tw : ℤ) % 2 ^ 32).toNat = tw := by
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  have hm_mod : ((4294967280 : ℤ) % 2 ^ 32).toNat = 4294967280 := by decide
  rw [htw_mod, hm_mod, nat_and_neg16_lt256 tw htw] at hand
  have hsub := evalIntRV_sub32 (bas := .s) htc hand
  rw [hsub, Option.some.injEq]
  have hdiv : tw / 16 = t % 16 := by dsimp only [tw]; omega
  rw [hdiv]; dsimp only [tw]; omega

theorem evalIntRV_swiz16_split_local0 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tadj : SymTerm} {t : Nat}
    (hadj : evalIntRV rv env M tadj = some (((t % 16) * 16 + t / 16 : ℕ) : ℤ)) (ht : t < 256) :
    evalIntRV rv env M (.app2 (.shr ⟨.s, .w32⟩) tadj (.const 4)) = some ((t % 16 : ℕ) : ℤ) := by
  have hs := evalIntRV_shr_s32_of_lt (k := 4) hadj (evalIntRV_const rv env M 4) (by decide) (by omega) (by omega)
  rw [hs, Option.some.injEq]; omega

theorem evalIntRV_swiz16_split_local_off {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tadj : SymTerm} {t k16 : Nat}
    (hadj : evalIntRV rv env M tadj = some (((t % 16) * 16 + t / 16 : ℕ) : ℤ)) (ht : t < 256)
    (hk : k16 < 2 ^ 30) :
    evalIntRV rv env M (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tadj (.const 4)) (.const (k16 : ℤ))) =
      some (((t % 16 + k16 : ℕ) : ℤ)) := by
  have hs := evalIntRV_swiz16_split_local0 hadj ht
  have ha := evalIntRV_add32_exact (bas := .s) hs (evalIntRV_const rv env M k16) (by omega) (by omega)
  rw [ha, Option.some.injEq]; push_cast; rfl

theorem evalIntRV_swiz16_fwd_match {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tadj tc : SymTerm} {t : Nat}
    (hadj : evalIntRV rv env M tadj = some (((t % 16) * 16 + t / 16 : ℕ) : ℤ))
    (htc : evalIntRV rv env M tc = some (((t % 16) * 16 + t / 16 : ℕ) : ℤ)) (ht : t < 256) :
    evalIntRV rv env M
      (.app2 (.ibin .xor ⟨.b, .w32⟩)
        (.app2 (.ibin .or ⟨.b, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) tadj (.const 240))
          (.app2 (.ibin .and ⟨.b, .w32⟩) tc (.const 15)))
        (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) tadj (.const 240)) (.const 4))) =
      some (swiz16 t : ℤ) := by
  set tw := (t % 16) * 16 + t / 16
  have htw : tw < 256 := by dsimp only [tw]; omega
  have htw_mod : ((tw : ℤ) % 2 ^ 32).toNat = tw := by
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  have ha1 := evalIntRV_and32_any (bas := .b) hadj (evalIntRV_const rv env M 240)
  have hb1 := evalIntRV_and32_any (bas := .b) htc (evalIntRV_const rv env M 15)
  have hm240 : ((240 : ℤ) % 2 ^ 32).toNat = 240 := rfl
  have hm15 : ((15 : ℤ) % 2 ^ 32).toNat = 15 := rfl
  rw [htw_mod, hm240] at ha1; rw [htw_mod, hm15] at hb1
  have ha_lt : (tw &&& 240) < 256 := lt_of_le_of_lt Nat.and_le_right (by omega)
  have hb_lt : (tw &&& 15) < 256 := lt_of_le_of_lt Nat.and_le_right (by omega)
  have hor := evalIntRV_or32 (bas := .b) ha1 hb1 (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by omega)
  simp only [Int.toNat_natCast] at hor
  have hshr := evalIntRV_shr_u32 (k := 4) ha1 (evalIntRV_const rv env M 4) (by decide) (Int.natCast_nonneg _) (by omega)
  have hshr_nat : (((tw &&& 240 : ℕ) : ℤ) / (2 : ℤ) ^ 4) = (((tw &&& 240) >>> 4 : ℕ) : ℤ) := by
    rw [Nat.shiftRight_eq_div_pow]; norm_cast
  rw [hshr_nat] at hshr
  have hxor := evalIntRV_xor32 (bas := .b) hor hshr
    (Int.natCast_nonneg _) (by have := Nat.or_lt_two_pow (n := 8) ha_lt hb_lt; omega)
    (Int.natCast_nonneg _) (by rw [Nat.shiftRight_eq_div_pow]; omega)
  simp only [Int.toNat_natCast] at hxor
  rw [hxor, Option.some.injEq]
  exact_mod_cast swiz16_fwd_of_tw t ht

/-- Unconditional 0-collapse of a non-matching `sLSE` `base = (t_act && (cond && eq)) || (eq_tid && (cond && eq))`. -/
theorem evalIntRV_sLSE_base_zero {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    (t_act cond : SymTerm) {eq_addr : SymTerm} (eq_tid : SymTerm)
    (heq0 : evalIntRV rv env M eq_addr = some 0) :
    let raw := SymTerm.app2 (.pbin .and) cond eq_addr
    evalIntRV rv env M
      (.app2 (.pbin .or) (.app2 (.pbin .and) t_act raw) (.app2 (.pbin .and) eq_tid raw)) = some 0 := by
  have hraw : evalIntRV rv env M (.app2 (.pbin .and) cond eq_addr) = some 0 :=
    evalIntRV_pbin_and_right0 heq0
  dsimp only
  rw [evalIntRV_pbin_or (evalIntRV_pbin_and_right0 hraw)
    (evalIntRV_pbin_and_right0 hraw)]; rfl

theorem evalIntRV_pbin_and_left0_ex {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} (b : SymTerm) (ha : evalIntRV rv env M a = some 0) :
    evalIntRV rv env M (.app2 (.pbin .and) a b) = some 0 :=
  evalIntRV_pbin_and_left0 ha

theorem evalIntRV_pbin_and_right0_ex {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    (a : SymTerm) {b : SymTerm} (hb : evalIntRV rv env M b = some 0) :
    evalIntRV rv env M (.app2 (.pbin .and) a b) = some 0 :=
  evalIntRV_pbin_and_right0 hb

theorem evalIntRV_pbin_or_left_ex {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} (b : SymTerm) (ha : evalIntRV rv env M a = some 1) :
    evalIntRV rv env M (.app2 (.pbin .or) a b) = some 1 :=
  evalIntRV_pbin_or_left ha

theorem evalIntRV_swiz16_eq_zero_off {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    (bas : Basic) {a b addr_k : SymTerm} {off_j ak lo_k : ℤ}
    (ha : DefinedRV rv env M a) (hb : DefinedRV rv env M b)
    (hak : evalIntRV rv env M addr_k = some ak)
    (hak_lo : lo_k ≤ ak) (hak_hi : ak < lo_k + 1024)
    (hlo0 : 0 ≤ lo_k) (hlo1 : lo_k + 1024 ≤ 2 ^ 63)
    (hoff0 : 0 ≤ off_j) (hoff1 : off_j + 1024 < 2 ^ 32)
    (hdisj : off_j + 1024 ≤ lo_k ∨ lo_k + 1024 ≤ off_j) :
    let sw := SymTerm.app2 (.ibin .xor ⟨.b, .w32⟩)
      (.app2 (.ibin .or ⟨.b, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) a (.const 240))
        (.app2 (.ibin .and ⟨.b, .w32⟩) b (.const 15)))
      (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) a (.const 240)) (.const 4))
    evalIntRV rv env M (.app2 (.setp .eq ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨bas, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) sw (.const 2)) (.const off_j)) addr_k) = some 0 := by
  obtain ⟨v, hv, hv0, hv1⟩ := evalIntRV_swiz16_addr_range (bas := bas) ha hb hoff0 hoff1
  exact evalIntRV_setp_eq_s64_zero_of_disjoint hv hak ⟨hv0, hv1⟩ ⟨hak_lo, hak_hi⟩
    ⟨hoff0, by omega⟩ ⟨hlo0, hlo1⟩ hdisj

theorem evalIntRV_swiz16_eq_zero_0 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b addr_k : SymTerm} {ak lo_k : ℤ}
    (ha : DefinedRV rv env M a) (hb : DefinedRV rv env M b)
    (hak : evalIntRV rv env M addr_k = some ak)
    (hak_lo : lo_k ≤ ak) (hak_hi : ak < lo_k + 1024)
    (hlo_ge : 1024 ≤ lo_k) (hlo1 : lo_k + 1024 ≤ 2 ^ 63) :
    let sw := SymTerm.app2 (.ibin .xor ⟨.b, .w32⟩)
      (.app2 (.ibin .or ⟨.b, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) a (.const 240))
        (.app2 (.ibin .and ⟨.b, .w32⟩) b (.const 15)))
      (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) a (.const 240)) (.const 4))
    evalIntRV rv env M (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.shl ⟨.b, .w32⟩) sw (.const 2)) addr_k) = some 0 := by
  obtain ⟨v, hv, hv0, hv1⟩ := evalIntRV_swiz16_addr0_range ha hb
  exact evalIntRV_setp_eq_s64_zero_of_disjoint hv hak ⟨hv0, hv1⟩ ⟨hak_lo, hak_hi⟩
    ⟨by omega, by omega⟩ ⟨by omega, hlo1⟩ (Or.inl hlo_ge)

theorem evalIntRV_swiz16_eq_one_off {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tadj tc addr_k : SymTerm} {bas : Basic} {t : Nat} {off : ℤ}
    (hadj : evalIntRV rv env M tadj = some (((t % 16) * 16 + t / 16 : ℕ) : ℤ))
    (htc : evalIntRV rv env M tc = some (((t % 16) * 16 + t / 16 : ℕ) : ℤ))
    (hak : evalIntRV rv env M addr_k = some ((swiz16 t : ℤ) * 4 + off)) (ht : t < 256)
    (hoff0 : 0 ≤ off) (hoff1 : off + 1024 < 2 ^ 32) :
    let sw := SymTerm.app2 (.ibin .xor ⟨.b, .w32⟩)
      (.app2 (.ibin .or ⟨.b, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) tadj (.const 240))
        (.app2 (.ibin .and ⟨.b, .w32⟩) tc (.const 15)))
      (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) tadj (.const 240)) (.const 4))
    evalIntRV rv env M (.app2 (.setp .eq ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨bas, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) sw (.const 2)) (.const off)) addr_k) = some 1 := by
  have hsw_lt := swiz16_lt_256 t ht
  have hsw := evalIntRV_swiz16_fwd_match hadj htc ht
  have hshl := evalIntRV_shl32_exact (bas := .b) (k := 2) hsw (evalIntRV_const rv env M 2) (by decide) (by omega) (by omega)
  have hadd := evalIntRV_add32_exact (bas := bas) hshl (evalIntRV_const rv env M off) (by omega) (by omega)
  have heq := evalIntRV_setp_s64 (c := .eq) hadd hak
  have hval : (swiz16 t : ℤ) * 2 ^ 2 + off = (swiz16 t : ℤ) * 4 + off := by ring
  rw [hval, toSigned_w64_of_lt (by omega)] at heq
  simpa [Cmp.eval] using heq

theorem evalIntRV_swiz16_eq_one_0 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tadj tc addr_k : SymTerm} {t : Nat}
    (hadj : evalIntRV rv env M tadj = some (((t % 16) * 16 + t / 16 : ℕ) : ℤ))
    (htc : evalIntRV rv env M tc = some (((t % 16) * 16 + t / 16 : ℕ) : ℤ))
    (hak : evalIntRV rv env M addr_k = some ((swiz16 t : ℤ) * 4)) (ht : t < 256) :
    let sw := SymTerm.app2 (.ibin .xor ⟨.b, .w32⟩)
      (.app2 (.ibin .or ⟨.b, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) tadj (.const 240))
        (.app2 (.ibin .and ⟨.b, .w32⟩) tc (.const 15)))
      (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) tadj (.const 240)) (.const 4))
    evalIntRV rv env M (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.shl ⟨.b, .w32⟩) sw (.const 2)) addr_k) = some 1 := by
  have hsw_lt := swiz16_lt_256 t ht
  have hsw := evalIntRV_swiz16_fwd_match hadj htc ht
  have hshl := evalIntRV_shl32_exact (bas := .b) (k := 2) hsw (evalIntRV_const rv env M 2) (by decide) (by omega) (by omega)
  have heq := evalIntRV_setp_s64 (c := .eq) hshl hak
  have hval : (swiz16 t : ℤ) * 2 ^ 2 = (swiz16 t : ℤ) * 4 := by ring
  rw [hval, toSigned_w64_of_lt (by omega)] at heq
  simpa [Cmp.eval] using heq

theorem evalIntRV_swiz16_eq_one_0_shl {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tadj tc addr_k : SymTerm} {t : Nat}
    (hadj : evalIntRV rv env M tadj = some (((t % 16) * 16 + t / 16 : ℕ) : ℤ))
    (htc : evalIntRV rv env M tc = some (((t % 16) * 16 + t / 16 : ℕ) : ℤ))
    (hak : evalIntRV rv env M addr_k = some ((swiz16 t : ℤ) * 4)) (ht : t < 256) :
    let t111 := SymTerm.app2 (.ibin .and ⟨.b, .w32⟩)
      (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tadj (.const 4)) (.const 4)) (.const 240)
    let sw := SymTerm.app2 (.ibin .xor ⟨.b, .w32⟩)
      (.app2 (.ibin .or ⟨.b, .w32⟩) t111 (.app2 (.ibin .and ⟨.b, .w32⟩) tc (.const 15)))
      (.app2 (.shr ⟨.u, .w32⟩) t111 (.const 4))
    evalIntRV rv env M (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.shl ⟨.b, .w32⟩) sw (.const 2)) addr_k) = some 1 := by
  have hlt16 : t % 16 < 16 := Nat.mod_lt _ (by decide)
  have hdiv16 : t / 16 < 16 := by omega
  have hshr4 : evalIntRV rv env M (.app2 (.shr ⟨.s, .w32⟩) tadj (.const 4)) = some ((t % 16 : ℕ) : ℤ) := by
    have h := evalIntRV_shr_s32_of_lt (k := 4) hadj (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
    rw [h, Option.some.injEq]; omega
  have hshl4 := evalIntRV_shl32_exact (bas := .b) (k := 4) hshr4 (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
  have hand1 : evalIntRV rv env M (.app2 (.ibin .and ⟨.b, .w32⟩)
      (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tadj (.const 4)) (.const 4)) (.const 240)) =
      some (((t % 16) * 16 : ℕ) : ℤ) := by
    have h := evalIntRV_and32 (bas := .b) hshl4 (evalIntRV_const _ _ _ 240) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]
    have hd : ∀ a : Fin 16, (a.val * 16) &&& 240 = a.val * 16 := by decide
    have h1 : (((t % 16 : ℕ) : ℤ) * 2 ^ 4).toNat = (t % 16) * 16 := by omega
    rw [h1, show (240 : ℤ).toNat = 240 from rfl, hd ⟨t % 16, hlt16⟩]
  have hand2 : evalIntRV rv env M (.app2 (.ibin .and ⟨.b, .w32⟩) tc (.const 15)) = some ((t / 16 : ℕ) : ℤ) := by
    have h := evalIntRV_and32 (bas := .b) htc (evalIntRV_const _ _ _ 15) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]
    have hd : ∀ n : Fin 256, ((n.val % 16) * 16 + n.val / 16) &&& 15 = n.val / 16 := by decide
    rw [Int.toNat_natCast, show (15 : ℤ).toNat = 15 from rfl, hd ⟨t, ht⟩]
  have hor := evalIntRV_or32 (bas := .b) hand1 hand2 (by omega) (by omega) (by omega) (by omega)
  have hshr : evalIntRV rv env M (.app2 (.shr ⟨.u, .w32⟩)
      (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tadj (.const 4)) (.const 4)) (.const 240))
      (.const 4)) = some ((t % 16 : ℕ) : ℤ) := by
    have h := evalIntRV_shr_u32 (k := 4) hand1 (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
    rw [h, Option.some.injEq]; omega
  have hhor_lt : ((t % 16) * 16 ||| t / 16) < 256 := by
    have hd : ∀ n : Fin 256, ((n.val % 16) * 16 ||| n.val / 16) < 256 := by decide
    exact hd ⟨t, ht⟩
  have hsw : evalIntRV rv env M
      (.app2 (.ibin .xor ⟨.b, .w32⟩)
        (.app2 (.ibin .or ⟨.b, .w32⟩)
          (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tadj (.const 4)) (.const 4)) (.const 240))
          (.app2 (.ibin .and ⟨.b, .w32⟩) tc (.const 15)))
        (.app2 (.shr ⟨.u, .w32⟩)
          (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tadj (.const 4)) (.const 4)) (.const 240))
          (.const 4))) = some (swiz16 t : ℤ) := by
    have h := evalIntRV_xor32 (bas := .b) hor hshr (by omega) (by rw [Int.toNat_natCast, Int.toNat_natCast]; omega) (by omega) (by omega)
    rw [h, Option.some.injEq]
    have hd : ∀ n : Fin 256, (((n.val % 16) * 16 ||| n.val / 16) ^^^ (n.val % 16)) = swiz16 n.val := by decide
    rw [Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast, hd ⟨t, ht⟩]
  have hsw_lt := swiz16_lt_256 t ht
  have hshl := evalIntRV_shl32_exact (bas := .b) (k := 2) hsw (evalIntRV_const rv env M 2) (by decide) (by omega) (by omega)
  have heq := evalIntRV_setp_s64 (c := .eq) hshl hak
  have hval : (swiz16 t : ℤ) * 2 ^ 2 = (swiz16 t : ℤ) * 4 := by ring
  rw [hval, toSigned_w64_of_lt (by omega)] at heq
  simpa [Cmp.eval] using heq

theorem evalIntRV_pbin_and_ones {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} (ha : evalIntRV rv env M a = some 1) (hb : evalIntRV rv env M b = some 1) :
    evalIntRV rv env M (.app2 (.pbin .and) a b) = some 1 := by
  rw [evalIntRV_pbin_and ha hb]; rfl

theorem evalIntRV_pnot_zero {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} (ha : evalIntRV rv env M a = some 0) :
    evalIntRV rv env M (.app1 .pnot a) = some 1 := by
  rw [evalIntRV_pnot ha]; rfl

theorem evalIntRV_pnot_one {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} (ha : evalIntRV rv env M a = some 1) :
    evalIntRV rv env M (.app1 .pnot a) = some 0 := by
  rw [evalIntRV_pnot ha]; rfl

theorem evalIntRV_sLSE_base_match_one {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {t_act cond eq_addr : SymTerm} (eq_tid : SymTerm)
    (ht : evalIntRV rv env M t_act = some 1)
    (hcond : evalIntRV rv env M cond = some 1)
    (heq : evalIntRV rv env M eq_addr = some 1) :
    let raw := SymTerm.app2 (.pbin .and) cond eq_addr
    evalIntRV rv env M
      (.app2 (.pbin .or) (.app2 (.pbin .and) t_act raw) (.app2 (.pbin .and) eq_tid raw)) = some 1 :=
  evalIntRV_pbin_or_left (evalIntRV_pbin_and_ones ht (evalIntRV_pbin_and_ones hcond heq))

theorem evalIntRV_sLSE_base_match_zero {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    (t_act : SymTerm) {cond : SymTerm} (eq_addr eq_tid : SymTerm)
    (hcond : evalIntRV rv env M cond = some 0) :
    let raw := SymTerm.app2 (.pbin .and) cond eq_addr
    evalIntRV rv env M
      (.app2 (.pbin .or) (.app2 (.pbin .and) t_act raw) (.app2 (.pbin .and) eq_tid raw)) = some 0 := by
  have hraw : evalIntRV rv env M (.app2 (.pbin .and) cond eq_addr) = some 0 :=
    evalIntRV_pbin_and_left0 hcond
  dsimp only
  rw [evalIntRV_pbin_or (evalIntRV_pbin_and_right0 hraw)
    (evalIntRV_pbin_and_right0 hraw)]; rfl

theorem evalIntRV_sLSE_row_ok {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {t_act t_rowbase t_rowloc t_maxidx : SymTerm} {rb rl mx : ℤ}
    (hact : evalIntRV rv env M t_act = some 1)
    (hrb : evalIntRV rv env M t_rowbase = some rb)
    (hrl : evalIntRV rv env M t_rowloc = some rl)
    (hmx : evalIntRV rv env M t_maxidx = some mx)
    (hnn : 0 ≤ rb + rl) (hlt : rb + rl < mx) (hmx_lt : mx < 2 ^ 31) :
    evalIntRV rv env M (.app2 (.pbin .and) t_act
      (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t_rowbase t_rowloc) t_maxidx))) = some 1 := by
  have hadd := evalIntRV_add32_exact (bas := .s) hrb hrl hnn (by omega)
  have hge := evalIntRV_setp_s32 (c := .ge) hadd hmx
  rw [toSigned_w32_of_lt (by omega), toSigned_w32_of_lt hmx_lt] at hge
  have hge0 : evalIntRV rv env M (.app2 (.setp .ge ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t_rowbase t_rowloc) t_maxidx) = some 0 := by
    simpa [Cmp.eval, show ¬(rb + rl ≥ mx) by omega] using hge
  exact evalIntRV_pbin_and_ones hact (evalIntRV_pnot_zero hge0)

theorem evalIntRV_sLSE_tc_lt256 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tc : SymTerm} {v : Nat} (htc : evalIntRV rv env M tc = some (v : ℤ)) (hv : v < 256) :
    evalIntRV rv env M (.app2 (.setp .lt ⟨.u, .w64⟩) tc (.const 256)) = some 1 := by
  have hc := evalIntRV_setp_u64 (c := .lt) htc (evalIntRV_const rv env M 256)
  simpa [Cmp.eval, hv] using hc

theorem evalIntRV_sLSE_split_lt_true {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {ts tns : SymTerm} {s ns : ℤ}
    (hs : evalIntRV rv env M ts = some s) (hns : evalIntRV rv env M tns = some ns)
    (hs0 : 0 ≤ s) (hsl : s < 2 ^ 31) (hns0 : 0 ≤ ns) (hnsl : ns < 2 ^ 31) (hlt : s < ns) :
    evalIntRV rv env M (.app2 (.setp .lt ⟨.s, .w32⟩) ts tns) = some 1 := by
  have hc := evalIntRV_setp_s32 (c := .lt) hs hns
  rw [toSigned_w32_of_lt hsl, toSigned_w32_of_lt hnsl] at hc
  simpa [Cmp.eval, hlt] using hc

theorem evalIntRV_sLSE_split_lt_false {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {ts tns : SymTerm} {s ns : ℤ}
    (hs : evalIntRV rv env M ts = some s) (hns : evalIntRV rv env M tns = some ns)
    (hs0 : 0 ≤ s) (hsl : s < 2 ^ 31) (hns0 : 0 ≤ ns) (hnsl : ns < 2 ^ 31) (hge : ns ≤ s) :
    evalIntRV rv env M (.app2 (.setp .lt ⟨.s, .w32⟩) ts tns) = some 0 := by
  have hc := evalIntRV_setp_s32 (c := .lt) hs hns
  rw [toSigned_w32_of_lt hsl, toSigned_w32_of_lt hnsl] at hc
  simpa [Cmp.eval, show ¬(s < ns) by omega] using hc

/-- Single `selp` step in `sLSE` read chain: false guard skips to `rest`. -/
theorem evalRunVal_selp_skip {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {g : SymTerm} (v : SymTerm) {rest : SymTerm} {res : Val 𝕜}
    (hg : evalIntRV rv env M g = some 0) (hr : evalRunVal rv env M rest = some res) :
    evalRunVal rv env M (.app3 .selp g v rest) = some res := by
  rw [evalRunVal_selp_false hg (by decide)]; exact hr

/-- Single `selp` step in `sLSE` read chain: true guard takes `v`. -/
theorem evalRunVal_selp_take {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {g v : SymTerm} (rest : SymTerm) {res : Val 𝕜}
    (hg : evalIntRV rv env M g = some 1) (hv : evalRunVal rv env M v = some res) :
    evalRunVal rv env M (.app3 .selp g v rest) = some res := by
  rw [evalRunVal_selp_true hg]; exact hv

/-- Evaluate `lseAccum` `initCell` address (order `((h*st2 + bMem*st3) + i) + s*st1`) via `EvalModRV 64`. -/
theorem evalIntRV_lse_accum_addr_hbis {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : Nat} (he : EnvAgrees L cid t env)
    {t19 trowloc t34 tbmem tsplit : SymTerm} {rb rl seq bMem s : ℤ}
    (hp72 : MemRead.load L.param 72 .w64 = some (.int (paramInt L 72 .w64)))
    (hp96 : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64)))
    (hp104 : MemRead.load L.param 104 .w64 = some (.int (paramInt L 104 .w64)))
    (h19 : evalIntRV rv env M t19 = some rb)
    (hrl : evalIntRV rv env M trowloc = some rl)
    (h34 : evalIntRV rv env M t34 = some seq)
    (hbmem : EvalModRV 64 rv env M tbmem (bMem * signedBits .w64 (paramInt L 112 .w64)))
    (hs : evalIntRV rv env M tsplit = some s)
    (hrow0 : 0 ≤ rb + rl) (hrowl : rb + rl < 2 ^ 31)
    (hseq_pos : 0 < seq) (hs0 : 0 ≤ s) (hsl : s < 2 ^ 31) :
    let row32 := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) t19 trowloc
    let rowS := SymTerm.app3 .selp (.app2 (.zcmp .le) (.const 2147483648) row32)
      (.app2 (.zbin .sub .int) row32 (.const 4294967296)) row32
    let hTerm := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 104 .w64))
      (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .ediv .int) rowS t34))
    let iTerm := SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) rowS t34)
    let sTerm := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 96 .w64))
      (.app1 (.cvt true .w32 true .w64 .w64) tsplit)
    let idxSum := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) hTerm tbmem) iTerm) sTerm
    evalIntRV rv env M (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 72 .w64))
      (.app2 (.shl ⟨.b, .w64⟩) idxSum (.const 2))) =
      some ((paramInt L 72 .w64 +
        (s * signedBits .w64 (paramInt L 96 .w64) +
         ((rb + rl) / seq) * signedBits .w64 (paramInt L 104 .w64) +
         ((rb + rl) % seq) +
         bMem * signedBits .w64 (paramInt L 112 .w64)) * 4) % 2 ^ 64) := by
  have hrow32 := evalIntRV_add32_exact (bas := .s) h19 hrl hrow0 (by omega)
  have hrowS := evalIntRV_signed32_selp hrow32
  rw [toSigned_w32_of_lt hrowl] at hrowS
  have hh_nn : 0 ≤ (rb + rl) / seq := Int.ediv_nonneg hrow0 (le_of_lt hseq_pos)
  have hh_lt : (rb + rl) / seq < 2 ^ 31 := lt_of_le_of_lt (Int.ediv_le_self _ hrow0) hrowl
  have hi_nn : 0 ≤ (rb + rl) % seq := Int.emod_nonneg _ (ne_of_gt hseq_pos)
  have hi_lt : (rb + rl) % seq < 2 ^ 31 := by
    have h1 := Int.emod_lt_of_pos (rb + rl) hseq_pos
    have h2 : (rb + rl) % seq ≤ rb + rl := by
      have := Int.emod_add_mul_ediv (rb + rl) seq
      have : 0 ≤ seq * ((rb + rl) / seq) := mul_nonneg (le_of_lt hseq_pos) hh_nn
      linarith
    omega
  have hh_c := evalIntRV_cvt_s32_64 (ds := true) (evalIntRV_zbin_ediv hrowS h34) hh_nn hh_lt
  have hi_c := evalIntRV_cvt_s32_64 (ds := true) (evalIntRV_zbin_emod hrowS h34) hi_nn hi_lt
  have hs_c := evalIntRV_cvt_s32_64 (ds := true) hs hs0 hsl
  have hp72_e := evalIntRV_env_param (rv := rv) he M hp72
  have hp96_e := evalIntRV_env_param (rv := rv) he M hp96
  have hp104_e := evalIntRV_env_param (rv := rv) he M hp104
  have hmulH := evalIntRV_mulLo64 (bas := .s) hp104_e hh_c
  have haddHB := evalIntRV_add64 (bas := .s) hmulH hbmem
  have haddHBI := evalIntRV_add64 (bas := .s) haddHB hi_c
  have hmulS := evalIntRV_mulLo64 (bas := .s) hp96_e hs_c
  have haddAll := evalIntRV_add64 (bas := .s) haddHBI hmulS
  have hshl := evalIntRV_shl64 (bas := .b) (k := 2) haddAll (evalIntRV_const rv env M 2) (by decide)
  have hfin := evalIntRV_add64 (bas := .s) hp72_e hshl
  dsimp only
  rw [hfin, Option.some.injEq]
  set s96 := signedBits .w64 (paramInt L 96 .w64)
  set s104 := signedBits .w64 (paramInt L 104 .w64)
  obtain ⟨k96, hk96⟩ := signedBits_w64_exists (paramInt L 96 .w64)
  obtain ⟨k104, hk104⟩ := signedBits_w64_exists (paramInt L 104 .w64)
  change paramInt L 96 .w64 = s96 + k96 * 2 ^ 64 at hk96
  change paramInt L 104 .w64 = s104 + k104 * 2 ^ 64 at hk104
  simp only [Int.emod_add_emod, Int.add_emod_emod, mul_emod_left, mul_emod_right]
  refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd
    ⟨(k104 * ((rb + rl) / seq) + k96 * s) * 4, ?_⟩)
  rw [hk96, hk104]; ring

/-- Evaluate `lseAccum` `initCell` address (order `((bMem*st3 + s*st1) + h*st2) + i`) via `EvalModRV 64`. -/
theorem evalIntRV_lse_accum_addr_bshi {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : Nat} (he : EnvAgrees L cid t env)
    {t19 trowloc t34 tbmem tsplit : SymTerm} {rb rl seq bMem s : ℤ}
    (hp72 : MemRead.load L.param 72 .w64 = some (.int (paramInt L 72 .w64)))
    (hp96 : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64)))
    (hp104 : MemRead.load L.param 104 .w64 = some (.int (paramInt L 104 .w64)))
    (h19 : evalIntRV rv env M t19 = some rb)
    (hrl : evalIntRV rv env M trowloc = some rl)
    (h34 : evalIntRV rv env M t34 = some seq)
    (hbmem : EvalModRV 64 rv env M tbmem (bMem * signedBits .w64 (paramInt L 112 .w64)))
    (hs : evalIntRV rv env M tsplit = some s)
    (hrow0 : 0 ≤ rb + rl) (hrowl : rb + rl < 2 ^ 31)
    (hseq_pos : 0 < seq) (hs0 : 0 ≤ s) (hsl : s < 2 ^ 31) :
    let row32 := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) t19 trowloc
    let rowS := SymTerm.app3 .selp (.app2 (.zcmp .le) (.const 2147483648) row32)
      (.app2 (.zbin .sub .int) row32 (.const 4294967296)) row32
    let sTerm := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 96 .w64))
      (.app1 (.cvt true .w32 true .w64 .w64) tsplit)
    let hTerm := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 104 .w64))
      (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .ediv .int) rowS t34))
    let iTerm := SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) rowS t34)
    let idxSum := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) tbmem sTerm) hTerm) iTerm
    evalIntRV rv env M (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 72 .w64))
      (.app2 (.shl ⟨.b, .w64⟩) idxSum (.const 2))) =
      some ((paramInt L 72 .w64 +
        (s * signedBits .w64 (paramInt L 96 .w64) +
         ((rb + rl) / seq) * signedBits .w64 (paramInt L 104 .w64) +
         ((rb + rl) % seq) +
         bMem * signedBits .w64 (paramInt L 112 .w64)) * 4) % 2 ^ 64) := by
  have hrow32 := evalIntRV_add32_exact (bas := .s) h19 hrl hrow0 (by omega)
  have hrowS := evalIntRV_signed32_selp hrow32
  rw [toSigned_w32_of_lt hrowl] at hrowS
  have hh_nn : 0 ≤ (rb + rl) / seq := Int.ediv_nonneg hrow0 (le_of_lt hseq_pos)
  have hh_lt : (rb + rl) / seq < 2 ^ 31 := lt_of_le_of_lt (Int.ediv_le_self _ hrow0) hrowl
  have hi_nn : 0 ≤ (rb + rl) % seq := Int.emod_nonneg _ (ne_of_gt hseq_pos)
  have hi_lt : (rb + rl) % seq < 2 ^ 31 := by
    have h2 : (rb + rl) % seq ≤ rb + rl := by
      have := Int.emod_add_mul_ediv (rb + rl) seq
      have : 0 ≤ seq * ((rb + rl) / seq) := mul_nonneg (le_of_lt hseq_pos) hh_nn
      linarith
    omega
  have hh_c := evalIntRV_cvt_s32_64 (ds := true) (evalIntRV_zbin_ediv hrowS h34) hh_nn hh_lt
  have hi_c := evalIntRV_cvt_s32_64 (ds := true) (evalIntRV_zbin_emod hrowS h34) hi_nn hi_lt
  have hs_c := evalIntRV_cvt_s32_64 (ds := true) hs hs0 hsl
  have hp72_e := evalIntRV_env_param (rv := rv) he M hp72
  have hp96_e := evalIntRV_env_param (rv := rv) he M hp96
  have hp104_e := evalIntRV_env_param (rv := rv) he M hp104
  have hmulS := evalIntRV_mulLo64 (bas := .s) hp96_e hs_c
  have haddBS := evalIntRV_add64 (bas := .s) hbmem hmulS
  have hmulH := evalIntRV_mulLo64 (bas := .s) hp104_e hh_c
  have haddBSH := evalIntRV_add64 (bas := .s) haddBS hmulH
  have haddAll := evalIntRV_add64 (bas := .s) haddBSH hi_c
  have hshl := evalIntRV_shl64 (bas := .b) (k := 2) haddAll (evalIntRV_const rv env M 2) (by decide)
  have hfin := evalIntRV_add64 (bas := .s) hp72_e hshl
  dsimp only
  rw [hfin, Option.some.injEq]
  set s96 := signedBits .w64 (paramInt L 96 .w64)
  set s104 := signedBits .w64 (paramInt L 104 .w64)
  obtain ⟨k96, hk96⟩ := signedBits_w64_exists (paramInt L 96 .w64)
  obtain ⟨k104, hk104⟩ := signedBits_w64_exists (paramInt L 104 .w64)
  change paramInt L 96 .w64 = s96 + k96 * 2 ^ 64 at hk96
  change paramInt L 104 .w64 = s104 + k104 * 2 ^ 64 at hk104
  simp only [Int.emod_add_emod, Int.add_emod_emod, mul_emod_left, mul_emod_right]
  refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd
    ⟨(k104 * ((rb + rl) / seq) + k96 * s) * 4, ?_⟩)
  rw [hk96, hk104]; ring

/-- Context bundle for O(|DAG|) `kBlockM = 16` `sLSE` `max_valid_idx` replay (`slse16_eval_mvi`). -/
structure Slse16Ctx (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (M : Mem 𝕜)
    (L : Launch 𝕜) (cid : Dim3) (t : Nat)
    (tAct tRb47 tRb19 tMaxIdx tNs tSeq tBmem tMod16 tAddr0 : SymTerm)
    (rb mx ns seq bMem maxS : ℤ) : Prop where
  he : EnvAgrees L cid t env
  hp72 : MemRead.load L.param 72 .w64 = some (.int (paramInt L 72 .w64))
  hp96 : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64))
  hp104 : MemRead.load L.param 104 .w64 = some (.int (paramInt L 104 .w64))
  hact : evalIntRV rv env M tAct = some 1
  hrb47 : evalIntRV rv env M tRb47 = some rb
  hrb19 : evalIntRV rv env M tRb19 = some rb
  hmx : evalIntRV rv env M tMaxIdx = some mx
  hns : evalIntRV rv env M tNs = some ns
  hseq : evalIntRV rv env M tSeq = some seq
  hbmem : EvalModRV 64 rv env M tBmem (bMem * signedBits .w64 (paramInt L 112 .w64))
  hmod16 : evalIntRV rv env M tMod16 = some ((t % 16 : ℕ) : ℤ)
  haddr0 : evalIntRV rv env M tAddr0 = some ((swiz16 t : ℤ) * 4)
  ht_lt : t < 256
  hrow0 : 0 ≤ rb + ((t / 16 : ℕ) : ℤ)
  hrow_lt : rb + ((t / 16 : ℕ) : ℤ) < mx
  hmx_lt : mx < 2 ^ 31
  hns0 : 0 ≤ ns
  hns_lt : ns < 2 ^ 31
  hseq_pos : 0 < seq
  hmaxS0 : 0 ≤ maxS
  hmaxS_le : maxS ≤ 2 ^ 31
  hLSE : ∀ s : ℕ, (s : ℤ) < ns →
    let p := paramInt L 72 .w64 +
      ((s : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
       ((rb + ((t / 16 : ℕ) : ℤ)) / seq) * signedBits .w64 (paramInt L 104 .w64) +
       ((rb + ((t / 16 : ℕ) : ℤ)) % seq) +
       bMem * signedBits .w64 (paramInt L 112 .w64)) * 4
    0 ≤ p ∧ p < 2 ^ 64 ∧ ∃ x : ExtReal 𝕜, M.load p.toNat .w32 = some (.num .fp32 x)

theorem Slse16Ctx.eval_addr_k {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {tAct tRb47 tRb19 tMaxIdx tNs tSeq tBmem tMod16 tAddr0 : SymTerm}
    {rb mx ns seq bMem maxS : ℤ}
    (ctx : Slse16Ctx rv env M L cid t tAct tRb47 tRb19 tMaxIdx tNs tSeq tBmem tMod16 tAddr0 rb mx ns seq bMem maxS)
    {bas : Basic} (off : ℤ) (hoff0 : 0 ≤ off) (hoff1 : off + 1024 < 2 ^ 32) :
    evalIntRV rv env M (.app2 (.ibin .add ⟨bas, .w32⟩) tAddr0 (.const off)) =
      some ((swiz16 t : ℤ) * 4 + off) := by
  have hsw := swiz16_lt_256 t ctx.ht_lt
  exact evalIntRV_add32_exact (bas := bas) ctx.haddr0 (evalIntRV_const rv env M off) (by omega) (by omega)

theorem Slse16Ctx.addr_k_bounds {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {tAct tRb47 tRb19 tMaxIdx tNs tSeq tBmem tMod16 tAddr0 : SymTerm}
    {rb mx ns seq bMem maxS : ℤ}
    (ctx : Slse16Ctx rv env M L cid t tAct tRb47 tRb19 tMaxIdx tNs tSeq tBmem tMod16 tAddr0 rb mx ns seq bMem maxS)
    (off : ℤ) :
    off ≤ (swiz16 t : ℤ) * 4 + off ∧ (swiz16 t : ℤ) * 4 + off < off + 1024 := by
  have hsw := swiz16_lt_256 t ctx.ht_lt; omega

theorem Slse16Ctx.addr0_bounds {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {tAct tRb47 tRb19 tMaxIdx tNs tSeq tBmem tMod16 tAddr0 : SymTerm}
    {rb mx ns seq bMem maxS : ℤ}
    (ctx : Slse16Ctx rv env M L cid t tAct tRb47 tRb19 tMaxIdx tNs tSeq tBmem tMod16 tAddr0 rb mx ns seq bMem maxS) :
    (0 : ℤ) ≤ (swiz16 t : ℤ) * 4 ∧ (swiz16 t : ℤ) * 4 < 0 + 1024 := by
  have hsw := swiz16_lt_256 t ctx.ht_lt; omega

theorem Slse16Ctx.eval_split_off {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {tAct tRb47 tRb19 tMaxIdx tNs tSeq tBmem tMod16 tAddr0 : SymTerm}
    {rb mx ns seq bMem maxS : ℤ}
    (ctx : Slse16Ctx rv env M L cid t tAct tRb47 tRb19 tMaxIdx tNs tSeq tBmem tMod16 tAddr0 rb mx ns seq bMem maxS)
    (k16 : Nat) (hk : ((k16 : ℤ) + 16) ≤ maxS) :
    evalIntRV rv env M (.app2 (.ibin .add ⟨.s, .w32⟩) tMod16 (.const (k16 : ℤ))) = some (((t % 16 + k16 : ℕ) : ℤ)) ∧
      0 ≤ (((t % 16 + k16 : ℕ) : ℤ)) ∧ (((t % 16 + k16 : ℕ) : ℤ)) < maxS := by
  have hlt : t % 16 < 16 := Nat.mod_lt _ (by decide)
  have hmax := ctx.hmaxS_le
  have ha := evalIntRV_add32_exact (bas := .s) ctx.hmod16 (evalIntRV_const rv env M k16) (by omega) (by omega)
  exact ⟨by rw [ha, Option.some.injEq]; push_cast; rfl, by omega, by omega⟩

theorem Slse16Ctx.eval_split0 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {tAct tRb47 tRb19 tMaxIdx tNs tSeq tBmem tMod16 tAddr0 : SymTerm}
    {rb mx ns seq bMem maxS : ℤ}
    (ctx : Slse16Ctx rv env M L cid t tAct tRb47 tRb19 tMaxIdx tNs tSeq tBmem tMod16 tAddr0 rb mx ns seq bMem maxS)
    (h16 : 16 ≤ maxS) :
    evalIntRV rv env M tMod16 = some (((t % 16 : ℕ) : ℤ)) ∧
      0 ≤ (((t % 16 : ℕ) : ℤ)) ∧ (((t % 16 : ℕ) : ℤ)) < maxS := by
  have hlt : t % 16 < 16 := Nat.mod_lt _ (by decide)
  exact ⟨ctx.hmod16, by omega, by omega⟩

theorem Slse16Ctx.fsetp_num_exists {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {readTerm : SymTerm} {x : ExtReal 𝕜}
    (h : evalRunVal rv env M readTerm = some (.num .fp32 x)) :
    ∃ b : Bool, evalIntRV rv env M (.app2 (.fsetp .ne true .f32 false) readTerm (.const 4286578688)) =
      some (if b then 1 else 0) :=
  ⟨decide (x ≠ ⊥), by simpa using evalIntRV_fsetp_ne_num_neginf h⟩

/-- Single `selp` step of `max_valid_idx` (site 500) preserving `[-1, maxS)` and `< ns`. -/
theorem evalIntRV_mvi_step {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {cond splitTerm acc : SymTerm} {s a maxS ns : ℤ}
    (hmax : maxS ≤ 2 ^ 31)
    (hacc : evalIntRV rv env M acc = some a ∧ 0 ≤ a ∧ a < 2 ^ 32 ∧
      -1 ≤ toSigned .w32 a ∧ toSigned .w32 a < maxS ∧ toSigned .w32 a < ns)
    (hs : evalIntRV rv env M splitTerm = some s ∧ 0 ≤ s ∧ s < maxS)
    (hcond : (s < ns → ∃ b : Bool, evalIntRV rv env M cond = some (if b then 1 else 0)) ∧
             (ns ≤ s → evalIntRV rv env M cond = some 0)) :
    ∃ res, evalIntRV rv env M (.app3 .selp cond splitTerm acc) = some res ∧
      0 ≤ res ∧ res < 2 ^ 32 ∧ -1 ≤ toSigned .w32 res ∧ toSigned .w32 res < maxS ∧
      toSigned .w32 res < ns := by
  by_cases hlt : s < ns
  · obtain ⟨b, hb⟩ := hcond.1 hlt
    cases b
    · have hc0 : evalIntRV rv env M cond = some 0 := by simpa using hb
      refine ⟨a, ?_, hacc.2.1, hacc.2.2.1, hacc.2.2.2.1, hacc.2.2.2.2.1, hacc.2.2.2.2.2⟩
      rw [evalIntRV, evalRunVal_selp_false hc0 (by decide)]; exact hacc.1
    · have hc1 : evalIntRV rv env M cond = some 1 := by simpa using hb
      refine ⟨s, ?_, hs.2.1, by omega, ?_, ?_, ?_⟩
      · rw [evalIntRV, evalRunVal_selp_true hc1]; exact hs.1
      all_goals rw [toSigned_w32_of_lt (by omega)]; omega
  · have hc0 := hcond.2 (by omega)
    refine ⟨a, ?_, hacc.2.1, hacc.2.2.1, hacc.2.2.2.1, hacc.2.2.2.2.1, hacc.2.2.2.2.2⟩
    rw [evalIntRV, evalRunVal_selp_false hc0 (by decide)]; exact hacc.1

/-- Base case (`-1`, unsigned `4294967295`) for `evalIntRV_mvi_step`. -/
theorem evalIntRV_mvi_base (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (M : Mem 𝕜)
    {maxS ns : ℤ} (hmax : 0 ≤ maxS) (hns : 0 ≤ ns) :
    evalIntRV rv env M (.const 4294967295) = some 4294967295 ∧
      0 ≤ (4294967295 : ℤ) ∧ (4294967295 : ℤ) < 2 ^ 32 ∧
      -1 ≤ toSigned .w32 4294967295 ∧ toSigned .w32 4294967295 < maxS ∧
      toSigned .w32 4294967295 < ns := by
  have hs : toSigned .w32 4294967295 = -1 := by decide
  refine ⟨rfl, by norm_num, by norm_num, by omega, by omega, by omega⟩

theorem evalIntRV_mvi_base_ex (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (M : Mem 𝕜)
    {maxS ns : ℤ} (hmax : 0 ≤ maxS) (hns : 0 ≤ ns) :
    ∃ a : ℤ, evalIntRV rv env M (.const 4294967295) = some a ∧
      0 ≤ a ∧ a < 2 ^ 32 ∧ -1 ≤ toSigned .w32 a ∧ toSigned .w32 a < maxS ∧
      toSigned .w32 a < ns :=
  ⟨4294967295, evalIntRV_mvi_base rv env M hmax hns⟩

end CoreEval

/-! ## 3. Parameterized Non-Varlen Spec Config, `PreFacts`, & View Evaluators -/

section NonVarlen

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Compile-time configuration & binding witness for any non-varlen `FlashAttnFwdCombine` entry. -/
structure NonVarlenCfg (params : List Param) (binding : Binding) where
  pName      : String
  kBlockM    : ℕ
  kBlockK    : ℕ
  kMaxSplits : ℕ
  oFmt       : FloatFormat
  hkBlockM   : 0 < kBlockM
  hkBlockK   : 0 < kBlockK
  hparams    : params = [⟨pName, 0, 248⟩]
  hVarlen    : binding "Varlen" = some (.compileTime 0)
  hBM        : binding "kBlockM" = some (.compileTime kBlockM)
  hBK        : binding "kBlockK" = some (.compileTime kBlockK)
  hMaxSplits : binding "kMaxSplits" = some (.compileTime kMaxSplits)
  hElemsLoad : binding "kGmemElemsPerLoad" = some (.compileTime 4)
  hMaxThr    : binding "MaxThreadsPerBlock" = some (.compileTime 256)
  hGridX     : binding "gridDim.x" = some (.sreg .nctaidX)
  hGridY     : binding "gridDim.y" = some (.sreg .nctaidY)
  hGridZ     : binding "gridDim.z" = some (.sreg .nctaidZ)
  hBlkX      : binding "blockDim.x" = some (.sreg .ntidX)
  hBlkY      : binding "blockDim.y" = some (.sreg .ntidY)
  hBlkZ      : binding "blockDim.z" = some (.sreg .ntidZ)
  hp_b       : binding "params.b" = some (.param pName 0 (.int .w32 true))
  hp_ptrOP   : binding "params.ptr_O_partial" = some (.param pName 8 (.pointer (.float .fp32)))
  hp_sOP1    : binding "params.shape_O_partial[1]" = some (.param pName 20 (.int .w32 true))
  hp_stOP0   : binding "params.stride_O_partial[0]" = some (.param pName 40 (.int .w64 true))
  hp_stOP1   : binding "params.stride_O_partial[1]" = some (.compileTime 1)
  hp_stOP2   : binding "params.stride_O_partial[2]" = some (.param pName 48 (.int .w64 true))
  hp_stOP3   : binding "params.stride_O_partial[3]" = some (.param pName 56 (.int .w64 true))
  hp_stOP4   : binding "params.stride_O_partial[4]" = some (.param pName 64 (.int .w64 true))
  hp_ptrLP   : binding "params.ptr_LSE_partial" = some (.param pName 72 (.pointer (.float .fp32)))
  hp_sLP0    : binding "params.shape_LSE_partial[0]" = some (.param pName 80 (.int .w32 true))
  hp_sLP1    : binding "params.shape_LSE_partial[1]" = some (.param pName 84 (.int .w32 true))
  hp_sLP2    : binding "params.shape_LSE_partial[2]" = some (.param pName 88 (.int .w32 true))
  hp_stLP0   : binding "params.stride_LSE_partial[0]" = some (.compileTime 1)
  hp_stLP1   : binding "params.stride_LSE_partial[1]" = some (.param pName 96 (.int .w64 true))
  hp_stLP2   : binding "params.stride_LSE_partial[2]" = some (.param pName 104 (.int .w64 true))
  hp_stLP3   : binding "params.stride_LSE_partial[3]" = some (.param pName 112 (.int .w64 true))
  hp_ptrO    : binding "params.ptr_O" = some (.param pName 120 (.pointer (.float oFmt)))
  hp_stO0    : binding "params.stride_O[0]" = some (.param pName 128 (.int .w64 true))
  hp_stO1    : binding "params.stride_O[1]" = some (.compileTime 1)
  hp_stO2    : binding "params.stride_O[2]" = some (.param pName 136 (.int .w64 true))
  hp_stO3    : binding "params.stride_O[3]" = some (.param pName 144 (.int .w64 true))
  hp_ptrLSE  : binding "params.ptr_LSE" = some (.param pName 152 (.pointer (.float .fp32)))
  hp_stLSE0  : binding "params.stride_LSE[0]" = some (.compileTime 1)
  hp_stLSE1  : binding "params.stride_LSE[1]" = some (.param pName 160 (.int .w64 true))
  hp_stLSE2  : binding "params.stride_LSE[2]" = some (.param pName 168 (.int .w64 true))
  hp_fdDiv   : binding "params.seqlen_divmod.divisor" = some (.param pName 176 (.int .w32 true))
  hp_fdMul   : binding "params.seqlen_divmod.multiplier" = some (.param pName 180 (.int .w32 false))
  hp_fdShr   : binding "params.seqlen_divmod.shift_right" = some (.param pName 184 (.int .w32 false))
  hp_cu      : binding "params.cu_seqlens" = some (.param pName 200 (.pointer (.int .w32 true)))
  hp_seqused : binding "params.seqused" = some (.param pName 208 (.pointer (.int .w32 true)))
  hp_nsPtr   : binding "params.num_splits_dynamic_ptr" = some (.param pName 216 (.pointer (.int .w32 true)))
  hp_vbPtr   : binding "params.varlen_batch_idx_ptr" = some (.param pName 224 (.pointer (.int .w32 true)))
  hp_sem     : binding "params.semaphore_to_reset" = some (.param pName 232 (.pointer (.int .w32 true)))
  hp_nsPtr_none : ∀ k : ℤ,
    (binding ((Layout.Expr.var "params.num_splits_dynamic_ptr").get (Layout.Expr.lit k)).toString).isSome = false
  hp_vbPtr_none : ∀ k : ℤ,
    (binding ((Layout.Expr.var "params.varlen_batch_idx_ptr").get (Layout.Expr.lit k)).toString).isSome = false

def bMemOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : ℕ) : ℤ :=
  if paramInt L 224 .w64 = 0 then (b : ℤ)
  else (MemRead.intAt? M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32).getD 0

/-- Safe `RunVal` domain for non-varlen `FlashAttnFwdCombine`:
- `MultiSplit`: every batch has `1 < numSplits b` and `H * seqlen_q b + (kBlockM - 1) < 2^31`, and `0 < Dv`.
- `EvenRows`: `(seqlen_q b * H) % kBlockM = 0` so active CTAs never read uninitialized `sLSE`.
- `ViewsInMemory`: all spec input/output views lie in `[0, 2^64)` (needed for `initCell` 64-bit loads in `sLSE` replay).
- `SpecOracle`: `rv.spec` agrees with `sz.B`, `sz.H`, `sz.seqlen_q b`. -/
def SafeNonVarlenRV (kBlockM : ℕ) (params : List Param) (binding : Binding)
    (L : Launch 𝕜) (M₀ : Mem 𝕜) (B H Dv : ℕ) (seqlen_q numSplits : Fin B → ℕ)
    (rv : RunVal 𝕜) : Prop :=
  ((∀ b : Fin B, 1 < numSplits b ∧ (H : ℤ) * (seqlen_q b : ℤ) + (kBlockM - 1 : ℕ) < 2 ^ 31) ∧ 0 < Dv) ∧
  (∀ b : Fin B, (seqlen_q b * H) % kBlockM = 0) ∧
  ViewsInMemory (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits) params binding L M₀ ∧
  (rv.spec "sz.B" [] = some (.int B) ∧
   rv.spec "sz.H" [] = some (.int H) ∧
   ∀ b : Fin B, rv.spec "sz.seqlen_q" [(b : ℤ)] = some (.int (seqlen_q b)))

structure PreFactsNV (kBlockM kBlockK kMaxSplits : ℕ) (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (B H Dv : ℕ) (seqlen_q numSplits : Fin B → ℕ) : Prop where
  hntid     : L.ntid = some ⟨256, 1, 1⟩
  hgx_of_b  : ∀ _ : Fin B, (L.nctaid.x : ℤ) = (paramInt L 80 .w32 * (H : ℤ) + (kBlockM - 1 : ℕ)) / kBlockM
  hgy       : (L.nctaid.y : ℤ) = ((Dv : ℤ) + (kBlockK - 1 : ℕ)) / kBlockK
  hgz       : L.nctaid.z = B
  hload_0   : MemRead.load L.param 0 .w32 = some (.int (paramInt L 0 .w32))
  hload_8   : MemRead.load L.param 8 .w64 = some (.int (paramInt L 8 .w64))
  hload_20  : MemRead.load L.param 20 .w32 = some (.int (paramInt L 20 .w32))
  hload_40  : MemRead.load L.param 40 .w64 = some (.int (paramInt L 40 .w64))
  hload_48  : MemRead.load L.param 48 .w64 = some (.int (paramInt L 48 .w64))
  hload_56  : MemRead.load L.param 56 .w64 = some (.int (paramInt L 56 .w64))
  hload_64  : MemRead.load L.param 64 .w64 = some (.int (paramInt L 64 .w64))
  hload_72  : MemRead.load L.param 72 .w64 = some (.int (paramInt L 72 .w64))
  hload_80  : MemRead.load L.param 80 .w32 = some (.int (paramInt L 80 .w32))
  hload_84  : MemRead.load L.param 84 .w32 = some (.int (paramInt L 84 .w32))
  hload_88  : MemRead.load L.param 88 .w32 = some (.int (paramInt L 88 .w32))
  hload_96  : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64))
  hload_104 : MemRead.load L.param 104 .w64 = some (.int (paramInt L 104 .w64))
  hload_112 : MemRead.load L.param 112 .w64 = some (.int (paramInt L 112 .w64))
  hload_120 : MemRead.load L.param 120 .w64 = some (.int (paramInt L 120 .w64))
  hload_128 : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hload_136 : MemRead.load L.param 136 .w64 = some (.int (paramInt L 136 .w64))
  hload_144 : MemRead.load L.param 144 .w64 = some (.int (paramInt L 144 .w64))
  hload_152 : MemRead.load L.param 152 .w64 = some (.int (paramInt L 152 .w64))
  hload_160 : MemRead.load L.param 160 .w64 = some (.int (paramInt L 160 .w64))
  hload_168 : MemRead.load L.param 168 .w64 = some (.int (paramInt L 168 .w64))
  hload_176 : MemRead.load L.param 176 .w32 = some (.int (paramInt L 176 .w32))
  hload_180 : MemRead.load L.param 180 .w32 = some (.int (paramInt L 180 .w32))
  hload_184 : MemRead.load L.param 184 .w32 = some (.int (paramInt L 184 .w32))
  hload_216 : MemRead.load L.param 216 .w64 = some (.int (paramInt L 216 .w64))
  hload_224 : MemRead.load L.param 224 .w64 = some (.int (paramInt L 224 .w64))
  hint_0    : MemRead.intAt? L.param 0 .w32 = some (paramInt L 0 .w32)
  hint_8    : MemRead.intAt? L.param 8 .w64 = some (paramInt L 8 .w64)
  hint_20   : MemRead.intAt? L.param 20 .w32 = some (paramInt L 20 .w32)
  hint_40   : MemRead.intAt? L.param 40 .w64 = some (paramInt L 40 .w64)
  hint_48   : MemRead.intAt? L.param 48 .w64 = some (paramInt L 48 .w64)
  hint_56   : MemRead.intAt? L.param 56 .w64 = some (paramInt L 56 .w64)
  hint_64   : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)
  hint_72   : MemRead.intAt? L.param 72 .w64 = some (paramInt L 72 .w64)
  hint_80   : MemRead.intAt? L.param 80 .w32 = some (paramInt L 80 .w32)
  hint_84   : MemRead.intAt? L.param 84 .w32 = some (paramInt L 84 .w32)
  hint_88   : MemRead.intAt? L.param 88 .w32 = some (paramInt L 88 .w32)
  hint_96   : MemRead.intAt? L.param 96 .w64 = some (paramInt L 96 .w64)
  hint_104  : MemRead.intAt? L.param 104 .w64 = some (paramInt L 104 .w64)
  hint_112  : MemRead.intAt? L.param 112 .w64 = some (paramInt L 112 .w64)
  hint_120  : MemRead.intAt? L.param 120 .w64 = some (paramInt L 120 .w64)
  hint_128  : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64)
  hint_136  : MemRead.intAt? L.param 136 .w64 = some (paramInt L 136 .w64)
  hint_144  : MemRead.intAt? L.param 144 .w64 = some (paramInt L 144 .w64)
  hint_152  : MemRead.intAt? L.param 152 .w64 = some (paramInt L 152 .w64)
  hint_160  : MemRead.intAt? L.param 160 .w64 = some (paramInt L 160 .w64)
  hint_168  : MemRead.intAt? L.param 168 .w64 = some (paramInt L 168 .w64)
  hint_176  : MemRead.intAt? L.param 176 .w32 = some (paramInt L 176 .w32)
  hint_180  : MemRead.intAt? L.param 180 .w32 = some (paramInt L 180 .w32)
  hint_184  : MemRead.intAt? L.param 184 .w32 = some (paramInt L 184 .w32)
  hint_216  : MemRead.intAt? L.param 216 .w64 = some (paramInt L 216 .w64)
  hint_224  : MemRead.intAt? L.param 224 .w64 = some (paramInt L 224 .w64)
  hB_eq     : paramInt L 0 .w32 = (B : ℤ)
  hB_lt     : (B : ℤ) ≤ 2 ^ 31 - 32
  hH_eq     : paramInt L 88 .w32 = (H : ℤ)
  hH_lt     : (H : ℤ) < 2 ^ 31
  hDv_eq    : paramInt L 20 .w32 = (Dv : ℤ)
  hDv_lt    : (Dv : ℤ) < 2 ^ 31
  hDv_mod4  : (Dv : ℤ) % 4 = 0
  hseq_eq   : ∀ b : Fin B, (seqlen_q b : ℤ) = paramInt L 80 .w32 ∧ paramInt L 80 .w32 < 2 ^ 31
  h176_of_b : ∀ _ : Fin B, paramInt L 176 .w32 = paramInt L 80 .w32
  hfdm_of_b : ∀ b : Fin B, 0 < (seqlen_q b : ℤ) →
    0 < paramInt L 176 .w32 ∧ paramInt L 176 .w32 < 2 ^ 31 ∧
    0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 32 ∧
    0 ≤ paramInt L 184 .w32 ∧ paramInt L 184 .w32 < 32 ∧
    (paramInt L 176 .w32 = 1 ∨
      (paramInt L 176 .w32 ≤ 2 ^ ((paramInt L 184 .w32).toNat + 1) ∧
        (2 ^ (32 + (paramInt L 184 .w32).toNat) + paramInt L 176 .w32 - 1) / paramInt L 176 .w32 =
          paramInt L 180 .w32))
  h84_b     : signedBits .w32 (paramInt L 84 .w32) ≤ kMaxSplits
  hml_of_b  : ∀ _ : Fin B, paramInt L 80 .w32 * (H : ℤ) < 2 ^ 31
  hp8_al    : paramInt L 8 .w64 % 16 = 0
  hsOP0_al  : 4 ∣ signedBits .w64 (paramInt L 40 .w64)
  hsOP2_al  : 4 ∣ signedBits .w64 (paramInt L 48 .w64)
  hsOP3_al  : 4 ∣ signedBits .w64 (paramInt L 56 .w64)
  hsOP4_al  : 4 ∣ signedBits .w64 (paramInt L 64 .w64)
  hp120_al  : paramInt L 120 .w64 % 16 = 0
  hsO0_al   : 4 ∣ signedBits .w64 (paramInt L 128 .w64)
  hsO2_al   : 4 ∣ signedBits .w64 (paramInt L 136 .w64)
  hsO3_al   : 4 ∣ signedBits .w64 (paramInt L 144 .w64)
  hp216_b   : 0 ≤ paramInt L 216 .w64 ∧ paramInt L 216 .w64 < 2 ^ 64
  hp224_b   : 0 ≤ paramInt L 224 .w64 ∧ paramInt L 224 .w64 < 2 ^ 64
  hp216_cap : paramInt L 216 .w64 ≠ 0 → paramInt L 216 .w64 + (B : ℤ) * 4 ≤ 2 ^ 64
  hp224_cap : paramInt L 224 .w64 ≠ 0 → paramInt L 224 .w64 + (B : ℤ) * 4 ≤ 2 ^ 64
  hns_mem   : ∀ b : Fin B,
    (paramInt L 216 .w64 = 0 → paramInt L 84 .w32 = (numSplits b : ℤ) ∧ (numSplits b : ℤ) ≤ kMaxSplits) ∧
    (paramInt L 216 .w64 ≠ 0 →
      MemRead.load M₀ (paramInt L 216 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int (numSplits b : ℤ)) ∧
      1 ≤ (numSplits b : ℤ) ∧ (numSplits b : ℤ) ≤ kMaxSplits)
  hbMem_b   : ∀ b : Fin B, 0 ≤ bMemOf L M₀ b ∧ bMemOf L M₀ b < (B : ℤ)
  hbMem_eq0 : ∀ b : Fin B, paramInt L 224 .w64 = 0 → bMemOf L M₀ b = (b : ℤ)
  hbMem_eqnz : ∀ b : Fin B, paramInt L 224 .w64 ≠ 0 →
    MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int (bMemOf L M₀ b)) ∧
    MemRead.intAt? M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (bMemOf L M₀ b)
  hlse_load : ∀ (b : Fin B) (s_f : Fin (numSplits b)) (h_f : Fin H) (i_f : Fin (seqlen_q b)),
    let p : ℤ := paramInt L 72 .w64 +
      ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
       (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) +
       (i_f : ℤ) + bMemOf L M₀ b * signedBits .w64 (paramInt L 112 .w64)) * 4
    0 ≤ p ∧ ∃ x : ExtReal 𝕜, M₀.load p.toNat .w32 = some (.num .fp32 x)

theorem PreFactsNV.hseq_lt {kBM kBK kMS : ℕ} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV kBM kBK kMS L M₀ B H Dv seqlen_q numSplits) (b : Fin B) :
    (seqlen_q b : ℤ) < 2 ^ 31 := by
  rw [(F.hseq_eq b).1]; exact (F.hseq_eq b).2

theorem PreFactsNV.hmax_idx_lt {kBM kBK kMS : ℕ} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV kBM kBK kMS L M₀ B H Dv seqlen_q numSplits) (b : Fin B) :
    (H : ℤ) * (seqlen_q b : ℤ) < 2 ^ 31 := by
  rw [(F.hseq_eq b).1, mul_comm]; exact F.hml_of_b b

theorem PreFactsNV.hns_lt {kBM kBK kMS : ℕ} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV kBM kBK kMS L M₀ B H Dv seqlen_q numSplits) (b : Fin B) :
    (numSplits b : ℤ) ≤ kMS := by
  by_cases h216 : paramInt L 216 .w64 = 0
  · exact ((F.hns_mem b).1 h216).2
  · exact ((F.hns_mem b).2 h216).2.2

private theorem lit0_toString : (Layout.Expr.lit 0).toString = "0" := by decide
private theorem lit1_toString : (Layout.Expr.lit 1).toString = "1" := by decide
private theorem lit2_toString : (Layout.Expr.lit 2).toString = "2" := by decide
private theorem lit3_toString : (Layout.Expr.lit 3).toString = "3" := by decide
private theorem lit4_toString : (Layout.Expr.lit 4).toString = "4" := by decide
private theorem expr_get_lit0 (s : String) : (Layout.Expr.get (.var s) (.lit 0)).toString = s ++ "[0]" := by
  rw [expr_get_var_toString, lit0_toString]; simp [String.append_assoc]
private theorem expr_get_lit1 (s : String) : (Layout.Expr.get (.var s) (.lit 1)).toString = s ++ "[1]" := by
  rw [expr_get_var_toString, lit1_toString]; simp [String.append_assoc]
private theorem expr_get_lit2 (s : String) : (Layout.Expr.get (.var s) (.lit 2)).toString = s ++ "[2]" := by
  rw [expr_get_var_toString, lit2_toString]; simp [String.append_assoc]
private theorem expr_get_lit3 (s : String) : (Layout.Expr.get (.var s) (.lit 3)).toString = s ++ "[3]" := by
  rw [expr_get_var_toString, lit3_toString]; simp [String.append_assoc]
private theorem expr_get_lit4 (s : String) : (Layout.Expr.get (.var s) (.lit 4)).toString = s ++ "[4]" := by
  rw [expr_get_var_toString, lit4_toString]; simp [String.append_assoc]

private theorem srcVar_param_eq {pName : String} {L : Launch 𝕜} {binding : Binding}
    {s : String} {off : ℕ} {ty : SrcType}
    (hb : binding s = some (.param pName off ty)) :
    srcVar binding [⟨pName, 0, 248⟩] L s = read L.param off ty := by
  simp [srcVar, hb]

private theorem srcVar_ct_eq {params : List Param} {L : Launch 𝕜} {binding : Binding}
    {s : String} {v : ℤ}
    (hb : binding s = some (.compileTime v)) :
    srcVar binding params L s = some (.int v) := by
  simp [srcVar, hb]

private theorem srcVar_sreg_eq {params : List Param} {L : Launch 𝕜} {binding : Binding}
    {s : String} {r : SReg}
    (hb : binding s = some (.sreg r)) :
    srcVar binding params L s = Option.map SrcValue.int (L.sreg 0 r) := by
  unfold srcVar; rw [hb]

private theorem eval_var_param {pName : String} {L : Launch 𝕜} {M₀ : Mem 𝕜} {binding : Binding}
    {s : String} {off : ℕ} {ty : SrcType}
    (hb : binding s = some (.param pName off ty)) :
    eval binding [⟨pName, 0, 248⟩] L M₀ (.var s) = read L.param off ty :=
  srcVar_param_eq hb

private theorem eval_var_ct {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜} {binding : Binding}
    {s : String} {v : ℤ}
    (hb : binding s = some (.compileTime v)) :
    eval binding params L M₀ (.var s) = some (.int v) :=
  srcVar_ct_eq hb

private theorem eval_var_sreg {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜} {binding : Binding}
    {s : String} {r : SReg}
    (hb : binding s = some (.sreg r)) :
    eval binding params L M₀ (.var s) = Option.map SrcValue.int (L.sreg 0 r) :=
  srcVar_sreg_eq hb

private theorem eval_get_param {pName : String} {L : Launch 𝕜} {M₀ : Mem 𝕜} {binding : Binding}
    {s : String} {i : Layout.Expr} {k : String} {off : ℕ} {ty : SrcType}
    (hs : (Layout.Expr.get (.var s) i).toString = k)
    (hb : binding k = some (.param pName off ty)) :
    eval binding [⟨pName, 0, 248⟩] L M₀ (.get (.var s) i) = read L.param off ty := by
  simp [eval, hs, hb, srcVar, Option.isSome_some]

private theorem eval_get_ct {pName : String} {L : Launch 𝕜} {M₀ : Mem 𝕜} {binding : Binding}
    {s : String} {i : Layout.Expr} {k : String} {v : ℤ}
    (hs : (Layout.Expr.get (.var s) i).toString = k)
    (hb : binding k = some (.compileTime v)) :
    eval binding [⟨pName, 0, 248⟩] L M₀ (.get (.var s) i) = some (.int v) := by
  simp [eval, hs, hb, srcVar, Option.isSome_some]

theorem view_forms_combine {Sizes : Type} {params : List Param} {binding : Binding}
    (fB fH fDv : Sizes → ℕ)
    (fSq fNs : (sz : Sizes) → Fin (fB sz) → ℕ)
    (sv : StateViews) :
    (MemSpec.of (𝕜 := 𝕜) (fun sz : Sizes =>
      @FlashAttnFwdCombine_spec 𝕜 _ _ _ (fB sz) (fH sz) (fDv sz) (fSq sz) (fNs sz))
      params binding ⟨256, 1, 1⟩ [] sv).HasViewForms := by
  dsimp only [MemSpec.HasViewForms, ViewForms, MemSpec.of, FlashAttnFwdCombine_spec]
  intro sz
  refine ⟨_, rfl, ?_, ?_⟩
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro view hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨rfl, by
        dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Option.all,
          Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]
        norm_num⟩
    · exact ⟨rfl, by
        dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Option.all,
          Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]
        norm_num⟩

/-- Required `(offset, width)` parameter list for non-varlen `launch_pre_facts_nv`. -/
def reqParamsNV : List (ℕ × Width) :=
  [(0, Width.w32), (8, Width.w64), (20, Width.w32), (40, Width.w64),
   (48, Width.w64), (56, Width.w64), (64, Width.w64), (72, Width.w64),
   (80, Width.w32), (84, Width.w32), (88, Width.w32), (96, Width.w64),
   (104, Width.w64), (112, Width.w64), (120, Width.w64), (128, Width.w64),
   (136, Width.w64), (144, Width.w64), (152, Width.w64), (160, Width.w64),
   (168, Width.w64), (176, Width.w32), (180, Width.w32), (184, Width.w32),
   (216, Width.w64), (224, Width.w64)]

/-- Shared `launch_pre_facts` for ALL 27 non-varlen `FlashAttnFwdCombine` instances. -/
theorem launch_pre_facts_nv {params : List Param} {binding : Binding}
    (cfg : NonVarlenCfg params binding)
    {E : StructuralSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {s_st : FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q}
    {i_in : FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits}
    (hL : E.LaunchFits ⟨256, 1, 1⟩ L)
    (hM : MemIntFits M₀)
    (hreq : ∀ p ∈ reqParamsNV, p ∈ E.params ∧ E.isIntParam p.1 p.2 = true)
    (hpre : (LoweredSpec.of (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits)
      params binding L).pre s_st i_in M₀) :
    PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits := by
  have p0   := hL.intParam_facts (off := 0)   (w := .w32) (hreq (0, .w32)   (by decide)).1 (hreq (0, .w32)   (by decide)).2
  have p8   := hL.intParam_facts (off := 8)   (w := .w64) (hreq (8, .w64)   (by decide)).1 (hreq (8, .w64)   (by decide)).2
  have p20  := hL.intParam_facts (off := 20)  (w := .w32) (hreq (20, .w32)  (by decide)).1 (hreq (20, .w32)  (by decide)).2
  have p40  := hL.intParam_facts (off := 40)  (w := .w64) (hreq (40, .w64)  (by decide)).1 (hreq (40, .w64)  (by decide)).2
  have p48  := hL.intParam_facts (off := 48)  (w := .w64) (hreq (48, .w64)  (by decide)).1 (hreq (48, .w64)  (by decide)).2
  have p56  := hL.intParam_facts (off := 56)  (w := .w64) (hreq (56, .w64)  (by decide)).1 (hreq (56, .w64)  (by decide)).2
  have p64  := hL.intParam_facts (off := 64)  (w := .w64) (hreq (64, .w64)  (by decide)).1 (hreq (64, .w64)  (by decide)).2
  have p72  := hL.intParam_facts (off := 72)  (w := .w64) (hreq (72, .w64)  (by decide)).1 (hreq (72, .w64)  (by decide)).2
  have p80  := hL.intParam_facts (off := 80)  (w := .w32) (hreq (80, .w32)  (by decide)).1 (hreq (80, .w32)  (by decide)).2
  have p84  := hL.intParam_facts (off := 84)  (w := .w32) (hreq (84, .w32)  (by decide)).1 (hreq (84, .w32)  (by decide)).2
  have p88  := hL.intParam_facts (off := 88)  (w := .w32) (hreq (88, .w32)  (by decide)).1 (hreq (88, .w32)  (by decide)).2
  have p96  := hL.intParam_facts (off := 96)  (w := .w64) (hreq (96, .w64)  (by decide)).1 (hreq (96, .w64)  (by decide)).2
  have p104 := hL.intParam_facts (off := 104) (w := .w64) (hreq (104, .w64) (by decide)).1 (hreq (104, .w64) (by decide)).2
  have p112 := hL.intParam_facts (off := 112) (w := .w64) (hreq (112, .w64) (by decide)).1 (hreq (112, .w64) (by decide)).2
  have p120 := hL.intParam_facts (off := 120) (w := .w64) (hreq (120, .w64) (by decide)).1 (hreq (120, .w64) (by decide)).2
  have p128 := hL.intParam_facts (off := 128) (w := .w64) (hreq (128, .w64) (by decide)).1 (hreq (128, .w64) (by decide)).2
  have p136 := hL.intParam_facts (off := 136) (w := .w64) (hreq (136, .w64) (by decide)).1 (hreq (136, .w64) (by decide)).2
  have p144 := hL.intParam_facts (off := 144) (w := .w64) (hreq (144, .w64) (by decide)).1 (hreq (144, .w64) (by decide)).2
  have p152 := hL.intParam_facts (off := 152) (w := .w64) (hreq (152, .w64) (by decide)).1 (hreq (152, .w64) (by decide)).2
  have p160 := hL.intParam_facts (off := 160) (w := .w64) (hreq (160, .w64) (by decide)).1 (hreq (160, .w64) (by decide)).2
  have p168 := hL.intParam_facts (off := 168) (w := .w64) (hreq (168, .w64) (by decide)).1 (hreq (168, .w64) (by decide)).2
  have p176 := hL.intParam_facts (off := 176) (w := .w32) (hreq (176, .w32) (by decide)).1 (hreq (176, .w32) (by decide)).2
  have p180 := hL.intParam_facts (off := 180) (w := .w32) (hreq (180, .w32) (by decide)).1 (hreq (180, .w32) (by decide)).2
  have p184 := hL.intParam_facts (off := 184) (w := .w32) (hreq (184, .w32) (by decide)).1 (hreq (184, .w32) (by decide)).2
  have p216 := hL.intParam_facts (off := 216) (w := .w64) (hreq (216, .w64) (by decide)).1 (hreq (216, .w64) (by decide)).2
  have p224 := hL.intParam_facts (off := 224) (w := .w64) (hreq (224, .w64) (by decide)).1 (hreq (224, .w64) (by decide)).2
  obtain ⟨hspec_pre, hlower⟩ := hpre
  have hB_lt : (B : ℤ) ≤ 2 ^ 31 - 32 := by have := hspec_pre.1; omega
  rw [cfg.hparams] at hlower
  dsimp only [LoweredSpec.of, FlashAttnFwdCombine_spec, Spec.Lowering.lower] at hlower
  clear hspec_pre
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hlower
  rcases hlower with ⟨_hv_oacc, hv_lse, hv_seq, hv_ns, hv_B, hv_H, hv_Dv, hv_d4, hv_opA, hv_oA, hv_mS,
    hv_nsB, _hv_varlen, _hv_cu, _hv_p184, _hv_p192, hv_p216, hv_p224, _hv_mono, _hv_used, _hv_top,
    hv_vb, _hv_inj, _hv_sem, hv_div, hv_fdm, hv_ml, _hv_sched, _hv_gx, hv_g, _hv_blk, _hv_o, _hv_lse0⟩
  clear _hv_oacc _hv_varlen _hv_cu _hv_p184 _hv_p192 _hv_mono _hv_used _hv_top _hv_inj _hv_sem
    _hv_sched _hv_gx _hv_blk _hv_o _hv_lse0
  have hBM0 : (cfg.kBlockM : ℤ) ≠ 0 := by have := cfg.hkBlockM; omega
  have hBK0 : (cfg.kBlockK : ℤ) ≠ 0 := by have := cfg.hkBlockK; omega
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, Layout.Expr.fastDivmod,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, expr_get_lit4,
    String.reduceAppend, Option.isSome_some, beq_self_eq_true,
    cfg.hVarlen, cfg.hBM, cfg.hBK, cfg.hMaxSplits, cfg.hElemsLoad, cfg.hMaxThr,
    cfg.hGridX, cfg.hGridY, cfg.hGridZ, cfg.hBlkX, cfg.hBlkY, cfg.hBlkZ,
    cfg.hp_b, cfg.hp_ptrOP, cfg.hp_sOP1, cfg.hp_stOP0, cfg.hp_stOP1, cfg.hp_stOP2, cfg.hp_stOP3, cfg.hp_stOP4,
    cfg.hp_ptrLP, cfg.hp_sLP0, cfg.hp_sLP1, cfg.hp_sLP2, cfg.hp_stLP0, cfg.hp_stLP1, cfg.hp_stLP2, cfg.hp_stLP3,
    cfg.hp_ptrO, cfg.hp_stO0, cfg.hp_stO1, cfg.hp_stO2, cfg.hp_stO3,
    cfg.hp_ptrLSE, cfg.hp_stLSE0, cfg.hp_stLSE1, cfg.hp_stLSE2,
    cfg.hp_fdDiv, cfg.hp_fdMul, cfg.hp_fdShr, cfg.hp_nsPtr, cfg.hp_vbPtr,
    p0.2.1, p8.2.1, p20.2.1, p40.2.1, p48.2.1, p56.2.1, p64.2.1,
    p80.2.1, p84.2.1, p88.2.1, p120.2.1, p128.2.1, p136.2.1, p144.2.1,
    p176.2.1, p180.2.1, p184.2.1, p216.2.1, p224.2.1, hBM0, hBK0]
    at hv_B hv_H hv_Dv hv_d4 hv_opA hv_oA hv_mS hv_p216 hv_p224 hv_div hv_fdm hv_ml hv_g
  obtain ⟨_, hB_eq⟩ := signedBits_eq_of_nonneg p0.2.2.1 p0.2.2.2 (Nat.cast_nonneg _) hv_B
  obtain ⟨hH_lt31, hH_eq⟩ := signedBits_eq_of_nonneg p88.2.2.1 p88.2.2.2 (Nat.cast_nonneg _) hv_H
  obtain ⟨hDv_lt31, hDv_eq⟩ := signedBits_eq_of_nonneg p20.2.2.1 p20.2.2.2 (Nat.cast_nonneg _) hv_Dv
  have hDv_mod4 : (Dv : ℤ) % 4 = 0 := by
    rw [hv_Dv] at hv_d4; exact Int.emod_eq_zero_of_dvd hv_d4
  have h84_b : signedBits .w32 (paramInt L 84 .w32) ≤ cfg.kMaxSplits := hv_mS
  have hdiv_s : signedBits .w32 (paramInt L 176 .w32) = signedBits .w32 (paramInt L 80 .w32) := hv_div
  have hml_s : signedBits .w32 (paramInt L 80 .w32) * (H : ℤ) < 2 ^ 31 := by
    rw [← hv_H]; exact hv_ml
  have hp8_al : paramInt L 8 .w64 % 16 = 0 := Int.emod_eq_zero_of_dvd hv_opA.1
  have hsOP0_al : 4 ∣ signedBits .w64 (paramInt L 40 .w64) := hv_opA.2.1
  have hsOP2_al : 4 ∣ signedBits .w64 (paramInt L 48 .w64) := hv_opA.2.2.1
  have hsOP3_al : 4 ∣ signedBits .w64 (paramInt L 56 .w64) := hv_opA.2.2.2.1
  have hsOP4_al : 4 ∣ signedBits .w64 (paramInt L 64 .w64) := hv_opA.2.2.2.2
  have hp120_al : paramInt L 120 .w64 % 16 = 0 := Int.emod_eq_zero_of_dvd hv_oA.1
  have hsO0_al : 4 ∣ signedBits .w64 (paramInt L 128 .w64) := hv_oA.2.1
  have hsO2_al : 4 ∣ signedBits .w64 (paramInt L 136 .w64) := hv_oA.2.2.1
  have hsO3_al : 4 ∣ signedBits .w64 (paramInt L 144 .w64) := hv_oA.2.2.2
  have hp216_cap : paramInt L 216 .w64 ≠ 0 → paramInt L 216 .w64 + (B : ℤ) * 4 ≤ 2 ^ 64 := by
    intro hnz
    simp only [hnz, ↓reduceIte, hv_B] at hv_p216
    by_cases h4 : ¬4 ∣ paramInt L 216 .w64
    · simp [h4] at hv_p216
    · simp only [h4, ↓reduceIte] at hv_p216
      rcases hv_p216 with hv_p216 | ⟨_, hc, _⟩
      · by_contra hgt
        have hnot : ¬ (paramInt L 216 .w64 + (B : ℤ) * 4 ≤ 18446744073709551616) := by omega
        simp [hnot] at hv_p216
      · cases hc
  have hp224_cap : paramInt L 224 .w64 ≠ 0 → paramInt L 224 .w64 + (B : ℤ) * 4 ≤ 2 ^ 64 := by
    intro hnz
    simp only [hnz, ↓reduceIte, hv_B] at hv_p224
    by_cases h4 : ¬4 ∣ paramInt L 224 .w64
    · simp [h4] at hv_p224
    · simp only [h4, ↓reduceIte] at hv_p224
      rcases hv_p224 with hv_p224 | ⟨_, hc, _⟩
      · by_contra hgt
        have hnot : ¬ (paramInt L 224 .w64 + (B : ℤ) * 4 ≤ 18446744073709551616) := by omega
        simp [hnot] at hv_p224
      · cases hc
  have hgz : L.nctaid.z = B := by
    have h := hv_g.2.2; rw [hv_B] at h; omega
  have hgy : (L.nctaid.y : ℤ) = ((Dv : ℤ) + (cfg.kBlockK - 1 : ℕ)) / cfg.kBlockK := by
    have h := hv_g.2.1; rw [hv_Dv] at h
    rw [Int.tdiv_eq_ediv_of_nonneg (by have := cfg.hkBlockK; omega)] at h
    have heq : (Dv : ℤ) + (cfg.kBlockK : ℤ) - 1 = (Dv : ℤ) + ((cfg.kBlockK - 1 : ℕ) : ℤ) := by
      have := cfg.hkBlockK; omega
    rw [heq] at h; exact h
  have hseq_raw : ∀ b : Fin B, signedBits .w32 (paramInt L 80 .w32) = (seqlen_q b : ℤ) := by
    intro b
    have h := hv_seq ⟨b, PUnit.unit⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit0,
      String.reduceAppend, Option.isSome_some, beq_self_eq_true, cfg.hVarlen, cfg.hp_sLP0, p80.2.1] at h
    exact h
  have hseq_eq : ∀ b : Fin B, (seqlen_q b : ℤ) = paramInt L 80 .w32 ∧ paramInt L 80 .w32 < 2 ^ 31 := by
    intro b
    obtain ⟨hlt, heq⟩ := signedBits_eq_of_nonneg p80.2.2.1 p80.2.2.2 (Nat.cast_nonneg _) (hseq_raw b)
    exact ⟨heq.symm, hlt⟩
  have h176_of_b : ∀ _ : Fin B, paramInt L 176 .w32 = paramInt L 80 .w32 := by
    intro b
    have h80_lt := (hseq_eq b).2
    have h176_s : signedBits .w32 (paramInt L 176 .w32) = paramInt L 80 .w32 := by
      rw [hdiv_s, signedBits_w32_of_lt h80_lt]
    exact (signedBits_eq_of_nonneg p176.2.2.1 p176.2.2.2 p80.2.2.1 h176_s).2
  have hfdm_of_b : ∀ b : Fin B, 0 < (seqlen_q b : ℤ) →
      0 < paramInt L 176 .w32 ∧ paramInt L 176 .w32 < 2 ^ 31 ∧
      0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 32 ∧
      0 ≤ paramInt L 184 .w32 ∧ paramInt L 184 .w32 < 32 ∧
      (paramInt L 176 .w32 = 1 ∨
        (paramInt L 176 .w32 ≤ 2 ^ ((paramInt L 184 .w32).toNat + 1) ∧
          (2 ^ (32 + (paramInt L 184 .w32).toNat) + paramInt L 176 .w32 - 1) / paramInt L 176 .w32 =
            paramInt L 180 .w32)) := by
    intro b hpos
    have h176_eq := h176_of_b b
    have h80_eq := (hseq_eq b).1
    have h80_lt := (hseq_eq b).2
    have h176_lt : paramInt L 176 .w32 < 2 ^ 31 := by omega
    have h176_pos : 0 < paramInt L 176 .w32 := by omega
    have hsb176 : signedBits .w32 (paramInt L 176 .w32) = paramInt L 176 .w32 :=
      signedBits_w32_of_lt h176_lt
    rw [hsb176] at hv_fdm
    by_cases h1 : paramInt L 176 .w32 = 1
    · have hle1 : paramInt L 176 .w32 ≤ 1 := by omega
      simp only [hle1, ↓reduceIte] at hv_fdm
      rcases hv_fdm with hv_fdm | ⟨_, hc, _⟩
      · have hs0_eq : paramInt L 184 .w32 = 0 := by
          split_ifs at hv_fdm <;> simp only [Option.some.injEq, SrcValue.int.injEq, one_ne_zero, zero_ne_one] at hv_fdm <;> omega
        exact ⟨h176_pos, h176_lt, p180.2.2.1, p180.2.2.2, p184.2.2.1, by omega, Or.inl h1⟩
      · split_ifs at hc <;> cases hc
    · have hnle1 : ¬ (paramInt L 176 .w32 ≤ 1) := by omega
      have hs0 := p184.2.2.1
      have hnn1 : 0 ≤ paramInt L 184 .w32 + 1 := by omega
      have hnn32 : 0 ≤ 32 + paramInt L 184 .w32 := by omega
      have hto1 : (paramInt L 184 .w32 + 1).toNat = (paramInt L 184 .w32).toNat + 1 := by omega
      have hto32 : (32 + paramInt L 184 .w32).toNat = 32 + (paramInt L 184 .w32).toNat := by omega
      have h176_ne0 : paramInt L 176 .w32 ≠ 0 := by omega
      simp only [hnle1, ↓reduceIte, hs0, hnn1, hnn32, hto1, hto32, h176_ne0, Option.bind_some] at hv_fdm
      rcases hv_fdm with hv_fdm | ⟨_, hc, _⟩
      swap
      · split_ifs at hc <;> simp only [Option.bind_some, Option.some.injEq, one_ne_zero, zero_ne_one, ↓reduceIte, reduceCtorEq] at hc
      have hall : (2 : ℤ) ^ (paramInt L 184 .w32).toNat < paramInt L 176 .w32 ∧
          paramInt L 176 .w32 ≤ 2 ^ ((paramInt L 184 .w32).toNat + 1) ∧
          paramInt L 180 .w32 =
            ((2 : ℤ) ^ (32 + (paramInt L 184 .w32).toNat) + paramInt L 176 .w32 - 1).tdiv (paramInt L 176 .w32) := by
        by_cases hlt1 : (2 : ℤ) ^ (paramInt L 184 .w32).toNat < paramInt L 176 .w32
        · simp only [hlt1, ↓reduceIte, one_ne_zero, not_false_eq_true, Option.bind_some] at hv_fdm
          by_cases hle2 : paramInt L 176 .w32 ≤ 2 ^ ((paramInt L 184 .w32).toNat + 1)
          · simp only [hle2, ↓reduceIte, one_ne_zero, not_false_eq_true, Option.bind_some] at hv_fdm
            by_cases heq3 : paramInt L 180 .w32 =
                ((2 : ℤ) ^ (32 + (paramInt L 184 .w32).toNat) + paramInt L 176 .w32 - 1).tdiv (paramInt L 176 .w32)
            · exact ⟨hlt1, hle2, heq3⟩
            · simp [heq3] at hv_fdm
          · simp [hle2] at hv_fdm
        · simp [hlt1] at hv_fdm
      have hpow_lt := hall.1
      have hs_lt32 : paramInt L 184 .w32 < 32 := by
        by_contra hge
        have h31 : (31 : ℕ) ≤ (paramInt L 184 .w32).toNat := by omega
        have h231 : (2 : ℤ) ^ (31 : ℕ) ≤ (2 : ℤ) ^ (paramInt L 184 .w32).toNat :=
          pow_le_pow_right₀ (by norm_num) h31
        omega
      have hle_pow := hall.2.1
      have hdiv_t := hall.2.2
      have hdiv_eq : (2 ^ (32 + (paramInt L 184 .w32).toNat) + paramInt L 176 .w32 - 1) / paramInt L 176 .w32 =
          paramInt L 180 .w32 := by
        have hnum_nn : 0 ≤ (2 : ℤ) ^ (32 + (paramInt L 184 .w32).toNat) + paramInt L 176 .w32 - 1 := by
          have : (0 : ℤ) ≤ 2 ^ (32 + (paramInt L 184 .w32).toNat) := by positivity
          omega
        rw [Int.tdiv_eq_ediv_of_nonneg hnum_nn] at hdiv_t
        exact hdiv_t.symm
      exact ⟨h176_pos, h176_lt, p180.2.2.1, p180.2.2.2, hs0, hs_lt32, Or.inr ⟨hle_pow, hdiv_eq⟩⟩
  have hgx_of_b : ∀ _ : Fin B,
      (L.nctaid.x : ℤ) = (paramInt L 80 .w32 * (H : ℤ) + (cfg.kBlockM - 1 : ℕ)) / cfg.kBlockM := by
    intro b
    have h := hv_g.1
    rw [hv_H, signedBits_w32_of_lt (hseq_eq b).2] at h
    have hnn : 0 ≤ paramInt L 80 .w32 * (H : ℤ) + (cfg.kBlockM : ℤ) - 1 := by
      have := p80.2.2.1; have := cfg.hkBlockM
      have hm : 0 ≤ paramInt L 80 .w32 * (H : ℤ) := mul_nonneg p80.2.2.1 (Nat.cast_nonneg _)
      omega
    rw [Int.tdiv_eq_ediv_of_nonneg hnn] at h
    have heq : paramInt L 80 .w32 * (H : ℤ) + (cfg.kBlockM : ℤ) - 1 =
        paramInt L 80 .w32 * (H : ℤ) + ((cfg.kBlockM - 1 : ℕ) : ℤ) := by
      have := cfg.hkBlockM; omega
    rw [heq] at h; exact h
  have hml_of_b : ∀ _ : Fin B, paramInt L 80 .w32 * (H : ℤ) < 2 ^ 31 := by
    intro b; rw [signedBits_w32_of_lt (hseq_eq b).2] at hml_s; exact hml_s
  have hns_mem : ∀ b : Fin B,
      (paramInt L 216 .w64 = 0 → paramInt L 84 .w32 = (numSplits b : ℤ) ∧ (numSplits b : ℤ) ≤ cfg.kMaxSplits) ∧
      (paramInt L 216 .w64 ≠ 0 →
        MemRead.load M₀ (paramInt L 216 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int (numSplits b : ℤ)) ∧
        1 ≤ (numSplits b : ℤ) ∧ (numSplits b : ℤ) ≤ cfg.kMaxSplits) := by
    intro b
    have h1 := hv_ns ⟨b, PUnit.unit⟩
    have h2 := hv_nsB ⟨b, PUnit.unit⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, expr_get_lit1,
      String.reduceAppend, Option.isSome_some, beq_self_eq_true, Bool.false_eq_true,
      cfg.hp_nsPtr, cfg.hp_sLP1, cfg.hp_nsPtr_none, p84.2.1, p216.2.1] at h1 h2
    constructor
    · intro hz
      simp only [hz, not_true_eq_false, ↓reduceIte] at h1
      rcases h1 with h1 | ⟨_, hc, _⟩
      swap; · cases hc
      simp only [Option.some.injEq, SrcValue.int.injEq] at h1
      obtain ⟨_, heq⟩ := signedBits_eq_of_nonneg p84.2.2.1 p84.2.2.2 (Nat.cast_nonneg _) h1
      exact ⟨heq, by omega⟩
    · intro hnz
      have hge0 : 0 ≤ paramInt L 216 .w64 + (b : ℤ) * 4 := by have := p216.2.2.1; omega
      simp only [hnz, not_false_eq_true, ↓reduceIte, not_lt.mpr hge0] at h1 h2
      cases hm : MemRead.load M₀ (paramInt L 216 .w64 + (b : ℤ) * 4).toNat .w32 with
      | none => simp [MemRead.intAt?, hm] at h1
      | some val =>
        cases val with
        | num _ _ | pair _ _ => simp [MemRead.intAt?, hm] at h1
        | int v =>
          have hint_m : MemRead.intAt? M₀ (paramInt L 216 .w64 + (b : ℤ) * 4).toNat .w32 = some v := by
            simp [MemRead.intAt?, hm]
          simp only [hint_m, Option.map_some, Option.bind_some] at h1 h2
          rcases h1 with h1 | ⟨_, hc, _⟩
          swap; · cases hc
          rcases h2 with h2 | ⟨_, hc, _⟩
          swap; · split_ifs at hc <;> cases hc
          simp only [Option.some.injEq, SrcValue.int.injEq] at h1
          obtain ⟨hv0, hv32⟩ := hM _ _ v hm
          obtain ⟨_, hveq⟩ := signedBits_eq_of_nonneg hv0 hv32 (Nat.cast_nonneg _) h1
          have hlo : 1 ≤ signedBits .w32 v := by
            split_ifs at h2 <;> simp only [Option.some.injEq, SrcValue.int.injEq, one_ne_zero, zero_ne_one] at h2 <;> omega
          have hhi : signedBits .w32 v ≤ cfg.kMaxSplits := by
            split_ifs at h2 <;> simp only [Option.some.injEq, SrcValue.int.injEq, one_ne_zero, zero_ne_one] at h2 <;> omega
          exact ⟨by rw [hveq], by omega, by omega⟩
  have hbMem_all : ∀ b : Fin B, (0 ≤ bMemOf L M₀ b ∧ bMemOf L M₀ b < (B : ℤ)) ∧
      (paramInt L 224 .w64 = 0 → bMemOf L M₀ b = (b : ℤ)) ∧
      (paramInt L 224 .w64 ≠ 0 →
        MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int (bMemOf L M₀ b)) ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (bMemOf L M₀ b)) := by
    intro b
    by_cases h224 : paramInt L 224 .w64 = 0
    · have hbm : bMemOf L M₀ b = (b : ℤ) := by unfold bMemOf; rw [if_pos h224]
      rw [hbm]; exact ⟨⟨Nat.cast_nonneg _, Nat.cast_lt.mpr b.isLt⟩, fun _ => rfl, fun h => absurd h224 h⟩
    · have h := hv_vb ⟨b, PUnit.unit⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, Option.isSome_some,
        beq_self_eq_true, Bool.false_eq_true, cfg.hp_b, cfg.hp_vbPtr, cfg.hp_vbPtr_none, p0.2.1, p224.2.1, h224] at h
      have hge0 : 0 ≤ paramInt L 224 .w64 + (b : ℤ) * 4 := by have := p224.2.2.1; omega
      simp only [not_lt.mpr hge0, ↓reduceIte] at h
      cases hm : MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 with
      | none => simp [MemRead.intAt?, hm] at h
      | some val =>
        cases val with
        | num _ _ | pair _ _ => simp [MemRead.intAt?, hm] at h
        | int v =>
          have hint_m : MemRead.intAt? M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some v := by
            simp [MemRead.intAt?, hm]
          simp only [hint_m, Option.map_some, Option.bind_some] at h
          rcases h with h | ⟨_, hc, _⟩
          swap; · split_ifs at hc <;> cases hc
          obtain ⟨hv0, hv32⟩ := hM _ _ v hm
          have hlo : 0 ≤ signedBits .w32 v := by
            split_ifs at h <;> simp only [Option.some.injEq, SrcValue.int.injEq, one_ne_zero, zero_ne_one] at h <;> omega
          have hhi : signedBits .w32 v < (B : ℤ) := by
            split_ifs at h <;> simp only [Option.some.injEq, SrcValue.int.injEq, one_ne_zero, zero_ne_one] at h <;> omega
          obtain ⟨_, hveq⟩ := signedBits_eq_of_nonneg hv0 hv32 hlo rfl
          rw [← hveq] at hlo hhi
          have hbm : bMemOf L M₀ b = v := by unfold bMemOf; rw [if_neg h224]; simp [hint_m]
          rw [hbm]
          exact ⟨⟨hlo, hhi⟩, fun h0 => absurd h0 h224, fun _ => ⟨rfl, hint_m⟩⟩
  have hbMem_b := fun b => (hbMem_all b).1
  have hbMem_eq0 := fun b => (hbMem_all b).2.1
  have hbMem_eqnz := fun b => (hbMem_all b).2.2
  have hlse_load : ∀ (b : Fin B) (s_f : Fin (numSplits b)) (h_f : Fin H) (i_f : Fin (seqlen_q b)),
      let p : ℤ := paramInt L 72 .w64 +
        ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
         (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) +
         (i_f : ℤ) + bMemOf L M₀ b * signedBits .w64 (paramInt L 112 .w64)) * 4
      0 ≤ p ∧ ∃ x : ExtReal 𝕜, M₀.load p.toNat .w32 = some (.num .fp32 x) := by
    intro b s_f h_f i_f
    have h := hv_lse ⟨b, s_f, h_f, i_f, PUnit.unit⟩
    by_cases h224 : paramInt L 224 .w64 = 0
    · have hbm : bMemOf L M₀ b = (b : ℤ) := hbMem_eq0 b h224
      dsimp only; rw [hbm]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
        expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, beq_self_eq_true,
        cfg.hVarlen, cfg.hp_ptrLP, cfg.hp_vbPtr, cfg.hp_stLP1, cfg.hp_stLP2, cfg.hp_stLP3,
        p72.2.1, p96.2.1, p104.2.1, p112.2.1, p224.2.1, h224] at h
      exact ⟨h.1, _, h.2⟩
    · have hge0 : 0 ≤ paramInt L 224 .w64 + (b : ℤ) * 4 := by have := p224.2.2.1; omega
      have hint_m := (hbMem_eqnz b h224).2
      have hbm_lt : bMemOf L M₀ b < 2147483648 := by have := (hbMem_b b).2; omega
      have hsb := signedBits_w32_of_lt hbm_lt
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
        expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some,
        beq_self_eq_true, Bool.false_eq_true, not_lt.mpr hge0,
        cfg.hVarlen, cfg.hp_ptrLP, cfg.hp_vbPtr, cfg.hp_vbPtr_none, cfg.hp_stLP1, cfg.hp_stLP2, cfg.hp_stLP3,
        p72.2.1, p96.2.1, p104.2.1, p112.2.1, p224.2.1, h224, hint_m, hsb] at h
      exact ⟨h.1, _, h.2⟩
  exact {
    hntid := hL.1, hgx_of_b := hgx_of_b, hgy := hgy, hgz := hgz,
    hload_0 := p0.1, hload_8 := p8.1, hload_20 := p20.1, hload_40 := p40.1, hload_48 := p48.1,
    hload_56 := p56.1, hload_64 := p64.1, hload_72 := p72.1, hload_80 := p80.1, hload_84 := p84.1,
    hload_88 := p88.1, hload_96 := p96.1, hload_104 := p104.1, hload_112 := p112.1,
    hload_120 := p120.1, hload_128 := p128.1, hload_136 := p136.1, hload_144 := p144.1,
    hload_152 := p152.1, hload_160 := p160.1, hload_168 := p168.1, hload_176 := p176.1,
    hload_180 := p180.1, hload_184 := p184.1, hload_216 := p216.1, hload_224 := p224.1,
    hint_0 := p0.2.1, hint_8 := p8.2.1, hint_20 := p20.2.1, hint_40 := p40.2.1, hint_48 := p48.2.1,
    hint_56 := p56.2.1, hint_64 := p64.2.1, hint_72 := p72.2.1, hint_80 := p80.2.1, hint_84 := p84.2.1,
    hint_88 := p88.2.1, hint_96 := p96.2.1, hint_104 := p104.2.1, hint_112 := p112.2.1,
    hint_120 := p120.2.1, hint_128 := p128.2.1, hint_136 := p136.2.1, hint_144 := p144.2.1,
    hint_152 := p152.2.1, hint_160 := p160.2.1, hint_168 := p168.2.1, hint_176 := p176.2.1,
    hint_180 := p180.2.1, hint_184 := p184.2.1, hint_216 := p216.2.1, hint_224 := p224.2.1,
    hB_eq := hB_eq, hB_lt := hB_lt, hH_eq := hH_eq,
    hH_lt := by rw [← hH_eq]; simpa [Width.bits] using hH_lt31,
    hDv_eq := hDv_eq, hDv_lt := by rw [← hDv_eq]; simpa [Width.bits] using hDv_lt31, hDv_mod4 := hDv_mod4,
    hseq_eq := hseq_eq, h176_of_b := h176_of_b, hfdm_of_b := hfdm_of_b,
    h84_b := h84_b, hml_of_b := hml_of_b,
    hp8_al := hp8_al, hsOP0_al := hsOP0_al, hsOP2_al := hsOP2_al, hsOP3_al := hsOP3_al, hsOP4_al := hsOP4_al,
    hp120_al := hp120_al, hsO0_al := hsO0_al, hsO2_al := hsO2_al, hsO3_al := hsO3_al,
    hp216_b := p216.2.2, hp224_b := p224.2.2, hp216_cap := hp216_cap, hp224_cap := hp224_cap,
    hns_mem := hns_mem, hbMem_b := hbMem_b, hbMem_eq0 := hbMem_eq0,
    hbMem_eqnz := hbMem_eqnz, hlse_load := hlse_load
  }

/-! ### Shared Spec View Evaluators (`O`, `LSE`, `O_partial`, `LSE_partial`, `numSplits`) -/

theorem eval_o_view_nv {params : List Param} {binding : Binding}
    (cfg : NonVarlenCfg params binding) {oW : Width}
    (hoW : cfg.oFmt.regWidth? = some oW)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit}
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits).Layout = some layout) :
    ∃ view, layout.outputs[0]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      (∀ (b : Fin B) (i_f : Fin (seqlen_q b)) (h_f : Fin H) (d_f : Fin Dv) (xs : List ℤ),
        xs = [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] → view.shape.InShape xs) ∧
      (∀ (e : Spec.Shape.Index view.shape) (b : Fin B) (i_f : Fin (seqlen_q b)) (h_f : Fin H) (d_f : Fin Dv),
        e.toInts = [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] →
        eval binding params L M₀ (view.var[e] + f_layout[e]) =
          some (.pointer (paramInt L 120 .w64 +
            (bMemOf L M₀ b * signedBits .w64 (paramInt L 144 .w64) +
             (i_f : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
             (h_f : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (d_f : ℤ)) * (oW.bytes : ℤ))
            (.float cfg.oFmt))) := by
  dsimp only [FlashAttnFwdCombine_spec] at hlay
  injection hlay with hlay; subst hlay
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro b i_f h_f d_f xs hxs; subst hxs
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.InShape,
      Int.natCast_nonneg, Nat.cast_lt, b.isLt, i_f.isLt, h_f.isLt, d_f.isLt,
      Int.toNat_natCast, exists_prop, and_self, true_and]
  · rintro ⟨eb, ei, eh, ed, ⟨⟩⟩ b i_f h_f d_f he
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.Index.toInts] at he
    simp only [List.cons.injEq, and_true] at he
    have hb' : eb = b := Fin.ext (Int.ofNat.inj he.1); subst hb'
    have hi' : ei = i_f := Fin.ext (Int.ofNat.inj he.2.1); subst hi'
    have hh' : eh = h_f := Fin.ext (Int.ofNat.inj he.2.2.1); subst hh'
    have hd' : ed = d_f := Fin.ext (Int.ofNat.inj he.2.2.2); subst hd'
    by_cases h224 : paramInt L 224 .w64 = 0
    · rw [F.hbMem_eq0 eb h224]
      dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, cfg.hparams,
        expr_get_lit0, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, beq_self_eq_true,
        cfg.hVarlen, cfg.hp_ptrO, cfg.hp_vbPtr, cfg.hp_stO0, cfg.hp_stO2, cfg.hp_stO3,
        F.hint_120, F.hint_128, F.hint_136, F.hint_144, F.hint_224, h224, SrcType.ptxWidth, hoW]
    · have hge0 : 0 ≤ paramInt L 224 .w64 + (eb : ℤ) * 4 := by have := F.hp224_b.1; omega
      have hint_m := (F.hbMem_eqnz eb h224).2
      have hbm_lt : bMemOf L M₀ eb < 2147483648 := by have := (F.hbMem_b eb).2; have := F.hB_lt; omega
      have hsb := signedBits_w32_of_lt hbm_lt
      dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, cfg.hparams,
        expr_get_lit0, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some,
        beq_self_eq_true, Bool.false_eq_true, not_lt.mpr hge0,
        cfg.hVarlen, cfg.hp_ptrO, cfg.hp_vbPtr, cfg.hp_vbPtr_none, cfg.hp_stO0, cfg.hp_stO2, cfg.hp_stO3,
        F.hint_120, F.hint_128, F.hint_136, F.hint_144, F.hint_224, h224, hint_m, hsb,
        SrcType.ptxWidth, hoW]

theorem eval_lse_view_nv {params : List Param} {binding : Binding}
    (cfg : NonVarlenCfg params binding)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit}
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits).Layout = some layout) :
    ∃ view, layout.outputs[1]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      (∀ (b : Fin B) (h_f : Fin H) (i_f : Fin (seqlen_q b)) (xs : List ℤ),
        xs = [(b : ℤ), (h_f : ℤ), (i_f : ℤ)] → view.shape.InShape xs) ∧
      (∀ (e : Spec.Shape.Index view.shape) (b : Fin B) (h_f : Fin H) (i_f : Fin (seqlen_q b)),
        e.toInts = [(b : ℤ), (h_f : ℤ), (i_f : ℤ)] →
        eval binding params L M₀ (view.var[e] + f_layout[e]) =
          some (.pointer (paramInt L 152 .w64 +
            (bMemOf L M₀ b * signedBits .w64 (paramInt L 168 .w64) + (i_f : ℤ) +
             (h_f : ℤ) * signedBits .w64 (paramInt L 160 .w64)) * 4) (.float .fp32))) := by
  dsimp only [FlashAttnFwdCombine_spec] at hlay
  injection hlay with hlay; subst hlay
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro b h_f i_f xs hxs; subst hxs
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.InShape,
      Int.natCast_nonneg, Nat.cast_lt, b.isLt, h_f.isLt, i_f.isLt,
      Int.toNat_natCast, exists_prop, and_self, true_and]
  · rintro ⟨eb, eh, ei, ⟨⟩⟩ b h_f i_f he
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.Index.toInts] at he
    simp only [List.cons.injEq, and_true] at he
    have hb' : eb = b := Fin.ext (Int.ofNat.inj he.1); subst hb'
    have hh' : eh = h_f := Fin.ext (Int.ofNat.inj he.2.1); subst hh'
    have hi' : ei = i_f := Fin.ext (Int.ofNat.inj he.2.2); subst hi'
    by_cases h224 : paramInt L 224 .w64 = 0
    · rw [F.hbMem_eq0 eb h224]
      dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, cfg.hparams,
        expr_get_lit1, expr_get_lit2, String.reduceAppend, Option.isSome_some, beq_self_eq_true,
        cfg.hVarlen, cfg.hp_ptrLSE, cfg.hp_vbPtr, cfg.hp_stLSE1, cfg.hp_stLSE2,
        F.hint_152, F.hint_160, F.hint_168, F.hint_224, h224]
    · have hge0 : 0 ≤ paramInt L 224 .w64 + (eb : ℤ) * 4 := by have := F.hp224_b.1; omega
      have hint_m := (F.hbMem_eqnz eb h224).2
      have hbm_lt : bMemOf L M₀ eb < 2147483648 := by have := (F.hbMem_b eb).2; have := F.hB_lt; omega
      have hsb := signedBits_w32_of_lt hbm_lt
      dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, cfg.hparams,
        expr_get_lit1, expr_get_lit2, String.reduceAppend, Option.isSome_some,
        beq_self_eq_true, Bool.false_eq_true, not_lt.mpr hge0,
        cfg.hVarlen, cfg.hp_ptrLSE, cfg.hp_vbPtr, cfg.hp_vbPtr_none, cfg.hp_stLSE1, cfg.hp_stLSE2,
        F.hint_152, F.hint_160, F.hint_168, F.hint_224, h224, hint_m, hsb]

theorem eval_oaccum_view_nv {params : List Param} {binding : Binding}
    (cfg : NonVarlenCfg params binding)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {s_st : FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q}
    {i_in : FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits}
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit}
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits).Layout = some layout) :
    ∃ view, layout.inputs[0]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      (∀ (b : Fin B) (s_f : Fin (numSplits b)) (h_f : Fin H) (i_f : Fin (seqlen_q b)) (d_f : Fin Dv) (xs : List ℤ),
        xs = [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ), (d_f : ℤ)] → view.shape.InShape xs) ∧
      (∀ (e : Spec.Shape.Index view.shape) (b : Fin B) (s_f : Fin (numSplits b)) (h_f : Fin H) (i_f : Fin (seqlen_q b)) (d_f : Fin Dv),
        e.toInts = [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ), (d_f : ℤ)] →
        eval binding params L M₀ (view.var[e] + f_layout[e]) =
          some (.pointer (paramInt L 8 .w64 +
            ((s_f : ℤ) * signedBits .w64 (paramInt L 48 .w64) +
             bMemOf L M₀ b * signedBits .w64 (paramInt L 64 .w64) +
             (i_f : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
             (h_f : ℤ) * signedBits .w64 (paramInt L 56 .w64) + (d_f : ℤ)) * 4) (.float .fp32)) ∧
        ∃ x : ExtReal 𝕜, (⌞(view.tensor (s_st, i_in))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  dsimp only [FlashAttnFwdCombine_spec] at hlay
  injection hlay with hlay; subst hlay
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro b s_f h_f i_f d_f xs hxs; subst hxs
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.InShape,
      Int.natCast_nonneg, Nat.cast_lt, b.isLt, s_f.isLt, h_f.isLt, i_f.isLt, d_f.isLt,
      Int.toNat_natCast, exists_prop, and_self, true_and]
  · rintro ⟨eb, es, eh, ei, ed, ⟨⟩⟩ b s_f h_f i_f d_f he
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.Index.toInts] at he
    simp only [List.cons.injEq, and_true] at he
    have hb' : eb = b := Fin.ext (Int.ofNat.inj he.1); subst hb'
    have hs' : es = s_f := Fin.ext (Int.ofNat.inj he.2.1); subst hs'
    have hh' : eh = h_f := Fin.ext (Int.ofNat.inj he.2.2.1); subst hh'
    have hi' : ei = i_f := Fin.ext (Int.ofNat.inj he.2.2.2.1); subst hi'
    have hd' : ed = d_f := Fin.ext (Int.ofNat.inj he.2.2.2.2); subst hd'
    constructor
    · by_cases h224 : paramInt L 224 .w64 = 0
      · rw [F.hbMem_eq0 eb h224]
        dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, cfg.hparams,
          expr_get_lit0, expr_get_lit2, expr_get_lit3, expr_get_lit4, String.reduceAppend, Option.isSome_some, beq_self_eq_true,
          cfg.hVarlen, cfg.hp_ptrOP, cfg.hp_vbPtr, cfg.hp_stOP0, cfg.hp_stOP2, cfg.hp_stOP3, cfg.hp_stOP4,
          F.hint_8, F.hint_40, F.hint_48, F.hint_56, F.hint_64, F.hint_224, h224]
      · have hge0 : 0 ≤ paramInt L 224 .w64 + (eb : ℤ) * 4 := by have := F.hp224_b.1; omega
        have hint_m := (F.hbMem_eqnz eb h224).2
        have hbm_lt : bMemOf L M₀ eb < 2147483648 := by have := (F.hbMem_b eb).2; have := F.hB_lt; omega
        have hsb := signedBits_w32_of_lt hbm_lt
        dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, cfg.hparams,
          expr_get_lit0, expr_get_lit2, expr_get_lit3, expr_get_lit4, String.reduceAppend, Option.isSome_some,
          beq_self_eq_true, Bool.false_eq_true, not_lt.mpr hge0,
          cfg.hVarlen, cfg.hp_ptrOP, cfg.hp_vbPtr, cfg.hp_vbPtr_none, cfg.hp_stOP0, cfg.hp_stOP2, cfg.hp_stOP3, cfg.hp_stOP4,
          F.hint_8, F.hint_40, F.hint_48, F.hint_56, F.hint_64, F.hint_224, h224, hint_m, hsb]
    · exact ⟨((i_in.oaccum eb es eh ei ed : 𝕜) : ExtReal 𝕜), by lowered_simp []⟩

theorem eval_lseaccum_view_nv {params : List Param} {binding : Binding}
    (cfg : NonVarlenCfg params binding)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit}
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits).Layout = some layout) :
    ∃ view, layout.inputs[1]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      (∀ (b : Fin B) (s_f : Fin (numSplits b)) (h_f : Fin H) (i_f : Fin (seqlen_q b)) (xs : List ℤ),
        xs = [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] → view.shape.InShape xs) ∧
      (∀ (e : Spec.Shape.Index view.shape) (b : Fin B) (s_f : Fin (numSplits b)) (h_f : Fin H) (i_f : Fin (seqlen_q b)),
        e.toInts = [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] →
        eval binding params L M₀ (view.var[e] + f_layout[e]) =
          some (.pointer (paramInt L 72 .w64 +
            ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
             (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) +
             (i_f : ℤ) + bMemOf L M₀ b * signedBits .w64 (paramInt L 112 .w64)) * 4) (.float .fp32))) := by
  dsimp only [FlashAttnFwdCombine_spec] at hlay
  injection hlay with hlay; subst hlay
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro b s_f h_f i_f xs hxs; subst hxs
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.InShape,
      Int.natCast_nonneg, Nat.cast_lt, b.isLt, s_f.isLt, h_f.isLt, i_f.isLt,
      Int.toNat_natCast, exists_prop, and_self, true_and]
  · rintro ⟨eb, es, eh, ei, ⟨⟩⟩ b s_f h_f i_f he
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
      Spec.Shape.Index.toInts] at he
    simp only [List.cons.injEq, and_true] at he
    have hb' : eb = b := Fin.ext (Int.ofNat.inj he.1); subst hb'
    have hs' : es = s_f := Fin.ext (Int.ofNat.inj he.2.1); subst hs'
    have hh' : eh = h_f := Fin.ext (Int.ofNat.inj he.2.2.1); subst hh'
    have hi' : ei = i_f := Fin.ext (Int.ofNat.inj he.2.2.2); subst hi'
    by_cases h224 : paramInt L 224 .w64 = 0
    · rw [F.hbMem_eq0 eb h224]
      dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, cfg.hparams,
        expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some, beq_self_eq_true,
        cfg.hVarlen, cfg.hp_ptrLP, cfg.hp_vbPtr, cfg.hp_stLP1, cfg.hp_stLP2, cfg.hp_stLP3,
        F.hint_72, F.hint_96, F.hint_104, F.hint_112, F.hint_224, h224]
    · have hge0 : 0 ≤ paramInt L 224 .w64 + (eb : ℤ) * 4 := by have := F.hp224_b.1; omega
      have hint_m := (F.hbMem_eqnz eb h224).2
      have hbm_lt : bMemOf L M₀ eb < 2147483648 := by have := (F.hbMem_b eb).2; have := F.hB_lt; omega
      have hsb := signedBits_w32_of_lt hbm_lt
      dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, cfg.hparams,
        expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend, Option.isSome_some,
        beq_self_eq_true, Bool.false_eq_true, not_lt.mpr hge0,
        cfg.hVarlen, cfg.hp_ptrLP, cfg.hp_vbPtr, cfg.hp_vbPtr_none, cfg.hp_stLP1, cfg.hp_stLP2, cfg.hp_stLP3,
        F.hint_72, F.hint_96, F.hint_104, F.hint_112, F.hint_224, h224, hint_m, hsb]

theorem eval_numsplits_view_nv {params : List Param} {binding : Binding}
    (cfg : NonVarlenCfg params binding)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit}
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits).Layout = some layout) :
    ∃ view, layout.inputs[3]? = some view ∧
      view.f_layout = none ∧
      (∀ (b : Fin B) (xs : List ℤ), xs = [(b : ℤ)] → view.shape.InShape xs) := by
  dsimp only [FlashAttnFwdCombine_spec] at hlay
  injection hlay with hlay; subst hlay
  refine ⟨_, rfl, rfl, ?_⟩
  intro b xs hxs; subst hxs
  simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.InShape,
    Int.natCast_nonneg, Nat.cast_lt, b.isLt, Int.toNat_natCast, exists_prop, and_self]

/-- Non-varlen `softmax_lseaccum` address in `[0, 2^64)` plus `M₀.load = some (.num .fp32 x)`. -/
theorem eval_lseaccum_load_bounds_nv {params : List Param} {binding : Binding}
    (cfg : NonVarlenCfg params binding)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
    (hmem : ViewsInMemory (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits) params binding L M₀)
    (b : Fin B) (s_f : Fin (numSplits b)) (h_f : Fin H) (i_f : Fin (seqlen_q b)) :
    let p : ℤ := paramInt L 72 .w64 +
      ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
       (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) +
       (i_f : ℤ) + bMemOf L M₀ b * signedBits .w64 (paramInt L 112 .w64)) * 4
    0 ≤ p ∧ p < 2 ^ 64 ∧ ∃ x : ExtReal 𝕜, M₀.load p.toNat .w32 = some (.num .fp32 x) := by
  obtain ⟨view, hv1, f_layout, hfl, hinSh, heval_e⟩ := eval_lseaccum_view_nv cfg F (layout := _) rfl
  obtain ⟨e, he_eq⟩ := (hinSh b s_f h_f i_f _ rfl).exists_toInts
  have hinm := (hmem _ rfl).1 view (List.mem_of_getElem? hv1)
  obtain ⟨h0, h1⟩ := hinm f_layout hfl e _ (.float .fp32) .w32 (heval_e e b s_f h_f i_f he_eq) rfl
  obtain ⟨_, x, hx⟩ := F.hlse_load b s_f h_f i_f
  exact ⟨h0, by simp [Width.bytes] at h1; omega, x, hx⟩

end NonVarlen

/-! ## 4. O(|DAG|) MetaM Replay Tactic for `kBlockM = 16` `sLSE` `max_valid_idx` (`slse16_eval_mvi`) -/

section Slse16Tactic

open Lean Meta Elab Tactic

private partial def slseIntLit? (e : Expr) : MetaM (Option ℤ) := do
  let e ← whnf e
  if let some n := e.rawNatLit? then return some (n : ℤ)
  if let some n := e.nat? then return some (n : ℤ)
  match_expr e with
  | Int.ofNat n =>
    let n ← whnf n
    if let some k := n.rawNatLit? then return some (k : ℤ)
    if let some k := n.nat? then return some (k : ℤ)
    return none
  | Int.negSucc n =>
    let n ← whnf n
    if let some k := n.rawNatLit? then return some (Int.negSucc k)
    if let some k := n.nat? then return some (Int.negSucc k)
    return none
  | OfNat.ofNat _ n _ =>
    let n ← whnf n
    if let some k := n.rawNatLit? then return some (k : ℤ)
    if let some k := n.nat? then return some (k : ℤ)
    return none
  | Neg.neg _ _ a => return (← slseIntLit? a).map (- ·)
  | _ => return none

private partial def unfoldSymHead (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if e.isConst && !e.isConstOf ``SymTerm.unknown then
    if let some e' ← unfoldDefinition? e then
      return ← unfoldSymHead e'
  return e

private def proveByDecide (ty : Expr) : MetaM Expr := do
  let m ← mkFreshExprMVar ty .syntheticOpaque
  let (rem, _) ← Elab.runTactic m.mvarId! (← `(tactic| decide))
  if !rem.isEmpty then throwError "slse16_eval_mvi: decide failed on {ty}"
  instantiateMVars m

private def proveIbinTotal (opE : Expr) : MetaM Expr := do
  let opE ← whnf opE
  let ty ← mkAppM ``Or #[← mkEq opE (mkConst ``IBin.add),
    ← mkAppM ``Or #[← mkEq opE (mkConst ``IBin.sub),
    ← mkAppM ``Or #[← mkEq opE (mkConst ``IBin.mulLo),
    ← mkAppM ``Or #[← mkEq opE (mkConst ``IBin.mulHi),
    ← mkAppM ``Or #[← mkEq opE (mkConst ``IBin.and),
    ← mkAppM ``Or #[← mkEq opE (mkConst ``IBin.or),
    ← mkAppM ``Or #[← mkEq opE (mkConst ``IBin.xor),
    ← mkAppM ``Or #[← mkEq opE (mkConst ``IBin.max),
      ← mkEq opE (mkConst ``IBin.min)]]]]]]]]
  proveByDecide ty

private structure Slse16State where
  goal : MVarId
  defMemo : Std.HashMap Expr Expr := {}
  baseZeroMemo : Std.HashMap Expr Expr := {}
  nextId : Nat := 0

private structure Slse16Info where
  ctxPrf : Expr
  rv : Expr
  env : Expr
  mem : Expr
  L : Expr
  cid : Expr
  t : Expr
  tAct : Expr
  tRb47 : Expr
  tRb19 : Expr
  tMaxIdx : Expr
  tNs : Expr
  tSeq : Expr
  tBmem : Expr
  tMod16 : Expr
  tAddr0 : Expr
  rb : Expr
  mx : Expr
  ns : Expr
  seq : Expr
  bMem : Expr
  maxS : Expr

private abbrev SlseM := ReaderT Slse16Info (StateRefT Slse16State TermElabM)

private def noteLocal (pfx : String) (prf : Expr) : SlseM Expr := do
  let st ← get
  let nm := Name.mkSimple s!"_slse_{pfx}_{st.nextId}"
  let (fv, g') ← st.goal.withContext do
    let ty ← inferType prf
    st.goal.note nm prf ty
  set { st with goal := g', nextId := st.nextId + 1 }
  return mkFVar fv

private partial def proveDef (addrK : Expr) (hdefAddrK : Expr) (term : Expr) : SlseM Expr := do
  let st ← get
  if let some p := st.defMemo.get? term then return p
  if term == addrK then return hdefAddrK
  let info ← read
  let body ← st.goal.withContext (unfoldSymHead term)
  if body == addrK then return hdefAddrK
  let prf ← match_expr body with
    | SymTerm.const z =>
      (← get).goal.withContext (mkAppM ``definedRV_const #[info.rv, info.env, info.mem, z])
    | SymTerm.app1 f a =>
      let f ← (← get).goal.withContext (whnf f)
      match_expr f with
      | Fn1.pnot =>
        let ha ← proveDef addrK hdefAddrK a
        (← get).goal.withContext (mkAppM ``definedRV_pnot #[ha])
      | Fn1.cvt ss sw ds dw rw =>
        let ha ← proveDef addrK hdefAddrK a
        (← get).goal.withContext (mkAppM ``definedRV_cvt #[ss, sw, ds, dw, rw, ha])
      | _ => throwError "slse16_eval_mvi: unsupported app1 in proveDef: {f}"
    | SymTerm.app2 f a b =>
      let f ← (← get).goal.withContext (whnf f)
      let ha ← proveDef addrK hdefAddrK a
      let hb ← proveDef addrK hdefAddrK b
      (← get).goal.withContext do
        match_expr f with
        | Fn2.ibin op ity =>
          let htot ← proveIbinTotal op
          mkAppM ``definedRV_ibin_total #[ity, htot, ha, hb]
        | Fn2.shl ity => mkAppM ``definedRV_shl #[ity, ha, hb]
        | Fn2.shr ity => mkAppM ``definedRV_shr #[ity, ha, hb]
        | Fn2.setp c ity => mkAppM ``definedRV_setp #[c, ity, ha, hb]
        | Fn2.pbin op => mkAppM ``definedRV_pbin #[op, ha, hb]
        | Fn2.zcmp c => mkAppM ``definedRV_zcmp #[c, ha, hb]
        | _ => throwError "slse16_eval_mvi: unsupported app2 in proveDef: {f}"
    | _ =>
      if ← (← get).goal.withContext (isDefEq term addrK) then pure hdefAddrK
      else throwError "slse16_eval_mvi: unsupported term in proveDef: {body}"
  let out ← if term.isConst then noteLocal "def" prf else pure prf
  modify fun s => { s with defMemo := s.defMemo.insert term out }
  return out

/-- Inspect `writeAddr` of an `sLSE` `eq_addr` node: returns `(offJ, bas?, swE)`. -/
private def parseSwiz16WriteAddr (writeAddr : Expr) : MetaM (ℤ × Option Expr × Expr) := do
  let w ← unfoldSymHead writeAddr
  match_expr w with
  | SymTerm.app2 f lhs rhs =>
    let f ← whnf f
    match_expr f with
    | Fn2.ibin op ity =>
      let op ← whnf op
      if op.isConstOf ``IBin.add then
        let ity ← whnf ity
        let bas := ity.getAppArgs[0]!
        let rhsW ← unfoldSymHead rhs
        let offJ ← match_expr rhsW with
          | SymTerm.const z =>
            let some zv ← slseIntLit? z | throwError "slse16_eval_mvi: non-literal offset {z}"
            pure zv
          | _ => throwError "slse16_eval_mvi: expected const offset, got {rhsW}"
        let lhsW ← unfoldSymHead lhs
        match_expr lhsW with
        | SymTerm.app2 _ swE _ => return (offJ, some bas, swE)
        | _ => throwError "slse16_eval_mvi: expected shl in writeAddr, got {lhsW}"
      else throwError "slse16_eval_mvi: unexpected ibin in writeAddr: {op}"
    | Fn2.shl _ => return (0, none, lhs)
    | _ => throwError "slse16_eval_mvi: unexpected fn2 in writeAddr: {f}"
  | _ => throwError "slse16_eval_mvi: unexpected writeAddr: {w}"

/-- Parse `sw = xor (or (and a 240) (and b 15)) (shr (and a 240) 4)` returning `(a, b)`. -/
private def parseSwiz16AB (swE : Expr) : MetaM (Expr × Expr) := do
  let sw ← unfoldSymHead swE
  match_expr sw with
  | SymTerm.app2 _ orE _ =>
    let orW ← unfoldSymHead orE
    match_expr orW with
    | SymTerm.app2 _ andA andB =>
      let andAW ← unfoldSymHead andA
      let andBW ← unfoldSymHead andB
      let aE ← match_expr andAW with
        | SymTerm.app2 _ a _ => pure a
        | _ => throwError "slse16_eval_mvi: expected andA, got {andAW}"
      let bE ← match_expr andBW with
        | SymTerm.app2 _ b _ => pure b
        | _ => throwError "slse16_eval_mvi: expected andB, got {andBW}"
      return (aE, bE)
    | _ => throwError "slse16_eval_mvi: expected or in swiz16, got {orW}"
  | _ => throwError "slse16_eval_mvi: expected xor in swiz16, got {sw}"

/-- Extract `(tAct, cond, eqAddr, eqTid)` from `base = (tAct && (cond && eqAddr)) || (eqTid && (cond && eqAddr))`. -/
private def parseBase (baseE : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let b ← unfoldSymHead baseE
  match_expr b with
  | SymTerm.app2 _ lE rE =>
    let lW ← unfoldSymHead lE
    let rW ← unfoldSymHead rE
    match_expr lW with
    | SymTerm.app2 _ tAct rawE =>
      let rawW ← unfoldSymHead rawE
      match_expr rawW with
      | SymTerm.app2 _ condE eqAddrE =>
        match_expr rW with
        | SymTerm.app2 _ eqTid _ => return (tAct, condE, eqAddrE, eqTid)
        | _ => throwError "slse16_eval_mvi: bad rhs in base: {rW}"
      | _ => throwError "slse16_eval_mvi: bad raw in base: {rawW}"
    | _ => throwError "slse16_eval_mvi: bad lhs in base: {lW}"
  | _ => throwError "slse16_eval_mvi: bad base: {b}"

/-- Extract leftmost leaf `base` of a left-nested `pbin .and` guard. -/
private partial def guardBaseLeaf (gE : Expr) : MetaM Expr := do
  let g ← unfoldSymHead gE
  match_expr g with
  | SymTerm.app2 f lhs _ =>
    let f ← whnf f
    match_expr f with
    | Fn2.pbin op =>
      let op ← whnf op
      if op.isConstOf ``PBin.and then guardBaseLeaf lhs else return gE
    | _ => return gE
  | _ => return gE

/-- Prove `evalIntRV rv env M baseE = some 0` for a non-matching branch (`offJ ≠ offK`), memoized. -/
private def proveBaseZero (addrK : Expr) (offK : ℤ) (haddrK hloK hhiK hdefAddrK : Expr)
    (baseE : Expr) : SlseM Expr := do
  if let some p := (← get).baseZeroMemo.get? baseE then return p
  let g := (← get).goal
  let (tActE, condE, eqAddrE, eqTidE) ← g.withContext (parseBase baseE)
  let eqW ← g.withContext (unfoldSymHead eqAddrE)
  let writeAddrE ← g.withContext do
    match_expr eqW with
    | SymTerm.app2 _ wa _ => pure wa
    | _ => throwError "slse16_eval_mvi: expected setp in eqAddr, got {eqW}"
  let (offJ, bas?, swE) ← g.withContext (parseSwiz16WriteAddr writeAddrE)
  if offJ == offK then
    throwError "slse16_eval_mvi: proveBaseZero called on matching offset {offJ}"
  let (aE, bE) ← g.withContext (parseSwiz16AB swE)
  let ha ← proveDef addrK hdefAddrK aE
  let hb ← proveDef addrK hdefAddrK bE
  let prf ← (← get).goal.withContext do
    let heq0 ← match bas? with
      | some bas =>
        let hlo0 ← proveByDecide (← mkAppM ``LE.le #[toExpr (0 : ℤ), toExpr offK])
        let hlo1 ← proveByDecide (← mkAppM ``LE.le #[toExpr (offK + 1024), toExpr ((2 : ℤ) ^ 63)])
        let hoff0 ← proveByDecide (← mkAppM ``LE.le #[toExpr (0 : ℤ), toExpr offJ])
        let hoff1 ← proveByDecide (← mkAppM ``LT.lt #[toExpr (offJ + 1024), toExpr ((2 : ℤ) ^ 32)])
        let hdisj ← proveByDecide (← mkAppM ``Or #[
          ← mkAppM ``LE.le #[toExpr (offJ + 1024), toExpr offK],
          ← mkAppM ``LE.le #[toExpr (offK + 1024), toExpr offJ]])
        mkAppM ``evalIntRV_swiz16_eq_zero_off #[bas, ha, hb, haddrK, hloK, hhiK, hlo0, hlo1, hoff0, hoff1, hdisj]
      | none =>
        let hloGe ← proveByDecide (← mkAppM ``LE.le #[toExpr (1024 : ℤ), toExpr offK])
        let hlo1 ← proveByDecide (← mkAppM ``LE.le #[toExpr (offK + 1024), toExpr ((2 : ℤ) ^ 63)])
        mkAppM ``evalIntRV_swiz16_eq_zero_0 #[ha, hb, haddrK, hloK, hhiK, hloGe, hlo1]
    mkAppM ``evalIntRV_sLSE_base_zero #[tActE, condE, eqTidE, heq0]
  let out ← noteLocal "b0" prf
  modify fun s => { s with baseZeroMemo := s.baseZeroMemo.insert baseE out }
  return out

private partial def proveGuardZero (addrK : Expr) (offK : ℤ) (haddrK hloK hhiK hdefAddrK : Expr)
    (gE : Expr) : SlseM Expr := do
  let gW ← (← get).goal.withContext (unfoldSymHead gE)
  match_expr gW with
  | SymTerm.app2 f lhs rhs =>
    let isAnd ← (← get).goal.withContext do
      let f ← whnf f
      match_expr f with
      | Fn2.pbin op => return (← whnf op).isConstOf ``PBin.and
      | _ => return false
    if isAnd then
      let hl ← proveGuardZero addrK offK haddrK hloK hhiK hdefAddrK lhs
      (← get).goal.withContext (mkAppM ``evalIntRV_pbin_and_left0_ex #[rhs, hl])
    else
      proveBaseZero addrK offK haddrK hloK hhiK hdefAddrK gE
  | _ => proveBaseZero addrK offK haddrK hloK hhiK hdefAddrK gE

private def proveConjOne (addrK : Expr) (offK : ℤ) (haddrK hloK hhiK hdefAddrK : Expr)
    (cE : Expr) : SlseM Expr := do
  let cW ← (← get).goal.withContext (unfoldSymHead cE)
  match_expr cW with
  | SymTerm.app1 _ bE =>
    let hb0 ← proveBaseZero addrK offK haddrK hloK hhiK hdefAddrK bE
    (← get).goal.withContext (mkAppM ``evalIntRV_pnot_zero #[hb0])
  | SymTerm.app2 _ lhs rhs =>
    let lW ← (← get).goal.withContext (unfoldSymHead lhs)
    match_expr lW with
    | SymTerm.app1 _ bE =>
      let hb0 ← proveBaseZero addrK offK haddrK hloK hhiK hdefAddrK bE
      let hnot ← (← get).goal.withContext (mkAppM ``evalIntRV_pnot_zero #[hb0])
      (← get).goal.withContext (mkAppM ``evalIntRV_pbin_or_left_ex #[rhs, hnot])
    | _ => throwError "slse16_eval_mvi: unexpected lhs in conj or: {lW}"
  | _ => throwError "slse16_eval_mvi: unexpected conj: {cW}"

private partial def proveGuardOne (addrK : Expr) (offK : ℤ) (haddrK hloK hhiK hdefAddrK : Expr)
    (activeBase : Expr) (hActiveBase : Expr) (gE : Expr) : SlseM Expr := do
  if gE == activeBase then return hActiveBase
  let gW ← (← get).goal.withContext (unfoldSymHead gE)
  if gW == activeBase then return hActiveBase
  match_expr gW with
  | SymTerm.app2 f lhs rhs =>
    let isAnd ← (← get).goal.withContext do
      let f ← whnf f
      match_expr f with
      | Fn2.pbin op => return (← whnf op).isConstOf ``PBin.and
      | _ => return false
    if isAnd then
      let hl ← proveGuardOne addrK offK haddrK hloK hhiK hdefAddrK activeBase hActiveBase lhs
      let hr ← proveConjOne addrK offK haddrK hloK hhiK hdefAddrK rhs
      (← get).goal.withContext (mkAppM ``evalIntRV_pbin_and_ones #[hl, hr])
    else
      if ← (← get).goal.withContext (isDefEq gE activeBase) then return hActiveBase
      throwError "slse16_eval_mvi: unexpected base leaf in proveGuardOne"
  | _ =>
    if ← (← get).goal.withContext (isDefEq gE activeBase) then return hActiveBase
    throwError "slse16_eval_mvi: unexpected leaf in proveGuardOne"

private partial def findSubBasInTc (e : Expr) : MetaM Expr := do
  let w ← unfoldSymHead e
  match_expr w with
  | SymTerm.app2 f a _ =>
    let f ← whnf f
    match_expr f with
    | Fn2.shr _ =>
      let aw ← unfoldSymHead a
      match_expr aw with
      | SymTerm.app2 f2 _ _ =>
        let f2 ← whnf f2
        match_expr f2 with
        | Fn2.ibin op ity =>
          if (← whnf op).isConstOf ``IBin.sub then return (← whnf ity).getAppArgs[0]!
          else findSubBasInTc a
        | _ => findSubBasInTc a
      | _ => findSubBasInTc a
    | _ => findSubBasInTc a
  | _ => throwError "slse16_eval_mvi: cannot find sub in tc"

/-- Evaluate the matching `base` (`L_k` or `F_k`) for `offJ == offK`, returning `(isLoad, hBase, hRowLoc, hSplitLoc)`. -/
private def evalMatchingBase (addrK : Expr) (offK : ℤ) (k16 : Nat) (haddrK : Expr)
    (baseE : Expr) (isLtBranch : Bool) (hCmp : Expr) : SlseM (Bool × Expr × Expr × Expr) := do
  let info ← read
  let g := (← get).goal
  let (tActE, condE, eqAddrE, eqTidE) ← g.withContext (parseBase baseE)
  let eqW ← g.withContext (unfoldSymHead eqAddrE)
  let writeAddrE ← g.withContext do
    match_expr eqW with
    | SymTerm.app2 _ wa _ => pure wa
    | _ => throwError "slse16_eval_mvi: bad eqAddr in match"
  let (_, bas?, swE) ← g.withContext (parseSwiz16WriteAddr writeAddrE)
  let (tadjE, tcE) ← g.withContext (parseSwiz16AB swE)
  let condW ← g.withContext (unfoldSymHead condE)
  let (rsE, tcLtE) ← g.withContext do
    match_expr condW with
    | SymTerm.app2 _ rs tl => pure (rs, tl)
    | _ => throwError "slse16_eval_mvi: bad cond in match"
  let rsW ← g.withContext (unfoldSymHead rsE)
  let (rowOkE, _) ← g.withContext do
    match_expr rsW with
    | SymTerm.app2 _ ro sp => pure (ro, sp)
    | _ => throwError "slse16_eval_mvi: bad rs in match"
  let (_, spGuardE) ← g.withContext do
    match_expr rsW with
    | SymTerm.app2 _ ro sg => pure (ro, sg)
    | _ => throwError "slse16_eval_mvi: bad rs in match"
  let spW ← g.withContext (unfoldSymHead spGuardE)
  let isLoad ← g.withContext do
    match_expr spW with
    | SymTerm.app1 _ _ => return false
    | _ => return true
  let htc ← g.withContext do
    let hx ← if offK == 0 then
        mkAppM ``evalIntRV_swiz16_shr0 #[haddrK, ← mkAppM ``Slse16Ctx.ht_lt #[info.ctxPrf]]
      else
        let hoff0 ← proveByDecide (← mkAppM ``LE.le #[toExpr (0 : ℤ), toExpr offK])
        let hoff1 ← proveByDecide (← mkAppM ``LT.lt #[toExpr (offK + 1024), toExpr ((2 : ℤ) ^ 32)])
        let basSub ← findSubBasInTc tcE
        mkAppOptM ``evalIntRV_swiz16_shr_sub
          #[none, none, none, none, none, none, none, none, none, some basSub, none, none, none,
            some haddrK, some (← mkAppM ``Slse16Ctx.ht_lt #[info.ctxPrf]), some hoff0, some hoff1]
    mkAppM ``evalIntRV_swiz16Inv_of_eq #[hx, ← mkAppM ``Slse16Ctx.ht_lt #[info.ctxPrf]]
  let htcN ← noteLocal "tc" htc
  let hadj ← (← get).goal.withContext do
    let htw_lt ← mkFreshExprMVar (← mkAppM ``LT.lt #[
      ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[← mkAppM ``HMod.hMod #[info.t, mkNatLit 16], mkNatLit 16],
        ← mkAppM ``HDiv.hDiv #[info.t, mkNatLit 16]], mkNatLit 256]) .syntheticOpaque
    let _ ← Elab.runTactic htw_lt.mvarId! (← `(tactic| omega))
    mkAppM ``evalIntRV_swiz16_adj_lt256 #[htcN, ← instantiateMVars htw_lt]
  let hadjN ← noteLocal "adj" hadj
  let hrowLoc ← (← get).goal.withContext do
    mkAppM ``evalIntRV_swiz16_row_local #[htcN, hadjN, ← mkAppM ``Slse16Ctx.ht_lt #[info.ctxPrf]]
  let hrowLocN ← noteLocal "rl" hrowLoc
  let hsplitLoc ← (← get).goal.withContext do
    if k16 == 0 then
      mkAppM ``evalIntRV_swiz16_split_local0 #[hadjN, ← mkAppM ``Slse16Ctx.ht_lt #[info.ctxPrf]]
    else
      let hk ← proveByDecide (← mkAppM ``LT.lt #[mkNatLit k16, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 30]])
      mkAppM ``evalIntRV_swiz16_split_local_off #[hadjN, ← mkAppM ``Slse16Ctx.ht_lt #[info.ctxPrf], hk]
  let hsplitLocN ← noteLocal "sl" hsplitLoc
  let hBase ← (← get).goal.withContext do
    let sExpr ← if k16 == 0 then
        mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some (← mkAppM ``HMod.hMod #[info.t, mkNatLit 16])]
      else
        mkAppOptM ``Nat.cast #[some (mkConst ``Int), none,
          some (← mkAppM ``HAdd.hAdd #[← mkAppM ``HMod.hMod #[info.t, mkNatLit 16], mkNatLit k16])]
    let hs0 ← mkFreshExprMVar (← mkAppM ``LE.le #[toExpr (0 : ℤ), sExpr]) .syntheticOpaque
    let _ ← Elab.runTactic hs0.mvarId! (← `(tactic| omega))
    let hsl ← mkFreshExprMVar (← mkAppM ``LT.lt #[sExpr, toExpr ((2 : ℤ) ^ 31)]) .syntheticOpaque
    let _ ← Elab.runTactic hsl.mvarId! (← `(tactic| omega))
    let hspLt ← if isLtBranch then
        mkAppM ``evalIntRV_sLSE_split_lt_true #[hsplitLocN, ← mkAppM ``Slse16Ctx.hns #[info.ctxPrf],
          ← instantiateMVars hs0, ← instantiateMVars hsl,
          ← mkAppM ``Slse16Ctx.hns0 #[info.ctxPrf], ← mkAppM ``Slse16Ctx.hns_lt #[info.ctxPrf], hCmp]
      else
        mkAppM ``evalIntRV_sLSE_split_lt_false #[hsplitLocN, ← mkAppM ``Slse16Ctx.hns #[info.ctxPrf],
          ← instantiateMVars hs0, ← instantiateMVars hsl,
          ← mkAppM ``Slse16Ctx.hns0 #[info.ctxPrf], ← mkAppM ``Slse16Ctx.hns_lt #[info.ctxPrf], hCmp]
    let hspGuard ← if isLoad then pure hspLt else
      if isLtBranch then mkAppM ``evalIntRV_pnot_one #[hspLt]
      else mkAppM ``evalIntRV_pnot_zero #[hspLt]
    let active := isLoad == isLtBranch
    if active then
      let hrowOk ← mkAppM ``evalIntRV_sLSE_row_ok #[
        ← mkAppM ``Slse16Ctx.hact #[info.ctxPrf],
        ← mkAppM ``Slse16Ctx.hrb47 #[info.ctxPrf],
        hrowLocN,
        ← mkAppM ``Slse16Ctx.hmx #[info.ctxPrf],
        ← mkAppM ``Slse16Ctx.hrow0 #[info.ctxPrf],
        ← mkAppM ``Slse16Ctx.hrow_lt #[info.ctxPrf],
        ← mkAppM ``Slse16Ctx.hmx_lt #[info.ctxPrf]]
      let htw_lt ← mkFreshExprMVar (← mkAppM ``LT.lt #[
        ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[← mkAppM ``HMod.hMod #[info.t, mkNatLit 16], mkNatLit 16],
          ← mkAppM ``HDiv.hDiv #[info.t, mkNatLit 16]], mkNatLit 256]) .syntheticOpaque
      let _ ← Elab.runTactic htw_lt.mvarId! (← `(tactic| omega))
      let htcLt ← mkAppM ``evalIntRV_sLSE_tc_lt256 #[htcN, ← instantiateMVars htw_lt]
      let hcond1 ← mkAppM ``evalIntRV_pbin_and_ones #[← mkAppM ``evalIntRV_pbin_and_ones #[hrowOk, hspGuard], htcLt]
      let heq1 ← match bas? with
        | some bas =>
          let hoff0 ← proveByDecide (← mkAppM ``LE.le #[toExpr (0 : ℤ), toExpr offK])
          let hoff1 ← proveByDecide (← mkAppM ``LT.lt #[toExpr (offK + 1024), toExpr ((2 : ℤ) ^ 32)])
          mkAppOptM ``evalIntRV_swiz16_eq_one_off
            #[none, none, none, none, none, none, none, none, none, none, none, none, some bas,
              none, some (toExpr offK), some hadjN, some htcN, some haddrK,
              some (← mkAppM ``Slse16Ctx.ht_lt #[info.ctxPrf]), some hoff0, some hoff1]
        | none =>
          let e0 ← mkAppM ``evalIntRV_swiz16_eq_one_0 #[hadjN, htcN, haddrK, ← mkAppM ``Slse16Ctx.ht_lt #[info.ctxPrf]]
          let ty0 ← whnf (← inferType e0)
          let eqTerm0 := (ty0.getAppArgs[1]!).getAppArgs.back!
          if ← isDefEq eqTerm0 eqAddrE then pure e0
          else mkAppM ``evalIntRV_swiz16_eq_one_0_shl #[hadjN, htcN, haddrK, ← mkAppM ``Slse16Ctx.ht_lt #[info.ctxPrf]]
      mkAppM ``evalIntRV_sLSE_base_match_one #[eqTidE, ← mkAppM ``Slse16Ctx.hact #[info.ctxPrf], hcond1, heq1]
    else
      let hcond0 ← mkAppM ``evalIntRV_pbin_and_left0_ex #[tcLtE,
        ← mkAppM ``evalIntRV_pbin_and_right0_ex #[rowOkE, hspGuard]]
      mkAppM ``evalIntRV_sLSE_base_match_zero #[tActE, eqAddrE, eqTidE, hcond0]
  let hBaseN ← noteLocal (if isLoad then "mL" else "mF") hBase
  return (isLoad, hBaseN, hrowLocN, hsplitLocN)

/-- Find companion matching branch (`offJ == offK`) in `restE`. -/
private partial def findCompanionBase (offK : ℤ) (e : Expr) : MetaM (Option Expr) := do
  let w ← unfoldSymHead e
  match_expr w with
  | SymTerm.app3 _ g' _ r' =>
    let b' ← guardBaseLeaf g'
    let (_, _, eq', _) ← parseBase b'
    let eqW' ← unfoldSymHead eq'
    let wa' ← match_expr eqW' with | SymTerm.app2 _ wa _ => pure wa | _ => return none
    let (oj', _, _) ← parseSwiz16WriteAddr wa'
    if oj' == offK then return some b' else findCompanionBase offK r'
  | _ => return none

/-- Prove `evalRunVal ... selpE = some (.num .fp32 x)` under `s_k < ns`. -/
private partial def proveSelpReadNum (addrK : Expr) (offK : ℤ) (k16 : Nat)
    (haddrK hloK hhiK hdefAddrK : Expr) (hLt : Expr) (xF hxF : Expr) (hBounds : Expr)
    (selpE : Expr) : SlseM Expr := do
  let info ← read
  let sW ← (← get).goal.withContext (unfoldSymHead selpE)
  match_expr sW with
  | SymTerm.app3 _ gE vE restE =>
    let baseE ← (← get).goal.withContext (guardBaseLeaf gE)
    let (_, _, eqAddrE, _) ← (← get).goal.withContext (parseBase baseE)
    let eqW ← (← get).goal.withContext (unfoldSymHead eqAddrE)
    let writeAddrE ← (← get).goal.withContext do
      match_expr eqW with | SymTerm.app2 _ wa _ => pure wa | _ => throwError "slse16_eval_mvi: bad eqAddr"
    let (offJ, _, _) ← (← get).goal.withContext (parseSwiz16WriteAddr writeAddrE)
    if offJ ≠ offK then
      let hg0 ← proveGuardZero addrK offK haddrK hloK hhiK hdefAddrK gE
      let hrest ← proveSelpReadNum addrK offK k16 haddrK hloK hhiK hdefAddrK hLt xF hxF hBounds restE
      (← get).goal.withContext (mkAppM ``evalRunVal_selp_skip #[vE, hg0, hrest])
    else
      let (isLoad, hBase, hRowLoc, hSplitLoc) ← evalMatchingBase addrK offK k16 haddrK baseE true hLt
      if !isLoad then
        modify fun s => { s with baseZeroMemo := s.baseZeroMemo.insert baseE hBase }
        let hg0 ← proveGuardZero addrK offK haddrK hloK hhiK hdefAddrK gE
        let hrest ← proveSelpReadNum addrK offK k16 haddrK hloK hhiK hdefAddrK hLt xF hxF hBounds restE
        (← get).goal.withContext (mkAppM ``evalRunVal_selp_skip #[vE, hg0, hrest])
      else
        if let some compBase ← (← get).goal.withContext (findCompanionBase offK restE) then
          if !(← get).baseZeroMemo.contains compBase then
            let (_, hComp0, _, _) ← evalMatchingBase addrK offK k16 haddrK compBase true hLt
            modify fun s => { s with baseZeroMemo := s.baseZeroMemo.insert compBase hComp0 }
        let hg1 ← proveGuardOne addrK offK haddrK hloK hhiK hdefAddrK baseE hBase gE
        (← get).goal.withContext do
          let vW ← unfoldSymHead vE
          let addrLse ← match_expr vW with
            | SymTerm.app1 _ a => pure a
            | _ => throwError "slse16_eval_mvi: expected initCell"
          let hrowLt31 ← mkAppM ``lt_trans #[← mkAppM ``Slse16Ctx.hrow_lt #[info.ctxPrf],
            ← mkAppM ``Slse16Ctx.hmx_lt #[info.ctxPrf]]
          let sNat ← if k16 == 0 then
              mkAppM ``HMod.hMod #[info.t, mkNatLit 16]
            else
              mkAppM ``HAdd.hAdd #[← mkAppM ``HMod.hMod #[info.t, mkNatLit 16], mkNatLit k16]
          let sInt ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some sNat]
          let hs0 ← mkFreshExprMVar (← mkAppM ``LE.le #[toExpr (0 : ℤ), sInt]) .syntheticOpaque
          let _ ← Elab.runTactic hs0.mvarId! (← `(tactic| omega))
          let hsl ← mkFreshExprMVar (← mkAppM ``LT.lt #[sInt, toExpr ((2 : ℤ) ^ 31)]) .syntheticOpaque
          let _ ← Elab.runTactic hsl.mvarId! (← `(tactic| omega))
          let a1 ← mkAppM ``evalIntRV_lse_accum_addr_hbis #[
            ← mkAppM ``Slse16Ctx.he #[info.ctxPrf],
            ← mkAppM ``Slse16Ctx.hp72 #[info.ctxPrf],
            ← mkAppM ``Slse16Ctx.hp96 #[info.ctxPrf],
            ← mkAppM ``Slse16Ctx.hp104 #[info.ctxPrf],
            ← mkAppM ``Slse16Ctx.hrb19 #[info.ctxPrf],
            hRowLoc,
            ← mkAppM ``Slse16Ctx.hseq #[info.ctxPrf],
            ← mkAppM ``Slse16Ctx.hbmem #[info.ctxPrf],
            hSplitLoc,
            ← mkAppM ``Slse16Ctx.hrow0 #[info.ctxPrf],
            hrowLt31,
            ← mkAppM ``Slse16Ctx.hseq_pos #[info.ctxPrf],
            ← instantiateMVars hs0, ← instantiateMVars hsl]
          let ty1 ← whnf (← inferType a1)
          let a1Term := (ty1.getAppArgs[1]!).getAppArgs.back!
          let hAddr ← if ← isDefEq a1Term addrLse then pure a1 else
            mkAppM ``evalIntRV_lse_accum_addr_bshi #[
              ← mkAppM ``Slse16Ctx.he #[info.ctxPrf],
              ← mkAppM ``Slse16Ctx.hp72 #[info.ctxPrf],
              ← mkAppM ``Slse16Ctx.hp96 #[info.ctxPrf],
              ← mkAppM ``Slse16Ctx.hp104 #[info.ctxPrf],
              ← mkAppM ``Slse16Ctx.hrb19 #[info.ctxPrf],
              hRowLoc,
              ← mkAppM ``Slse16Ctx.hseq #[info.ctxPrf],
              ← mkAppM ``Slse16Ctx.hbmem #[info.ctxPrf],
              hSplitLoc,
              ← mkAppM ``Slse16Ctx.hrow0 #[info.ctxPrf],
              hrowLt31,
              ← mkAppM ``Slse16Ctx.hseq_pos #[info.ctxPrf],
              ← instantiateMVars hs0, ← instantiateMVars hsl]
          let hInit ← mkAppM ``evalRunVal_initCell_fp32 #[hAddr, hBounds, hxF]
          mkAppM ``evalRunVal_selp_take #[restE, hg1, hInit]
  | _ => throwError "slse16_eval_mvi: end of selp chain in proveSelpReadNum"

private partial def proveSelpReadNegInf (addrK : Expr) (offK : ℤ) (k16 : Nat)
    (haddrK hloK hhiK hdefAddrK : Expr) (hGe : Expr) (selpE : Expr) : SlseM Expr := do
  let info ← read
  let sW ← (← get).goal.withContext (unfoldSymHead selpE)
  match_expr sW with
  | SymTerm.app3 _ gE vE restE =>
    let baseE ← (← get).goal.withContext (guardBaseLeaf gE)
    let (_, _, eqAddrE, _) ← (← get).goal.withContext (parseBase baseE)
    let eqW ← (← get).goal.withContext (unfoldSymHead eqAddrE)
    let writeAddrE ← (← get).goal.withContext do
      match_expr eqW with | SymTerm.app2 _ wa _ => pure wa | _ => throwError "slse16_eval_mvi: bad eqAddr"
    let (offJ, _, _) ← (← get).goal.withContext (parseSwiz16WriteAddr writeAddrE)
    if offJ ≠ offK then
      let hg0 ← proveGuardZero addrK offK haddrK hloK hhiK hdefAddrK gE
      let hrest ← proveSelpReadNegInf addrK offK k16 haddrK hloK hhiK hdefAddrK hGe restE
      (← get).goal.withContext (mkAppM ``evalRunVal_selp_skip #[vE, hg0, hrest])
    else
      let (isLoad, hBase, _, _) ← evalMatchingBase addrK offK k16 haddrK baseE false hGe
      if isLoad then
        modify fun s => { s with baseZeroMemo := s.baseZeroMemo.insert baseE hBase }
        let hg0 ← proveGuardZero addrK offK haddrK hloK hhiK hdefAddrK gE
        let hrest ← proveSelpReadNegInf addrK offK k16 haddrK hloK hhiK hdefAddrK hGe restE
        (← get).goal.withContext (mkAppM ``evalRunVal_selp_skip #[vE, hg0, hrest])
      else
        if let some compBase ← (← get).goal.withContext (findCompanionBase offK restE) then
          if !(← get).baseZeroMemo.contains compBase then
            let (_, hComp0, _, _) ← evalMatchingBase addrK offK k16 haddrK compBase false hGe
            modify fun s => { s with baseZeroMemo := s.baseZeroMemo.insert compBase hComp0 }
        let hg1 ← proveGuardOne addrK offK haddrK hloK hhiK hdefAddrK baseE hBase gE
        (← get).goal.withContext do
          let hConst ← mkAppM ``evalRunVal_const #[info.rv, info.env, info.mem, toExpr (4286578688 : ℤ)]
          mkAppM ``evalRunVal_selp_take #[restE, hg1, hConst]
  | _ => throwError "slse16_eval_mvi: end of selp chain in proveSelpReadNegInf"

/-- Find `addrK` from the trailing `initShared addrK` of a `selp` chain. -/
private partial def findInitSharedAddr (e : Expr) : MetaM Expr := do
  let w ← unfoldSymHead e
  match_expr w with
  | SymTerm.app3 _ _ _ rest => findInitSharedAddr rest
  | SymTerm.app1 _ addr => return addr
  | _ => throwError "slse16_eval_mvi: expected initShared at tail of selp chain, got {w}"

/-- Parse `addrK`: either `tAddr0` (`offK = 0`) or `add tAddr0 (const offK)` (`offK > 0`). -/
private def parseReadAddrK (tAddr0 addrK : Expr) : MetaM (ℤ × Option Expr) := do
  if addrK == tAddr0 then return (0, none)
  let w ← unfoldSymHead addrK
  match_expr w with
  | SymTerm.app2 f _ rhs =>
    let f ← whnf f
    match_expr f with
    | Fn2.ibin op ity =>
      if (← whnf op).isConstOf ``IBin.add then
        let bas := (← whnf ity).getAppArgs[0]!
        let rw ← unfoldSymHead rhs
        match_expr rw with
        | SymTerm.const z =>
          let some zv ← slseIntLit? z | throwError "slse16_eval_mvi: non-lit read off {z}"
          return (zv, some bas)
        | _ => throwError "slse16_eval_mvi: expected const read off"
      else return (0, none)
    | _ => return (0, none)
  | _ => return (0, none)

/-- Prove the two-branch condition `(s < ns → ∃ b, evalIntRV ... cond = ...) ∧ (ns ≤ s → evalIntRV ... cond = some 0)` for one bucket. -/
private def proveBucketCond (condE : Expr) (k16 : Nat) : SlseM Expr := do
  let info ← read
  let cW ← (← get).goal.withContext (unfoldSymHead condE)
  let readE ← (← get).goal.withContext do
    match_expr cW with
    | SymTerm.app2 _ r _ => pure r
    | _ => throwError "slse16_eval_mvi: expected fsetp in bucket cond, got {cW}"
  let addrK ← (← get).goal.withContext (findInitSharedAddr readE)
  let (offK, basK?) ← (← get).goal.withContext (parseReadAddrK info.tAddr0 addrK)
  let (haddrK, hloK, hhiK, hdefAddrK) ← (← get).goal.withContext do
    let ha ← match basK? with
      | none => mkAppM ``Slse16Ctx.haddr0 #[info.ctxPrf]
      | some bas =>
        let hoff0 ← proveByDecide (← mkAppM ``LE.le #[toExpr (0 : ℤ), toExpr offK])
        let hoff1 ← proveByDecide (← mkAppM ``LT.lt #[toExpr (offK + 1024), toExpr ((2 : ℤ) ^ 32)])
        mkAppOptM ``Slse16Ctx.eval_addr_k
          #[none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
            none, none, none, none, none, none, none, none, none, none, none, none,
            some info.ctxPrf, some bas, some (toExpr offK), some hoff0, some hoff1]
    let hbnd ← if offK == 0 then mkAppM ``Slse16Ctx.addr0_bounds #[info.ctxPrf]
      else mkAppM ``Slse16Ctx.addr_k_bounds #[info.ctxPrf, toExpr offK]
    let hlo ← mkAppM ``And.left #[hbnd]
    let hhi ← mkAppM ``And.right #[hbnd]
    let hdef ← mkAppM ``definedRV_of_exact #[ha]
    pure (ha, hlo, hhi, hdef)
  let haddrKN ← noteLocal "ak" haddrK
  let hdefKN ← noteLocal "dak" hdefAddrK
  let sNat ← (← get).goal.withContext do
    if k16 == 0 then mkAppM ``HMod.hMod #[info.t, mkNatLit 16]
    else mkAppM ``HAdd.hAdd #[← mkAppM ``HMod.hMod #[info.t, mkNatLit 16], mkNatLit k16]
  let sInt ← (← get).goal.withContext (mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some sNat])
  let savedGoal := (← get).goal
  let ltTy ← savedGoal.withContext (mkAppM ``LT.lt #[sInt, info.ns])
  let geTy ← savedGoal.withContext (mkAppM ``LE.le #[info.ns, sInt])
  let hLtLam ← do
    let mLt ← savedGoal.withContext do
      let condEv ← mkAppM ``evalIntRV #[info.rv, info.env, info.mem, condE]
      let bPred ← withLocalDeclD `b (mkConst ``Bool) fun bF => do
        let iteE ← mkAppM ``ite #[← mkEq bF (mkConst ``Bool.true), toExpr (1 : ℤ), toExpr (0 : ℤ)]
        mkLambdaFVars #[bF] (← mkEq condEv (← mkAppM ``Option.some #[iteE]))
      let exTy ← mkAppM ``Exists #[bPred]
      mkFreshExprMVar (← mkArrow ltTy exTy) .syntheticOpaque
    let (hLtFv, gLt) ← mLt.mvarId!.intro `hlt
    let hLseAll ← gLt.withContext (mkAppM ``Slse16Ctx.hLSE #[info.ctxPrf, sNat, mkFVar hLtFv])
    let (lseFv, gLt) ← gLt.note `hlse hLseAll
    let hp0 ← gLt.withContext (mkAppM ``And.left #[mkFVar lseFv])
    let hpRest ← gLt.withContext (mkAppM ``And.right #[mkFVar lseFv])
    let hp64 ← gLt.withContext (mkAppM ``And.left #[hpRest])
    let hxEx ← gLt.withContext (mkAppM ``And.right #[hpRest])
    let hBounds ← gLt.withContext (mkAppM ``And.intro #[hp0, hp64])
    let (exFv, gLt) ← gLt.note `hxEx hxEx
    let subgoals ← gLt.cases exFv
    let some sg0 := subgoals[0]? | throwError "slse16_eval_mvi: cases on hxEx produced 0 subgoals"
    let gLt := sg0.mvarId
    let xF := sg0.fields[0]!
    let hxF := sg0.fields[1]!
    let (hRead, st1) ← ((proveSelpReadNum addrK offK k16 haddrKN hloK hhiK hdefKN (mkFVar hLtFv) xF hxF hBounds readE).run info).run { goal := gLt }
    let hFsetp ← st1.goal.withContext (mkAppM ``Slse16Ctx.fsetp_num_exists #[hRead])
    st1.goal.assign hFsetp
    instantiateMVars mLt
  let hGeLam ← do
    let mGe ← savedGoal.withContext do
      let condEv ← mkAppM ``evalIntRV #[info.rv, info.env, info.mem, condE]
      let eq0 ← mkEq condEv (← mkAppM ``Option.some #[toExpr (0 : ℤ)])
      mkFreshExprMVar (← mkArrow geTy eq0) .syntheticOpaque
    let (hGeFv, gGe) ← mGe.mvarId!.intro `hge
    let (hRead, st2) ← ((proveSelpReadNegInf addrK offK k16 haddrKN hloK hhiK hdefKN (mkFVar hGeFv) readE).run info).run { goal := gGe }
    let hFsetp ← st2.goal.withContext (mkAppM ``evalIntRV_fsetp_ne_neginf_neginf #[hRead])
    st2.goal.assign hFsetp
    instantiateMVars mGe
  let hBoth ← (← get).goal.withContext (mkAppM ``And.intro #[hLtLam, hGeLam])
  return hBoth

/-- Recursively evaluate the outer `M`-step `selp (fsetp ...) splitTerm acc` chain. -/
private partial def proveOuterMvi (term : Expr) : SlseM Expr := do
  let info ← read
  let w ← (← get).goal.withContext (unfoldSymHead term)
  match_expr w with
  | SymTerm.const _ =>
    (← get).goal.withContext do
      mkAppM ``evalIntRV_mvi_base_ex #[info.rv, info.env, info.mem,
        ← mkAppM ``Slse16Ctx.hmaxS0 #[info.ctxPrf], ← mkAppM ``Slse16Ctx.hns0 #[info.ctxPrf]]
  | SymTerm.app3 _ condE splitE accE =>
    let hAccEx ← proveOuterMvi accE
    let k16 ← (← get).goal.withContext do
      if splitE == info.tMod16 then return 0
      let sw ← unfoldSymHead splitE
      match_expr sw with
      | SymTerm.app2 _ _ rhs =>
        let rw ← unfoldSymHead rhs
        match_expr rw with
        | SymTerm.const z =>
          let some zv ← slseIntLit? z | throwError "slse16_eval_mvi: non-lit k16 {z}"
          return zv.toNat
        | _ => throwError "slse16_eval_mvi: bad splitE rhs {rw}"
      | _ => return 0
    let hSplit ← (← get).goal.withContext do
      if k16 == 0 then
        let h16 ← mkFreshExprMVar (← mkAppM ``LE.le #[toExpr (16 : ℤ), info.maxS]) .syntheticOpaque
        let _ ← Elab.runTactic h16.mvarId! (← `(tactic| omega))
        mkAppM ``Slse16Ctx.eval_split0 #[info.ctxPrf, ← instantiateMVars h16]
      else
        let hk ← mkFreshExprMVar (← mkAppM ``LE.le #[toExpr ((k16 : ℤ) + 16), info.maxS]) .syntheticOpaque
        let _ ← Elab.runTactic hk.mvarId! (← `(tactic| omega))
        mkAppM ``Slse16Ctx.eval_split_off #[info.ctxPrf, mkNatLit k16, ← instantiateMVars hk]
    let hCond ← proveBucketCond condE k16
    (← get).goal.withContext do
      let hMaxLe ← mkAppM ``Slse16Ctx.hmaxS_le #[info.ctxPrf]
      let lam ← withLocalDeclD `a (mkConst ``Int) fun aF => do
        let accTy := (← inferType hAccEx).getAppArgs[1]!.beta #[aF]
        withLocalDeclD `ha accTy fun haF => do
          mkLambdaFVars #[aF, haF] (← mkAppM ``evalIntRV_mvi_step #[hMaxLe, haF, hSplit, hCond])
      mkAppM ``Exists.elim #[hAccEx, lam]
  | _ => throwError "slse16_eval_mvi: unexpected outer term {w}"

/-- O(|DAG|) `kBlockM = 16` `sLSE` `max_valid_idx` replay tactic (`logS ∈ {4, 5, 6, 7, 8}`). -/
elab "slse16_eval_mvi" ctxStx:term : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ctxPrf ← elabTerm ctxStx none
    let ctxTy ← whnf (← inferType ctxPrf)
    let args := ctxTy.getAppArgs
    let n := args.size
    if n < 21 then throwError "slse16_eval_mvi: argument must have type Slse16Ctx, got {ctxTy}"
    let info : Slse16Info := {
      ctxPrf := ctxPrf,
      rv := args[n - 21]!, env := args[n - 20]!, mem := args[n - 19]!,
      L := args[n - 18]!, cid := args[n - 17]!, t := args[n - 16]!,
      tAct := args[n - 15]!, tRb47 := args[n - 14]!, tRb19 := args[n - 13]!,
      tMaxIdx := args[n - 12]!, tNs := args[n - 11]!, tSeq := args[n - 10]!,
      tBmem := args[n - 9]!, tMod16 := args[n - 8]!, tAddr0 := args[n - 7]!,
      rb := args[n - 6]!, mx := args[n - 5]!, ns := args[n - 4]!,
      seq := args[n - 3]!, bMem := args[n - 2]!, maxS := args[n - 1]!
    }
    let tgt ← instantiateMVars (← g.getType)
    let term ← match_expr tgt with
      | Exists _ pred =>
        let body := pred.bindingBody!
        match_expr body with
        | And eqE _ =>
          match_expr eqE with
          | Eq _ lhs _ => pure lhs.getAppArgs.back!
          | _ => throwError "slse16_eval_mvi: goal must start with evalIntRV _ _ _ term = some res"
        | _ => throwError "slse16_eval_mvi: goal body must be conjunction"
      | _ => throwError "slse16_eval_mvi: goal must be existential"
    let (prf, st) ← ((proveOuterMvi term).run info).run { goal := g }
    st.goal.assign prf
    replaceMainGoal []

end Slse16Tactic

end FA_3.FlashAttnFwdCombine.Common
