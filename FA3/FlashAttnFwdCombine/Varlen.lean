import FA3.FlashAttnFwdCombine.VarlenBase
import FA3.FlashAttnFwdCombine.NonVarlenDriver

/-! Shared `ProofCore`-only Varlen scalar, cut-fact, site-337 `ceilLog2`, and `bcast` replay
lemmas for all 27 `Varlen=1` `FA-3/FlashAttnFwdCombine` instances. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option maxHeartbeats 2400000

namespace FA_3.FlashAttnFwdCombine.Varlen

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)
open FA_3.FlashAttnFwdCombine.Common
open FA_3.FlashAttnFwdCombine.NonVarlen
open FA_3.FlashAttnFwdCombine.NonVarlenDriver
open FA_3.FlashAttnFwdCombine.VarlenBase

section Primitives

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem evalIntRV_cvtData_s32_s64 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} {v : ℤ}
    (ha : evalIntRV rv env M a = some v) (hv0 : 0 ≤ v) (hv31 : v < 2 ^ 31) :
    evalIntRV rv env M (.app1 (.cvtData none
      { rnd := none, ftz := false, sat := false, approx := false, full := false }
      (.int true .w64) (.int true .w32) .w64 .w32) a) = some v := by
  have hva := evalRunVal_of_evalIntRV ha
  have hts : toSigned .w32 v = v := toSigned_w32_of_lt hv31
  have hmod : v % 2 ^ 64 = v := Int.emod_eq_of_lt hv0 (by omega)
  have hchop : Val.chop .w32 .w32 (Val.int v : Val 𝕜) = some (.int v) := rfl
  have hbits : Val.bits? .w32 (Val.int v : Val 𝕜) = some v := rfl
  rw [evalIntRV, evalRunVal, hva]
  simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Fn1.instr,
    Scratch.run, exec, Thread.eval, Scratch.thread, Scratch.regs, Scratch.r, RegFile.get,
    CTy.ity, CTy.width, ITy.widen, Width.bits, withSome,
    Thread.set, RegFile.set, Thread.next, upd, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Nat.sub_self, Nat.one_ne_zero, ite_true, ite_false, ↓reduceIte,
    Bool.false_eq_true, reduceCtorEq, false_implies, implies_true, hchop, hbits, hts, hmod]
  · intro _ _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h

theorem evalIntRV_cvtData_s32_s64_signed {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} {v : ℤ}
    (ha : evalIntRV rv env M a = some v) :
    evalIntRV rv env M (.app1 (.cvtData none
      { rnd := none, ftz := false, sat := false, approx := false, full := false }
      (.int true .w64) (.int true .w32) .w64 .w32) a) = some (toSigned .w32 v % 2 ^ 64) := by
  have hva := evalRunVal_of_evalIntRV ha
  have hchop : Val.chop .w32 .w32 (Val.int v : Val 𝕜) = some (.int v) := rfl
  have hbits : Val.bits? .w32 (Val.int v : Val 𝕜) = some v := rfl
  rw [evalIntRV, evalRunVal, hva]
  simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal, Fn1.isData, Fn1.instr,
    Scratch.run, exec, Thread.eval, Scratch.thread, Scratch.regs, Scratch.r, RegFile.get,
    CTy.ity, CTy.width, ITy.widen, Width.bits, withSome,
    Thread.set, RegFile.set, Thread.next, upd, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Nat.sub_self, Nat.one_ne_zero, ite_true, ite_false, ↓reduceIte,
    Bool.false_eq_true, reduceCtorEq, false_implies, implies_true, hchop, hbits]
  · intro _ _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h

theorem evalIntRV_cvt_u32_u16 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} {v : ℤ}
    (ha : evalIntRV rv env M a = some v) :
    evalIntRV rv env M (.app1 (.cvt false .w32 false .w16 .w16) a) = some (v % 2 ^ 16) := by
  have hva := evalRunVal_of_evalIntRV ha
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, hva, Fn1.evalVal, Fn1.isData, Fn1.eval,
    Width.bits, toSigned]

theorem evalIntRV_setp_s16_lt0 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} {v : ℤ}
    (ha : evalIntRV rv env M a = some v) (hv0 : 0 ≤ v) (hv16 : v < 2 ^ 16) :
    evalIntRV rv env M (.app2 (.setp .lt ⟨.s, .w16⟩) a (.const 0)) =
      some (if 32768 ≤ v then 1 else 0) := by
  rw [evalIntRV_setp (c := .lt) (t := ⟨.s, .w16⟩) ha (evalIntRV_const _ _ _ 0)]
  have hm : v % 2 ^ 16 = v := Int.emod_eq_of_lt hv0 hv16
  simp only [ITy.read, toSigned, Width.bits, hm, Cmp.eval, Option.some.injEq]
  norm_num
  split_ifs <;> omega

theorem evalIntRV_zbin_max_int {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y) :
    evalIntRV rv env M (.app2 (.zbin .max .int) a b) = some (max x y) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Fn2.evalVal, ZBin.evalInt, ZTy.holds]

theorem evalIntRV_zbin_add_nat {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    evalIntRV rv env M (.app2 (.zbin .add .nat) a b) = some (x + y) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Fn2.evalVal, ZBin.evalInt, ZTy.holds, hx, hy]

theorem evalIntRV_zbin_sub_nat {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    evalIntRV rv env M (.app2 (.zbin .sub .nat) a b) = some (max (x - y) 0) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Fn2.evalVal, ZBin.evalInt, ZTy.holds, hx, hy]

theorem evalIntRV_zbin_pow_nat {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    evalIntRV rv env M (.app2 (.zbin .pow .nat) a b) = some (x ^ y.toNat) := by
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Fn2.evalVal, ZBin.evalInt, ZTy.holds, hx, hy, not_lt.mpr hy]

theorem evalIntRV_selp_true_int {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c a b : SymTerm} {v : ℤ}
    (hc : evalIntRV rv env M c = some 1) (ha : evalIntRV rv env M a = some v) :
    evalIntRV rv env M (.app3 .selp c a b) = some v := by
  rw [evalIntRV, evalRunVal_selp_true hc, ← evalIntRV, ha]

theorem evalIntRV_selp_false_int {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c a b : SymTerm} {v : ℤ}
    (hc : evalIntRV rv env M c = some 0) (hb : evalIntRV rv env M b = some v) :
    evalIntRV rv env M (.app3 .selp c a b) = some v := by
  rw [evalIntRV, evalRunVal_selp_false hc (by decide), ← evalIntRV, hb]

theorem evalIntRV_pbin_and_left0 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} (ha : evalIntRV rv env M a = some 0) :
    evalIntRV rv env M (.app2 (.pbin .and) a b) = some 0 :=
  evalIntRV_pbin_and_left0_ex b ha

theorem evalIntRV_pbin_and_right0 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} (hb : evalIntRV rv env M b = some 0) :
    evalIntRV rv env M (.app2 (.pbin .and) a b) = some 0 :=
  evalIntRV_pbin_and_right0_ex a hb

theorem evalIntRV_pbin_or_both0 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} (ha : evalIntRV rv env M a = some 0) (hb : evalIntRV rv env M b = some 0) :
    evalIntRV rv env M (.app2 (.pbin .or) a b) = some 0 := by
  rw [evalIntRV_pbin_or ha hb]; rfl

theorem cutLine_vacuous_of_runs_zero {E : StructuralSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {cl : CutLineSummary}
    (h0 : ∀ cid t, InGrid L E.ntid cid t →
      evalIntRV rv (threadEnv L cid t) M₀ cl.runs = some 0) :
    E.CutLineHoldsAtRV L M₀ rv cl := by
  intro _ cid t hg hruns
  have hr0 := h0 cid t hg
  rw [holdsInRV_iff_evalIntRV hr0] at hruns
  exact absurd hruns (by decide)

theorem cutLine_vacuous_of_not_holds {E : StructuralSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {cl : CutLineSummary}
    (hnot : ∀ cid t, InGrid L E.ntid cid t → ¬ HoldsInRV rv (threadEnv L cid t) M₀ cl.runs) :
    E.CutLineHoldsAtRV L M₀ rv cl :=
  fun _ cid t hg hruns => absurd hruns (hnot cid t hg)

theorem not_holdsInRV_pbin_and_left {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} (ha : ¬ HoldsInRV rv env M a) :
    ¬ HoldsInRV rv env M (.app2 (.pbin .and) a b) :=
  fun h => ha (holdsInRV_pbin_and_elim h).1

theorem not_holdsInRV_pbin_and_right {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} (hb : ¬ HoldsInRV rv env M b) :
    ¬ HoldsInRV rv env M (.app2 (.pbin .and) a b) :=
  fun h => hb (holdsInRV_pbin_and_elim h).2

theorem not_holdsInRV_iter0_le_threadEnv {rv : RunVal 𝕜} {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {M₀ : Mem 𝕜} :
    ¬ HoldsInRV rv (threadEnv L cid t) M₀
      (.app2 (.setp .le ⟨.u, .w64⟩) (.const 0) (.var (.iter 0))) := by
  intro h
  simp [HoldsInRV, evalRunVal, withRunVal, threadEnv, launchEnv, Option.bind_eq_bind] at h

theorem evalIntRV_env_sharedLoad {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t s p : ℕ} {w : Width} {v : ℤ}
    (he : EnvAgrees L cid t env)
    (h : rv.sharedLoad s p w cid.x cid.y cid.z = some (.int v)) :
    evalIntRV rv env M₀ (.var (.sharedLoad s p w)) = some v := by
  simp [evalIntRV, evalRunVal, withRunVal, he.hcx, he.hcy, he.hcz, h]

theorem evalIntRV_env_ctaTrips {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t s : ℕ} {v : ℤ}
    (he : EnvAgrees L cid t env)
    (h : rv.ctaTrips s cid.x = some v) :
    evalIntRV rv env M₀ (.var (.ctaTrips s)) = some v := by
  simp [evalIntRV, evalRunVal, withRunVal, he.hcx, h]

theorem evalIntRV_popc_b32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} {x : ℤ} (ha : evalIntRV rv env M a = some x) :
    evalIntRV rv env M (.app1 (.popc ⟨.b, .w32⟩) a) =
      some (((List.range Width.w32.bits).countP (bitsOf Width.w32 x).testBit : ℕ) : ℤ) := by
  have hva := evalRunVal_of_evalIntRV ha
  simp [evalIntRV, evalRunVal, Option.bind_eq_bind, hva, Fn1.evalVal, Fn1.isData, Fn1.eval]

theorem popc_w32_le (x : ℤ) :
    ((List.range Width.w32.bits).countP (bitsOf Width.w32 x).testBit : ℤ) ≤ 32 := by
  have h : (List.range Width.w32.bits).countP (bitsOf Width.w32 x).testBit ≤ (List.range Width.w32.bits).length :=
    List.countP_le_length
  rw [List.length_range] at h
  exact_mod_cast h

theorem testBit_add_two_pow_of_lt {acc n k : Nat} (hacc : acc < 2 ^ n) :
    (acc + 2 ^ n).testBit k = (acc.testBit k || decide (k = n)) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rcases lt_trichotomy k n with hlt | rfl | hgt
  · have hkn : k ≠ n := by omega
    have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hmul : (acc + 2 ^ n) / 2 ^ k = acc / 2 ^ k + 2 ^ (n - k) := by
      rw [hpow, Nat.mul_comm (2 ^ k), Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
    have heven : 2 ^ (n - k) % 2 = 0 := by
      have : n - k = (n - k - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    rw [hmul]; simp [hkn]; omega
  · have hdiv1 : (acc + 2 ^ k) / 2 ^ k = 1 := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hacc]
    simp [hdiv1]
  · have hkn : k ≠ n := by omega
    have hle : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt1 : acc + 2 ^ n < 2 ^ k := by rw [Nat.pow_succ] at hle; omega
    have hlt2 : acc < 2 ^ k := by omega
    rw [Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]
    simp [hkn]

def ballotMaskN (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => ballotMaskN P n + if P n then 2 ^ n else 0

theorem ballotMaskN_lt (P : Nat → Bool) : ∀ n, ballotMaskN P n < 2 ^ n
  | 0 => by simp [ballotMaskN]
  | n + 1 => by
    have ih := ballotMaskN_lt P n
    simp only [ballotMaskN, Nat.pow_succ]
    cases P n <;> simp <;> omega

theorem ballotMaskN_testBit (P : Nat → Bool) : ∀ n k,
    (ballotMaskN P n).testBit k = (decide (k < n) && P k)
  | 0, k => by simp [ballotMaskN]
  | n + 1, k => by
    simp only [ballotMaskN]
    cases hPn : P n
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ballotMaskN_testBit P n k]
      by_cases hkn : k = n
      · subst hkn; simp [hPn]
      · have : (k < n + 1) ↔ (k < n) := by omega
        simp [this]
    · simp only [↓reduceIte, testBit_add_two_pow_of_lt (ballotMaskN_lt P n), ballotMaskN_testBit P n k]
      by_cases hkn : k = n
      · subst hkn; simp [hPn]
      · have : (k < n + 1) ↔ (k < n) := by omega
        simp [this, hkn]

theorem countP_range_downward_closed {P : Nat → Bool} {n : Nat}
    (hdown : ∀ i j, i ≤ j → j < n → P j = true → P i = true) :
    let p := (List.range n).countP P
    p ≤ n ∧ (∀ k < n, P k = true ↔ k < p) := by
  have hp_le : (List.range n).countP P ≤ n := by
    have := List.countP_le_length (p := P) (l := List.range n)
    rwa [List.length_range] at this
  refine ⟨hp_le, fun k hk => ?_⟩
  have hsplit : List.range n = List.range k ++ (List.range (n - k)).map (· + k) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      by_cases hik : i < k
      · rw [List.getElem_range, List.getElem_append_left (by simp [hik]), List.getElem_range]
      · rw [List.getElem_range, List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range]
        simp; omega
  have hcp : (List.range n).countP P = (List.range k).countP P + ((List.range (n - k)).map (· + k)).countP P := by
    rw [hsplit, List.countP_append]
  constructor
  · intro hPk
    have hleft : (List.range k).countP P = k := by
      rw [List.countP_eq_length.mpr (fun x hx => hdown x k (by rw [List.mem_range] at hx; omega) hk hPk),
        List.length_range]
    have hright : 1 ≤ ((List.range (n - k)).map (· + k)).countP P := by
      have hmem : k ∈ (List.range (n - k)).map (· + k) := by
        rw [List.mem_map]; exact ⟨0, List.mem_range.mpr (by omega), by omega⟩
      have hpos : 0 < ((List.range (n - k)).map (· + k)).countP P := List.countP_pos_iff.mpr ⟨k, hmem, hPk⟩
      omega
    omega
  · intro hkp
    by_contra hPk
    have hPkF : P k = false := by cases h : P k <;> simp_all
    have hright : ((List.range (n - k)).map (· + k)).countP P = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [List.mem_range] at hj
      intro hPj
      have := hdown k (j + k) (by omega) (by omega) hPj
      rw [hPkF] at this; exact absurd this (by decide)
    have hleft_le : (List.range k).countP P ≤ k := by
      have := List.countP_le_length (p := P) (l := List.range k)
      rwa [List.length_range] at this
    omega

theorem ballot_popc_last_true {P : Nat → Bool}
    (hdown : ∀ i j, i ≤ j → j < 32 → P j = true → P i = true)
    (hne : ballotMaskN P 32 ≠ 0) :
    let m : ℤ := (ballotMaskN P 32 : ℤ)
    let p : Nat := (List.range Width.w32.bits).countP (bitsOf Width.w32 m).testBit
    1 ≤ p ∧ p ≤ 32 ∧ P (p - 1) = true := by
  have hlt := ballotMaskN_lt P 32
  have hbits : bitsOf Width.w32 (ballotMaskN P 32 : ℤ) = ballotMaskN P 32 := by
    unfold bitsOf Width.bits
    have : (ballotMaskN P 32 : ℤ) % (2 ^ 32 : ℤ) = (ballotMaskN P 32 : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)
    rw [this]; exact Int.toNat_natCast _
  have hpeq : (List.range Width.w32.bits).countP (bitsOf Width.w32 (ballotMaskN P 32 : ℤ)).testBit =
      (List.range 32).countP P := by
    rw [hbits]; unfold Width.bits
    apply List.countP_congr
    intro x hx
    rw [List.mem_range] at hx
    simp [ballotMaskN_testBit P 32 x, hx]
  obtain ⟨hle, hiff⟩ := countP_range_downward_closed hdown
  have hpos : 0 < (List.range 32).countP P := by
    by_contra h0
    have hzero : (List.range 32).countP P = 0 := by omega
    apply hne
    apply Nat.eq_of_testBit_eq
    intro k
    rw [ballotMaskN_testBit P 32 k, Nat.zero_testBit]
    by_cases hk : k < 32
    · have hfalse : P k = false := by
        cases h : P k
        · rfl
        · have := (hiff k hk).mp h; omega
      simp [hk, hfalse]
    · simp [hk]
  refine ⟨by rw [hpeq]; omega, by rw [hpeq]; exact hle, ?_⟩
  rw [hpeq]
  exact (hiff _ (by omega)).mpr (by omega)

end Primitives

section Site337

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

def clz31Step (x : SymTerm) (bit : ℕ) (res : ℤ) (rest : SymTerm) : SymTerm :=
  .app3 .selp (.app2 (.setp .ne ⟨.s, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) x (.const ((2 ^ bit : ℕ) : ℤ))) (.const 0))
    (.const res) rest

def clz31Term (x : SymTerm) : SymTerm :=
  let t0 := SymTerm.app3 .selp
    (.app2 (.setp .eq ⟨.b, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) x (.const 1)) (.const 1))
    (.const 31) (.const 32)
  let t14 :=
    clz31Step x 14 17 (clz31Step x 13 18 (clz31Step x 12 19 (clz31Step x 11 20 (clz31Step x 10 21
      (clz31Step x 9 22 (clz31Step x 8 23 (clz31Step x 7 24 (clz31Step x 6 25 (clz31Step x 5 26
        (clz31Step x 4 27 (clz31Step x 3 28 (clz31Step x 2 29 (clz31Step x 1 30 t0)))))))))))))
  let t15 := SymTerm.app3 .selp
    (.app2 (.setp .lt ⟨.s, .w16⟩) (.app1 (.cvt false .w32 false .w16 .w16) x) (.const 0))
    (.const 16) t14
  clz31Step x 30 1 (clz31Step x 29 2 (clz31Step x 28 3 (clz31Step x 27 4 (clz31Step x 26 5
    (clz31Step x 25 6 (clz31Step x 24 7 (clz31Step x 23 8 (clz31Step x 22 9 (clz31Step x 21 10
      (clz31Step x 20 11 (clz31Step x 19 12 (clz31Step x 18 13 (clz31Step x 17 14 (clz31Step x 16 15 t15))))))))))))))

def ceilLog2Term (x : SymTerm) : SymTerm :=
  let isPow2 := SymTerm.app2 (.setp .eq ⟨.s, .w32⟩)
    (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) x (.const 4294967295)) x) (.const 0)
  .app2 (.ibin .sub ⟨.s, .w32⟩)
    (.app3 .selp isPow2 (.const 31) (.const 32))
    (.app3 .selp (.app2 (.setp .lt ⟨.s, .w32⟩) x (.const 0)) (.const 0) (clz31Term x))

private def clz31Aux (n : ℕ) : ℕ → ℕ
  | 0 => if (n &&& 1) = 1 then 31 else 32
  | k + 1 => if n.testBit (k + 1) then 31 - (k + 1) else clz31Aux n k

private theorem nat_and_two_pow_ne_zero_iff (n bit : ℕ) :
    (n &&& 2 ^ bit) ≠ 0 ↔ n.testBit bit = true := by
  constructor
  · intro hne
    by_contra hf
    have hfb : n.testBit bit = false := by cases h : n.testBit bit <;> simp_all
    apply hne
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : bit = i
    · subst hi; simp [hfb]
    · simp [hi]
  · intro ht h0
    have h := congrArg (fun m => m.testBit bit) h0
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit] at h
    simp [ht] at h

private theorem nat_testBit_iff_div_mod (n k : ℕ) :
    n.testBit k = true ↔ (n / 2 ^ k) % 2 = 1 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp

private theorem nat_mod_65536_ge_iff (n : ℕ) :
    32768 ≤ n % 65536 ↔ n.testBit 15 = true := by
  rw [nat_testBit_iff_div_mod, show (2 : ℕ) ^ 15 = 32768 by decide]
  omega

private theorem clz31Aux_bounds (n : ℕ) : ∀ k : ℕ, k ≤ 30 → n < 2 ^ (k + 1) → 1 ≤ n →
    let m := 31 - clz31Aux n k
    clz31Aux n k ≤ 31 ∧ m ≤ k ∧ 2 ^ m ≤ n ∧ n < 2 ^ (m + 1) := by
  intro k
  induction k with
  | zero =>
    intro _ hlt hge
    have hn1 : n = 1 := by omega
    subst hn1
    simp [clz31Aux]
  | succ k ih =>
    intro hk hlt hge
    unfold clz31Aux
    by_cases hb : n.testBit (k + 1) = true
    · simp only [hb, ↓reduceIte]
      have hdiv : (n / 2 ^ (k + 1)) % 2 = 1 := (nat_testBit_iff_div_mod n (k + 1)).mp hb
      have hge_pow : 2 ^ (k + 1) ≤ n := by
        by_contra hlt'
        have : n / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
        omega
      refine ⟨by omega, by omega, ?_, ?_⟩
      · have hm : 31 - (31 - (k + 1)) = k + 1 := by omega
        rw [hm]; exact hge_pow
      · have hm : 31 - (31 - (k + 1)) = k + 1 := by omega
        rw [hm]; exact hlt
    · simp only [hb, ↓reduceIte]
      have hdiv : (n / 2 ^ (k + 1)) % 2 ≠ 1 := fun h => hb ((nat_testBit_iff_div_mod n (k + 1)).mpr h)
      have hq_lt2 : n / 2 ^ (k + 1) < 2 :=
        (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact hlt)
      have hq0 : n / 2 ^ (k + 1) = 0 := by
        generalize n / 2 ^ (k + 1) = q at hdiv hq_lt2
        omega
      have hn_lt : n < 2 ^ (k + 1) := by
        by_contra hge'
        have hpos : 1 ≤ n / 2 ^ (k + 1) := Nat.div_pos (Nat.not_lt.mp hge') (by positivity)
        omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega) hn_lt hge
      exact ⟨h1, Nat.le_succ_of_le h2, h3, h4⟩

private theorem pow2_and_pred_eq_zero_iff {n m : ℕ} (hlo : 2 ^ m ≤ n) (hhi : n < 2 ^ (m + 1)) :
    ((n - 1) &&& n = 0) ↔ n = 2 ^ m := by
  constructor
  · intro h0
    by_contra hne
    have hgt : 2 ^ m < n := by omega
    have h1 : n.testBit m = true := by
      rw [nat_testBit_iff_div_mod]
      have hq1 : n / 2 ^ m = 1 := by
        apply Nat.div_eq_of_lt_le (by omega)
        simpa [Nat.pow_succ, Nat.mul_comm] using hhi
      omega
    have h2 : (n - 1).testBit m = true := by
      rw [nat_testBit_iff_div_mod]
      have hq1 : (n - 1) / 2 ^ m = 1 := by
        apply Nat.div_eq_of_lt_le (by omega)
        have : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      omega
    have h := congrArg (fun k => k.testBit m) h0
    rw [Nat.testBit_and, h1, h2, Nat.zero_testBit] at h
    exact Bool.noConfusion h
  · intro rfl
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : m = i
    · subst hi
      have hlt : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt (by positivity) (by omega)
      rw [Nat.testBit_lt_two_pow hlt]; rfl
    · simp [hi]

private theorem evalIntRV_clz31_step {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {x rest : SymTerm} {n bit res : ℕ} {vRest : ℕ}
    (hx : evalIntRV rv env M x = some (n : ℤ)) (hn : n < 2 ^ 31)
    (hbit : bit ≤ 30) (hres : res < 32)
    (hrest : evalIntRV rv env M rest = some (vRest : ℤ)) :
    evalIntRV rv env M (clz31Step x bit (res : ℤ) rest) =
      some (if n.testBit bit then (res : ℤ) else (vRest : ℤ)) := by
  have hpow_lt : (2 ^ bit : ℕ) < 2 ^ 31 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hand := evalIntRV_and32 (bas := .b) hx (evalIntRV_const _ _ _ ((2 ^ bit : ℕ) : ℤ))
    (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by omega)
  simp only [Int.toNat_natCast] at hand
  have hand_lt : (n &&& 2 ^ bit) < 2 ^ 31 :=
    Nat.lt_of_le_of_lt Nat.and_le_right hpow_lt
  have hne := evalIntRV_setp_s32 (c := .ne) hand (evalIntRV_const _ _ _ 0)
  rw [toSigned_w32_of_lt (by exact_mod_cast hand_lt), toSigned_w32_of_lt (by norm_num)] at hne
  by_cases hb : n.testBit bit = true
  · have hnz : ((n &&& 2 ^ bit : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast (nat_and_two_pow_ne_zero_iff n bit).mpr hb
    have h1 : evalIntRV rv env M (.app2 (.setp .ne ⟨.s, .w32⟩)
        (.app2 (.ibin .and ⟨.b, .w32⟩) x (.const ((2 ^ bit : ℕ) : ℤ))) (.const 0)) = some 1 := by
      rw [hne, Option.some.injEq]; simp only [Cmp.eval, bne_iff_ne, ne_eq, hnz, not_false_eq_true, decide_true, ↓reduceIte]
    simp only [hb, ↓reduceIte]
    exact evalIntRV_selp_true_int h1 (evalIntRV_const _ _ _ _)
  · have hfb : n.testBit bit = false := by cases h : n.testBit bit <;> simp_all
    have hz : (n &&& 2 ^ bit) = 0 := by
      by_contra hne0; exact absurd ((nat_and_two_pow_ne_zero_iff n bit).mp hne0) (by simp [hfb])
    have h0 : evalIntRV rv env M (.app2 (.setp .ne ⟨.s, .w32⟩)
        (.app2 (.ibin .and ⟨.b, .w32⟩) x (.const ((2 ^ bit : ℕ) : ℤ))) (.const 0)) = some 0 := by
      rw [hne, Option.some.injEq]; simp only [Cmp.eval, hz, Nat.cast_zero]; rfl
    simp only [hfb, Bool.false_eq_true, ↓reduceIte]
    exact evalIntRV_selp_false_int h0 hrest

theorem evalIntRV_ceilLog2Term {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {x : SymTerm} {n : ℕ}
    (hx : evalIntRV rv env M x = some (n : ℤ)) (hn2 : 2 ≤ n) (hn31 : n < 2 ^ 31) :
    ∃ v : ℕ, evalIntRV rv env M (ceilLog2Term x) = some (v : ℤ) ∧
      1 ≤ v ∧ v ≤ 31 ∧ 2 ^ (v - 1) < n ∧ n ≤ 2 ^ v := by
  have ht0 : evalIntRV rv env M
      (.app3 .selp (.app2 (.setp .eq ⟨.b, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) x (.const 1)) (.const 1))
        (.const 31) (.const 32)) = some (clz31Aux n 0 : ℤ) := by
    have ha := evalIntRV_and32 (bas := .b) hx (evalIntRV_const _ _ _ 1)
      (Int.natCast_nonneg _) (by omega) (by norm_num) (by norm_num)
    simp only [Int.toNat_natCast, show (1 : ℤ).toNat = 1 from rfl] at ha
    have heq := evalIntRV_setp (c := .eq) (t := ⟨.b, .w32⟩) ha (evalIntRV_const _ _ _ 1)
    have hlt1 : (n &&& 1) < 2 := by rw [Nat.and_one_is_mod]; omega
    simp only [ITy.read, Width.bits, Cmp.eval, reduceCtorEq, ↓reduceIte,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : ((n &&& 1 : ℕ) : ℤ) < 2 ^ 32),
      Int.emod_eq_of_lt (by norm_num : (0 : ℤ) ≤ 1) (by norm_num : (1 : ℤ) < 2 ^ 32)] at heq
    unfold clz31Aux
    by_cases h1 : (n &&& 1) = 1
    · simp only [h1, ↓reduceIte]
      have h1' : evalIntRV rv env M (.app2 (.setp .eq ⟨.b, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) x (.const 1)) (.const 1)) = some 1 := by
        rw [heq, Option.some.injEq]; simp only [h1, Nat.cast_one]; rfl
      exact evalIntRV_selp_true_int h1' (evalIntRV_const _ _ _ 31)
    · simp only [h1, ↓reduceIte]
      have h0' : evalIntRV rv env M (.app2 (.setp .eq ⟨.b, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) x (.const 1)) (.const 1)) = some 0 := by
        have hne1 : ((n &&& 1 : ℕ) : ℤ) ≠ 1 := by exact_mod_cast h1
        rw [heq, Option.some.injEq]; simp only [hne1, decide_false]; rfl
      exact evalIntRV_selp_false_int h0' (evalIntRV_const _ _ _ 32)
  have hstep : ∀ k (rest : SymTerm), k ≤ 29 →
      evalIntRV rv env M rest = some (clz31Aux n k : ℤ) →
      evalIntRV rv env M (clz31Step x (k + 1) ((31 - (k + 1) : ℕ) : ℤ) rest) =
        some (clz31Aux n (k + 1) : ℤ) := by
    intro k rest hk hrest
    have h := evalIntRV_clz31_step (bit := k + 1) (res := 31 - (k + 1)) hx hn31 (by omega) (by omega) hrest
    rw [h, Option.some.injEq, clz31Aux.eq_2]
    by_cases hb : n.testBit (k + 1) = true
    · simp only [hb, ↓reduceIte]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
  let t0 : SymTerm := .app3 .selp (.app2 (.setp .eq ⟨.b, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) x (.const 1)) (.const 1))
    (.const 31) (.const 32)
  have ht1  := hstep 0 t0 (by omega) ht0
  have ht2  := hstep 1 _ (by omega) ht1
  have ht3  := hstep 2 _ (by omega) ht2
  have ht4  := hstep 3 _ (by omega) ht3
  have ht5  := hstep 4 _ (by omega) ht4
  have ht6  := hstep 5 _ (by omega) ht5
  have ht7  := hstep 6 _ (by omega) ht6
  have ht8  := hstep 7 _ (by omega) ht7
  have ht9  := hstep 8 _ (by omega) ht8
  have ht10 := hstep 9 _ (by omega) ht9
  have ht11 := hstep 10 _ (by omega) ht10
  have ht12 := hstep 11 _ (by omega) ht11
  have ht13 := hstep 12 _ (by omega) ht12
  have ht14 := hstep 13 _ (by omega) ht13
  let t14 : SymTerm :=
    clz31Step x 14 17 (clz31Step x 13 18 (clz31Step x 12 19 (clz31Step x 11 20 (clz31Step x 10 21
      (clz31Step x 9 22 (clz31Step x 8 23 (clz31Step x 7 24 (clz31Step x 6 25 (clz31Step x 5 26
        (clz31Step x 4 27 (clz31Step x 3 28 (clz31Step x 2 29 (clz31Step x 1 30 t0)))))))))))))
  have ht14' : evalIntRV rv env M t14 = some (clz31Aux n 14 : ℤ) := ht14
  have ht15 : evalIntRV rv env M
      (.app3 .selp (.app2 (.setp .lt ⟨.s, .w16⟩) (.app1 (.cvt false .w32 false .w16 .w16) x) (.const 0))
        (.const 16) t14) = some (clz31Aux n 15 : ℤ) := by
    have hcvt := evalIntRV_cvt_u32_u16 hx
    have hlt := evalIntRV_setp_s16_lt0 hcvt (Int.emod_nonneg _ (by norm_num)) (Int.emod_lt_of_pos _ (by norm_num))
    have hm16 : ((n : ℤ) % 2 ^ 16) = ((n % 65536 : ℕ) : ℤ) := by omega
    rw [hm16] at hlt
    rw [clz31Aux.eq_2]
    by_cases hb15 : n.testBit 15 = true
    · have hge : (32768 : ℤ) ≤ ((n % 65536 : ℕ) : ℤ) := by exact_mod_cast (nat_mod_65536_ge_iff n).mpr hb15
      simp only [hb15, ↓reduceIte]
      have hlt1 : evalIntRV rv env M (.app2 (.setp .lt ⟨.s, .w16⟩) (.app1 (.cvt false .w32 false .w16 .w16) x) (.const 0)) = some 1 := by
        rw [hlt, Option.some.injEq, if_pos hge]
      exact evalIntRV_selp_true_int hlt1 (evalIntRV_const _ _ _ 16)
    · have hlt' : ¬ ((32768 : ℤ) ≤ ((n % 65536 : ℕ) : ℤ)) := by
        intro hge; exact hb15 ((nat_mod_65536_ge_iff n).mp (by exact_mod_cast hge))
      simp only [hb15, Bool.false_eq_true, ↓reduceIte]
      have hlt0 : evalIntRV rv env M (.app2 (.setp .lt ⟨.s, .w16⟩) (.app1 (.cvt false .w32 false .w16 .w16) x) (.const 0)) = some 0 := by
        rw [hlt, Option.some.injEq, if_neg hlt']
      exact evalIntRV_selp_false_int hlt0 ht14'
  have ht16 := hstep 15 _ (by omega) ht15
  have ht17 := hstep 16 _ (by omega) ht16
  have ht18 := hstep 17 _ (by omega) ht17
  have ht19 := hstep 18 _ (by omega) ht18
  have ht20 := hstep 19 _ (by omega) ht19
  have ht21 := hstep 20 _ (by omega) ht20
  have ht22 := hstep 21 _ (by omega) ht21
  have ht23 := hstep 22 _ (by omega) ht22
  have ht24 := hstep 23 _ (by omega) ht23
  have ht25 := hstep 24 _ (by omega) ht24
  have ht26 := hstep 25 _ (by omega) ht25
  have ht27 := hstep 26 _ (by omega) ht26
  have ht28 := hstep 27 _ (by omega) ht27
  have ht29 := hstep 28 _ (by omega) ht28
  have ht30 := hstep 29 _ (by omega) ht29
  have hclz : evalIntRV rv env M (clz31Term x) = some (clz31Aux n 30 : ℤ) := ht30
  have hlt0 : evalIntRV rv env M (.app2 (.setp .lt ⟨.s, .w32⟩) x (.const 0)) = some 0 := by
    have h := evalIntRV_setp_s32 (c := .lt) hx (evalIntRV_const _ _ _ 0)
    rw [toSigned_w32_of_lt (by exact_mod_cast hn31), toSigned_w32_of_lt (by norm_num)] at h
    simpa [Cmp.eval, show ¬((n : ℤ) < 0) by omega] using h
  have hrhs := evalIntRV_selp_false_int (a := .const 0) hlt0 hclz
  have hpred : evalIntRV rv env M (.app2 (.ibin .add ⟨.s, .w32⟩) x (.const 4294967295)) = some ((n - 1 : ℕ) : ℤ) := by
    have h := evalIntRV_add32 (bas := .s) hx (evalIntRV_const _ _ _ 4294967295)
    rw [h, Option.some.injEq]; omega
  have hand := evalIntRV_and32 (bas := .b) hpred hx
    (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by omega)
  simp only [Int.toNat_natCast] at hand
  have hand_lt : ((n - 1) &&& n) < 2 ^ 31 := Nat.lt_of_le_of_lt Nat.and_le_right hn31
  have hisp := evalIntRV_setp_s32 (c := .eq) hand (evalIntRV_const _ _ _ 0)
  rw [toSigned_w32_of_lt (by exact_mod_cast hand_lt), toSigned_w32_of_lt (by norm_num)] at hisp
  obtain ⟨hclz_le, hm_le, hlo, hhi⟩ := clz31Aux_bounds n 30 (by omega) hn31 (by omega)
  set m := 31 - clz31Aux n 30
  have hm1 : 1 ≤ m := by
    by_contra hm0; have hm0' : m = 0 := by omega
    rw [hm0'] at hhi; simp at hhi; omega
  by_cases hp2 : (n - 1) &&& n = 0
  · have hn_eq : n = 2 ^ m := (pow2_and_pred_eq_zero_iff hlo hhi).mp hp2
    have h1 : evalIntRV rv env M (.app2 (.setp .eq ⟨.s, .w32⟩)
        (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) x (.const 4294967295)) x) (.const 0)) = some 1 := by
      simpa [Cmp.eval, hp2] using hisp
    have hlhs := evalIntRV_selp_true_int (b := .const 32) h1 (evalIntRV_const _ _ _ 31)
    have hsub := evalIntRV_sub32_exact (bas := .s) hlhs hrhs (by omega) (by omega)
    refine ⟨m, ?_, hm1, by omega, ?_, by rw [hn_eq]⟩
    · dsimp only [ceilLog2Term]; rw [hsub, Option.some.injEq]; omega
    · rw [hn_eq]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  · have hn_ne : n ≠ 2 ^ m := fun heq => hp2 ((pow2_and_pred_eq_zero_iff hlo hhi).mpr heq)
    have h0 : evalIntRV rv env M (.app2 (.setp .eq ⟨.s, .w32⟩)
        (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) x (.const 4294967295)) x) (.const 0)) = some 0 := by
      have : ((n - 1 &&& n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hp2
      rw [hisp, Option.some.injEq]; simp only [Cmp.eval, this, decide_false]; rfl
    have hlhs := evalIntRV_selp_false_int (a := .const 31) h0 (evalIntRV_const _ _ _ 32)
    have hsub := evalIntRV_sub32_exact (bas := .s) hlhs hrhs (by omega) (by omega)
    refine ⟨m + 1, ?_, by omega, by omega, ?_, by omega⟩
    · dsimp only [ceilLog2Term]; rw [hsub, Option.some.injEq]; omega
    · simp only [Nat.add_sub_cancel]; omega

end Site337

section VarlenCore

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem evalIntRV_vl_algo0 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (halgo : paramInt L 288 .w32 = 0) :
    evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 0)) = some 1 ∧
    evalIntRV rv env M₀ (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 1)) = some 1 ∧
    evalIntRV rv env M₀ (.app2 (.pbin .and)
      (.app1 .pnot (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 0)))
      (.app1 .pnot (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 1)))) = some 0 ∧
    evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 288 .w32)) (.const 0)) = some 1 ∧
    evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 1)) = some 0 := by
  have hp := evalIntRV_env_param (rv := rv) he M₀ F.hload_288
  rw [halgo] at hp
  have h25 : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 0)) = some 1 := by
    simpa [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval] using
      evalIntRV_setp_s32 (c := .eq) hp (evalIntRV_const _ _ _ 0)
  have h26 : evalIntRV rv env M₀ (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 1)) = some 1 := by
    simpa [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31),
      toSigned_w32_of_lt (by norm_num : (1 : ℤ) < 2 ^ 31), Cmp.eval] using
      evalIntRV_setp_s32 (c := .ne) hp (evalIntRV_const _ _ _ 1)
  have h27 : evalIntRV rv env M₀ (.app2 (.pbin .and)
      (.app1 .pnot (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 0)))
      (.app1 .pnot (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 1)))) = some 0 :=
    evalIntRV_pbin_and_left0 (evalIntRV_pnot_one h25)
  have h126 : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 288 .w32)) (.const 0)) = some 1 := by
    simpa [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval] using
      evalIntRV_setp_s64 (c := .eq) hp (evalIntRV_const _ _ _ 0)
  have h128 : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 1)) = some 0 := by
    simpa [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31),
      toSigned_w32_of_lt (by norm_num : (1 : ℤ) < 2 ^ 31), Cmp.eval] using
      evalIntRV_setp_s32 (c := .eq) hp (evalIntRV_const _ _ _ 1)
  exact ⟨h25, h26, h27, h126, h128⟩

theorem evalIntRV_vl_algo1 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (halgo : paramInt L 288 .w32 = 1) :
    evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 0)) = some 0 ∧
    evalIntRV rv env M₀ (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 1)) = some 0 ∧
    evalIntRV rv env M₀ (.app2 (.pbin .and)
      (.app1 .pnot (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 0)))
      (.app1 .pnot (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 1)))) = some 1 ∧
    evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 288 .w32)) (.const 0)) = some 0 ∧
    evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 1)) = some 1 := by
  have hp := evalIntRV_env_param (rv := rv) he M₀ F.hload_288
  rw [halgo] at hp
  have h25 : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 0)) = some 0 := by
    simpa [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31),
      toSigned_w32_of_lt (by norm_num : (1 : ℤ) < 2 ^ 31), Cmp.eval] using
      evalIntRV_setp_s32 (c := .eq) hp (evalIntRV_const _ _ _ 0)
  have h26 : evalIntRV rv env M₀ (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 1)) = some 0 := by
    simpa [toSigned_w32_of_lt (by norm_num : (1 : ℤ) < 2 ^ 31), Cmp.eval] using
      evalIntRV_setp_s32 (c := .ne) hp (evalIntRV_const _ _ _ 1)
  have h27 : evalIntRV rv env M₀ (.app2 (.pbin .and)
      (.app1 .pnot (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 0)))
      (.app1 .pnot (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 1)))) = some 1 :=
    evalIntRV_pbin_and_ones (evalIntRV_pnot_zero h25) (evalIntRV_pnot_zero h26)
  have h126 : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 288 .w32)) (.const 0)) = some 0 := by
    simpa [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63),
      toSigned_w64_of_lt (by norm_num : (1 : ℤ) < 2 ^ 63), Cmp.eval] using
      evalIntRV_setp_s64 (c := .eq) hp (evalIntRV_const _ _ _ 0)
  have h128 : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 1)) = some 1 := by
    simpa [toSigned_w32_of_lt (by norm_num : (1 : ℤ) < 2 ^ 31), Cmp.eval] using
      evalIntRV_setp_s32 (c := .eq) hp (evalIntRV_const _ _ _ 1)
  exact ⟨h25, h26, h27, h126, h128⟩

theorem evalIntRV_vl_bMem_selp {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {tB : SymTerm}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (b : Fin B)
    (htB : evalIntRV rv env M₀ tB = some (b : ℤ)) :
    let t8 := SymTerm.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0)
    let t9 := SymTerm.app2 (.mulWide ⟨.s, .w32⟩) tB (.const 4)
    let t10 := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 224 .w64)) t9
    evalIntRV rv env M₀ (.app3 .selp t8 tB (.app1 (.initCell .w32) t10)) = some (bMemOf L M₀ b) := by
  have hp224 := evalIntRV_env_param (rv := rv) he M₀ F.hload_224
  have h8 := evalIntRV_setp_s64 (c := .eq) hp224 (evalIntRV_const _ _ _ 0)
  by_cases h224 : paramInt L 224 .w64 = 0
  · rw [h224] at h8
    have h8_1 : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0)) = some 1 := by
      simpa [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval] using h8
    dsimp only; rw [evalIntRV_selp_true_int h8_1 htB, F.hbMem_eq0 b h224]
  · have hneq : toSigned .w64 (paramInt L 224 .w64) ≠ 0 := by
      unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]
      have := F.hp224_b; split_ifs <;> omega
    have h8_0 : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0)) = some 0 := by
      simpa [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval, hneq] using h8
    have h9 : evalIntRV rv env M₀ (.app2 (.mulWide ⟨.s, .w32⟩) tB (.const 4)) = some ((b : ℤ) * 4) := by
      have h := evalIntRV_mulWide (t := ⟨.s, .w32⟩) (by decide) htB (evalIntRV_const _ _ _ 4)
      simp only [ITy.read, Width.dbl, Width.bits, ↓reduceIte,
        toSigned_w32_of_lt (by have := F.hB_lt; omega : (b : ℤ) < 2 ^ 31),
        toSigned_w32_of_lt (by norm_num : (4 : ℤ) < 2 ^ 31)] at h
      rw [h, Option.some.injEq, Int.emod_eq_of_lt (by omega) (by have := F.hB_lt; omega)]
    have hcap := F.hp224_cap h224
    have h10 := evalIntRV_add64_exact (bas := .s) hp224 h9 (by have := F.hp224_b; omega) (by omega)
    have hcell := evalIntRV_initCell (rv := rv) h10 (by have := F.hp224_b; omega) (F.hbMem_eqnz b h224).1
    exact evalIntRV_selp_false_int h8_0 hcell

theorem evalIntRV_vl_cuStart_cuEnd {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {tBM : SymTerm}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (b : Fin B)
    (htBM : evalIntRV rv env M₀ tBM = some (bMemOf L M₀ b)) :
    let t11 := SymTerm.app2 (.mulWide ⟨.s, .w32⟩) tBM (.const 4)
    let t12 := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 200 .w64)) t11
    let t13 := SymTerm.app2 (.ibin .add ⟨.b, .w64⟩) t12 (.const 4)
    evalIntRV rv env M₀ t12 = some (paramInt L 200 .w64 + bMemOf L M₀ b * 4) ∧
    evalIntRV rv env M₀ t13 = some (paramInt L 200 .w64 + (bMemOf L M₀ b + 1) * 4) ∧
    evalIntRV rv env M₀ (.app1 (.initCell .w32) t12) = some (cuStartOf L M₀ b) ∧
    evalIntRV rv env M₀ (.app1 (.initCell .w32) t13) = some (cuEndOf L M₀ b) := by
  have hp200 := evalIntRV_env_param (rv := rv) he M₀ F.hload_200
  have hbm := F.hbMem_b b; have hB := F.hB_lt; have hcap := F.hp200_cap; have hcu := F.hcu_mem b
  have h11 : evalIntRV rv env M₀ (.app2 (.mulWide ⟨.s, .w32⟩) tBM (.const 4)) = some (bMemOf L M₀ b * 4) := by
    have h := evalIntRV_mulWide (t := ⟨.s, .w32⟩) (by decide) htBM (evalIntRV_const _ _ _ 4)
    simp only [ITy.read, Width.dbl, Width.bits, ↓reduceIte,
      toSigned_w32_of_lt (by omega : bMemOf L M₀ b < 2 ^ 31),
      toSigned_w32_of_lt (by norm_num : (4 : ℤ) < 2 ^ 31)] at h
    rw [h, Option.some.injEq, Int.emod_eq_of_lt (by omega) (by omega)]
  have h12 := evalIntRV_add64_exact (bas := .s) hp200 h11 (by have := F.hp200_b; omega) (by omega)
  have h13_raw := evalIntRV_add64_exact (bas := .b) h12 (evalIntRV_const _ _ _ 4) (by have := F.hp200_b; omega) (by omega)
  have h13 : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 200 .w64)) (.app2 (.mulWide ⟨.s, .w32⟩) tBM (.const 4))) (.const 4)) =
      some (paramInt L 200 .w64 + (bMemOf L M₀ b + 1) * 4) := by
    rw [h13_raw, Option.some.injEq]; ring
  have hc0 := evalIntRV_initCell (rv := rv) h12 (by have := F.hp200_b; omega) hcu.1
  have hc1 := evalIntRV_initCell (rv := rv) h13 (by have := F.hp200_b; omega) hcu.2.2.1
  exact ⟨h12, h13, hc0, hc1⟩

theorem evalIntRV_vl_seqlen {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {tBM : SymTerm}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (b : Fin B)
    (htBM : evalIntRV rv env M₀ tBM = some (bMemOf L M₀ b)) :
    let t6 := SymTerm.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 208 .w64)) (.const 0)
    let t7 := SymTerm.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 200 .w64)) (.const 0)
    let t11 := SymTerm.app2 (.mulWide ⟨.s, .w32⟩) tBM (.const 4)
    let t12 := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 200 .w64)) t11
    let t13 := SymTerm.app2 (.ibin .add ⟨.b, .w64⟩) t12 (.const 4)
    let t14 := SymTerm.app1 (.initCell .w32) t12
    let t15 := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 208 .w64)) t11
    let t16 := SymTerm.app3 .selp t6
      (.app3 .selp t7 (.var (.param 80 .w32)) (.app2 (.ibin .sub ⟨.s, .w32⟩) (.app1 (.initCell .w32) t13) t14))
      (.app1 (.initCell .w32) t15)
    evalIntRV rv env M₀ t7 = some 0 ∧
    evalIntRV rv env M₀ t16 = some (seqlen_q b : ℤ) := by
  have hp200 := evalIntRV_env_param (rv := rv) he M₀ F.hload_200
  have hp208 := evalIntRV_env_param (rv := rv) he M₀ F.hload_208
  have hbm := F.hbMem_b b; have hB := F.hB_lt; have hcu := F.hcu_mem b
  have h7_0 : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 200 .w64)) (.const 0)) = some 0 := by
    have h := evalIntRV_setp_s64 (c := .eq) hp200 (evalIntRV_const _ _ _ 0)
    have hneq : toSigned .w64 (paramInt L 200 .w64) ≠ 0 := by
      unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]
      have := F.hp200_b; have := F.hp200_ne0; split_ifs <;> omega
    simpa [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval, hneq] using h
  refine ⟨h7_0, ?_⟩
  have h6 := evalIntRV_setp_s64 (c := .eq) hp208 (evalIntRV_const _ _ _ 0)
  by_cases h208 : paramInt L 208 .w64 = 0
  · rw [h208] at h6
    have h6_1 : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 208 .w64)) (.const 0)) = some 1 := by
      simpa [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval] using h6
    obtain ⟨_, _, hc0, hc1⟩ := evalIntRV_vl_cuStart_cuEnd F he b htBM
    have hsub := evalIntRV_sub32_exact (bas := .s) hc1 hc0 (by omega) (by omega)
    rw [← (F.hseq_mem b).1 h208] at hsub
    exact evalIntRV_selp_true_int h6_1 (evalIntRV_selp_false_int h7_0 hsub)
  · have hneq : toSigned .w64 (paramInt L 208 .w64) ≠ 0 := by
      unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]
      have := F.hp208_b; split_ifs <;> omega
    have h6_0 : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 208 .w64)) (.const 0)) = some 0 := by
      simpa [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval, hneq] using h6
    have h11 : evalIntRV rv env M₀ (.app2 (.mulWide ⟨.s, .w32⟩) tBM (.const 4)) = some (bMemOf L M₀ b * 4) := by
      have h := evalIntRV_mulWide (t := ⟨.s, .w32⟩) (by decide) htBM (evalIntRV_const _ _ _ 4)
      simp only [ITy.read, Width.dbl, Width.bits, ↓reduceIte,
        toSigned_w32_of_lt (by omega : bMemOf L M₀ b < 2 ^ 31),
        toSigned_w32_of_lt (by norm_num : (4 : ℤ) < 2 ^ 31)] at h
      rw [h, Option.some.injEq, Int.emod_eq_of_lt (by omega) (by omega)]
    have hcap := F.hp208_cap h208
    have h15 := evalIntRV_add64_exact (bas := .s) hp208 h11 (by have := F.hp208_b; omega) (by omega)
    have hcell := evalIntRV_initCell (rv := rv) h15 (by have := F.hp208_b; omega) ((F.hseq_mem b).2 h208).1
    exact evalIntRV_selp_false_int h6_0 hcell

theorem evalIntRV_vl_ns {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {tB : SymTerm}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (b : Fin B)
    (htB : evalIntRV rv env M₀ tB = some (b : ℤ)) :
    let t9 := SymTerm.app2 (.mulWide ⟨.s, .w32⟩) tB (.const 4)
    let t21 := SymTerm.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 216 .w64)) (.const 0)
    let t22 := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 216 .w64)) t9
    evalIntRV rv env M₀ (.app3 .selp t21 (.var (.param 84 .w32)) (.app1 (.initCell .w32) t22)) =
      some (numSplits b : ℤ) := by
  have hp216 := evalIntRV_env_param (rv := rv) he M₀ F.hload_216
  have hp84 := evalIntRV_env_param (rv := rv) he M₀ F.hload_84
  have h21 := evalIntRV_setp_s64 (c := .eq) hp216 (evalIntRV_const _ _ _ 0)
  by_cases h216 : paramInt L 216 .w64 = 0
  · rw [h216] at h21
    have h21_1 : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 216 .w64)) (.const 0)) = some 1 := by
      simpa [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval] using h21
    dsimp only; rw [evalIntRV_selp_true_int h21_1 hp84, ((F.hns_mem b).1 h216).1]
  · have hneq : toSigned .w64 (paramInt L 216 .w64) ≠ 0 := by
      unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]
      have := F.hp216_b; split_ifs <;> omega
    have h21_0 : evalIntRV rv env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 216 .w64)) (.const 0)) = some 0 := by
      simpa [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval, hneq] using h21
    have h9 : evalIntRV rv env M₀ (.app2 (.mulWide ⟨.s, .w32⟩) tB (.const 4)) = some ((b : ℤ) * 4) := by
      have h := evalIntRV_mulWide (t := ⟨.s, .w32⟩) (by decide) htB (evalIntRV_const _ _ _ 4)
      simp only [ITy.read, Width.dbl, Width.bits, ↓reduceIte,
        toSigned_w32_of_lt (by have := F.hB_lt; omega : (b : ℤ) < 2 ^ 31),
        toSigned_w32_of_lt (by norm_num : (4 : ℤ) < 2 ^ 31)] at h
      rw [h, Option.some.injEq, Int.emod_eq_of_lt (by omega) (by have := F.hB_lt; omega)]
    have hcap := F.hp216_cap h216
    have h22 := evalIntRV_add64_exact (bas := .s) hp216 h9 (by have := F.hp216_b; omega) (by omega)
    have hcell := evalIntRV_initCell (rv := rv) h22 (by have := F.hp216_b; omega) ((F.hns_mem b).2 h216).1
    exact evalIntRV_selp_false_int h21_0 hcell

def vl_ctaKey : SymTerm :=
  .app2 (.ibin .add ⟨.u, .w64⟩)
    (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.var (.sreg .ctaidZ)) (.const 140737488355328))
    (.app2 (.ibin .add ⟨.u, .w64⟩)
      (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.var (.sreg .ctaidY)) (.const 2147483648))
      (.var (.sreg .ctaidX)))

def vl_t2 : SymTerm := .app2 (.cutValue 153 .w32) vl_ctaKey (.const 0)
def vl_t3 : SymTerm := .app2 (.setp .ge ⟨.s, .w32⟩) vl_t2 (.var (.param 0 .w32))
def vl_t4 : SymTerm := .app1 .pnot vl_t3
def vl_t5 : SymTerm := .app2 (.cutValue 190 .w32) vl_ctaKey (.const 0)
def vl_t6 : SymTerm := .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 208 .w64)) (.const 0)
def vl_t7 : SymTerm := .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 200 .w64)) (.const 0)
def vl_t8 : SymTerm := .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0)
def vl_t9 : SymTerm := .app2 (.mulWide ⟨.s, .w32⟩) vl_t2 (.const 4)
def vl_t10 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 224 .w64)) vl_t9
def vl_t11 : SymTerm := .app2 (.mulWide ⟨.s, .w32⟩) (.app3 .selp vl_t8 vl_t2 (.app1 (.initCell .w32) vl_t10)) (.const 4)
def vl_t12 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 200 .w64)) vl_t11
def vl_t13 : SymTerm := .app2 (.ibin .add ⟨.b, .w64⟩) vl_t12 (.const 4)
def vl_t14 : SymTerm := .app1 (.initCell .w32) vl_t12
def vl_t15 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 208 .w64)) vl_t11
def vl_t16 : SymTerm := .app3 .selp vl_t6 (.app3 .selp vl_t7 (.var (.param 80 .w32)) (.app2 (.ibin .sub ⟨.s, .w32⟩) (.app1 (.initCell .w32) vl_t13) vl_t14)) (.app1 (.initCell .w32) vl_t15)
def vl_t17 : SymTerm := .app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 88 .w32)) vl_t16
def vl_t20 (BM : ℕ) : SymTerm :=
  let t18 := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) vl_t17 (.const ((BM - 1 : ℕ) : ℤ))
  let ush : ℤ := if BM = 16 then 28 else 29
  let sh : ℤ := if BM = 16 then 4 else 3
  let t19 := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) t18
    (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) t18 (.const 31)) (.const ush))
  .app2 (.pbin .and) vl_t4 (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) vl_t5 (.app2 (.shr ⟨.s, .w32⟩) t19 (.const sh))))
def vl_t21 : SymTerm := .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 216 .w64)) (.const 0)
def vl_t22 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 216 .w64)) vl_t9
def vl_t23 : SymTerm := .app3 .selp vl_t21 (.var (.param 84 .w32)) (.app1 (.initCell .w32) vl_t22)
def vl_t24 (BM : ℕ) : SymTerm := .app2 (.pbin .and) (vl_t20 BM) (.app1 .pnot (.app2 (.setp .lt ⟨.s, .w32⟩) vl_t23 (.const 2)))
def vl_t25 : SymTerm := .app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 0)
def vl_t26 : SymTerm := .app2 (.setp .ne ⟨.s, .w32⟩) (.var (.param 288 .w32)) (.const 1)
def vl_t27 : SymTerm := .app2 (.pbin .and) (.app1 .pnot vl_t25) (.app1 .pnot vl_t26)
def vl_t38 : SymTerm := .app2 (.cutValue 203 .w32) vl_ctaKey (.const 0)
def vl_t46 : SymTerm := .app2 (.cutValue 143 .w32) vl_ctaKey (.const 0)
def vl_t52 : SymTerm := .app2 (.cutValue 141 .w32) vl_ctaKey (.const 0)
def vl_t91 : SymTerm := .app3 .selp vl_t25 (.var (.sreg .ctaidZ)) (.app3 .selp vl_t26 (.const 0) vl_t52)
def vl_t1376 : SymTerm := .app3 .selp vl_t25 (.var (.sreg .ctaidX)) (.app3 .selp vl_t26 (.const 0) vl_t46)
def vl_t84 : SymTerm := .app3 .selp vl_t7 (.const 0) (.app1 (.cvt true .w32 false .w64 .w64) vl_t14)

/-- Signed 32-bit sign-extension term used by `StructuralSummary` cuts and div/mod guards. -/
def signed32Term (x : SymTerm) : SymTerm :=
  .app3 .selp (.app2 (.zcmp .le) (.const 2147483648) x)
    (.app2 (.zbin .sub .int) x (.const 4294967296)) x

theorem evalIntRV_signed32_of_lt {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {x : SymTerm} {v : ℤ}
    (hx : evalIntRV rv env M x = some v) (hv0 : 0 ≤ v) (hv : v < 2 ^ 31) :
    evalIntRV rv env M (signed32Term x) = some v := by
  have h := evalIntRV_signed32_selp hx
  rw [toSigned_w32_of_lt hv] at h
  exact h

structure VlCutFacts (E : StructuralSummary) (BM maxS sBcast : ℕ) where
  hntid : E.ntid = 256
  hcf2  : SymTerm.app2 (.zcmp .eq) vl_t2 vl_t91 ∈ E.cutFacts
  hcf5  : SymTerm.app2 (.pbin .or) vl_t3 (.app2 (.zcmp .eq) vl_t5 vl_t1376) ∈ E.cutFacts
  hcf8  : SymTerm.app2 (.pbin .or) (.app1 .pnot (vl_t24 BM)) (.app2 (.zcmp .eq) vl_t38 vl_t16) ∈ E.cutFacts
  hcf9  : SymTerm.app2 (.pbin .and) (.app2 (.zcmp .le) (.const 0) vl_t46)
    (.app2 (.zcmp .lt) vl_t46 (.const 4294967296)) ∈ E.cutFacts
  hcf10 : SymTerm.app2 (.zcmp .le) (.const 0) (signed32Term vl_t46) ∈ E.cutFacts
  hcf11 : SymTerm.app2 (.pbin .and) (.app2 (.zcmp .le) (.const 0) vl_t52)
    (.app2 (.zcmp .lt) vl_t52 (.const 4294967296)) ∈ E.cutFacts
  hcf12 : SymTerm.app2 (.zcmp .le) (.const 0) (signed32Term vl_t52) ∈ E.cutFacts
  hcf20 : SymTerm.app2 (.pbin .and)
    (.app2 (.zcmp .le) (.const 0) (.app2 (.cutValue sBcast .w32) vl_ctaKey (.var .tid)))
    (.app2 (.zcmp .lt) (.app2 (.cutValue sBcast .w32) vl_ctaKey (.var .tid)) (.const 4294967296)) ∈ E.cutFacts

private theorem extract_cut_u31_bounds {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tCut : SymTerm} {v : ℤ}
    (hv : evalIntRV rv env M tCut = some v)
    (hrng : HoldsInRV rv env M (.app2 (.pbin .and) (.app2 (.zcmp .le) (.const 0) tCut)
      (.app2 (.zcmp .lt) tCut (.const 4294967296))))
    (hnn : HoldsInRV rv env M (.app2 (.zcmp .le) (.const 0) (signed32Term tCut))) :
    0 ≤ v ∧ v < 2 ^ 31 := by
  obtain ⟨h0, h32⟩ := holdsInRV_pbin_and_elim hrng
  rw [holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ 0) hv)] at h0
  rw [holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .lt) hv (evalIntRV_const _ _ _ 4294967296))] at h32
  simp only [Cmp.eval, decide_eq_true_eq] at h0 h32
  have hv0 : 0 ≤ v := by split_ifs at h0 <;> omega
  have hv32 : v < 2 ^ 32 := by split_ifs at h32 <;> omega
  have hs : evalIntRV rv env M (signed32Term tCut) = some (toSigned .w32 v) :=
    evalIntRV_signed32_selp hv
  rw [holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ 0) hs)] at hnn
  simp only [Cmp.eval, decide_eq_true_eq] at hnn
  have hsnn : 0 ≤ toSigned .w32 v := by split_ifs at hnn <;> omega
  unfold toSigned at hsnn
  simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hsnn
  split_ifs at hsnn <;> omega

theorem vl_cut141_143_bounds {E : StructuralSummary} {BM maxS sBcast : ℕ}
    (hc : VlCutFacts E BM maxS sBcast)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {rv : RunVal 𝕜} {cid : Dim3} {t : ℕ}
    (hcuts : E.CutValSatisfiesRV L M₀ rv) (hg : InGrid L 256 cid t) :
    0 ≤ rv.cuts 141 (vlCtaKey cid) 0 ∧ rv.cuts 141 (vlCtaKey cid) 0 < 2 ^ 31 ∧
    0 ≤ rv.cuts 143 (vlCtaKey cid) 0 ∧ rv.cuts 143 (vlCtaKey cid) 0 < 2 ^ 31 := by
  have hte := envAgrees_threadEnv L cid t
  have hcta := evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) hte
  have h46 : evalIntRV rv (threadEnv L cid t) M₀ vl_t46 = some (rv.cuts 143 (vlCtaKey cid) 0) := by
    simpa [vl_t46, vl_ctaKey, ctaKeyVal, vlCtaKey] using evalIntRV_cutValue (s := 143) (w := .w32) hcta (evalIntRV_const _ _ _ 0)
  have h52 : evalIntRV rv (threadEnv L cid t) M₀ vl_t52 = some (rv.cuts 141 (vlCtaKey cid) 0) := by
    simpa [vl_t52, vl_ctaKey, ctaKeyVal, vlCtaKey] using evalIntRV_cutValue (s := 141) (w := .w32) hcta (evalIntRV_const _ _ _ 0)
  have hb46 := extract_cut_u31_bounds h46
    (hcuts _ hc.hcf9 cid t (by rw [hc.hntid]; exact hg))
    (hcuts _ hc.hcf10 cid t (by rw [hc.hntid]; exact hg))
  have hb52 := extract_cut_u31_bounds h52
    (hcuts _ hc.hcf11 cid t (by rw [hc.hntid]; exact hg))
    (hcuts _ hc.hcf12 cid t (by rw [hc.hntid]; exact hg))
  exact ⟨hb52.1, hb52.2, hb46.1, hb46.2⟩

theorem evalIntRV_vl_t91 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) :
    evalIntRV rv env M₀ vl_t91 = some (ctaBidb L rv cid) := by
  rcases F.halgo_01 with h0 | h1
  · have ⟨h25, _, _, _, _⟩ := evalIntRV_vl_algo0 (rv := rv) F he h0
    simp only [ctaBidb, h0, ↓reduceIte]
    exact evalIntRV_selp_true_int h25 (evalIntRV_env_ctaidZ he)
  · have ⟨h25, h26, _, _, _⟩ := evalIntRV_vl_algo1 (rv := rv) F he h1
    simp only [ctaBidb, h1, one_ne_zero, ↓reduceIte]
    have h52 : evalIntRV rv env M₀ vl_t52 = some (rv.cuts 141 (vlCtaKey cid) 0) := by
      simpa [vl_t52, vl_ctaKey, ctaKeyVal, vlCtaKey] using
        evalIntRV_cutValue (s := 141) (w := .w32) (evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he) (evalIntRV_const _ _ _ 0)
    exact evalIntRV_selp_false_int h25 (evalIntRV_selp_false_int h26 h52)

theorem evalIntRV_vl_t1376 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) :
    evalIntRV rv env M₀ vl_t1376 = some (ctaMBlock L rv cid) := by
  rcases F.halgo_01 with h0 | h1
  · have ⟨h25, _, _, _, _⟩ := evalIntRV_vl_algo0 (rv := rv) F he h0
    simp only [ctaMBlock, h0, ↓reduceIte]
    exact evalIntRV_selp_true_int h25 (evalIntRV_env_ctaidX he)
  · have ⟨h25, h26, _, _, _⟩ := evalIntRV_vl_algo1 (rv := rv) F he h1
    simp only [ctaMBlock, h1, one_ne_zero, ↓reduceIte]
    have h46 : evalIntRV rv env M₀ vl_t46 = some (rv.cuts 143 (vlCtaKey cid) 0) := by
      simpa [vl_t46, vl_ctaKey, ctaKeyVal, vlCtaKey] using
        evalIntRV_cutValue (s := 143) (w := .w32) (evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he) (evalIntRV_const _ _ _ 0)
    exact evalIntRV_selp_false_int h25 (evalIntRV_selp_false_int h26 h46)

theorem evalIntRV_vl_cut153 {E : StructuralSummary} {BM maxS sBcast : ℕ}
    (hc : VlCutFacts E BM maxS sBcast)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv BK : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (hcuts : E.CutValSatisfiesRV L M₀ rv)
    (he : EnvAgrees L cid t env) (hg : InGrid L 256 cid t) :
    evalIntRV rv env M₀ vl_t2 = some (ctaBidb L rv cid) ∧
    evalIntRV rv env M₀ vl_t91 = some (ctaBidb L rv cid) ∧
    0 ≤ ctaBidb L rv cid ∧ ctaBidb L rv cid < 2 ^ 31 := by
  have ht91 := evalIntRV_vl_t91 (rv := rv) F he
  have hcf := hcuts _ hc.hcf2 cid t (by rw [hc.hntid]; exact hg)
  have hte := envAgrees_threadEnv L cid t
  have hcta := evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) hte
  have ht2_te : evalIntRV rv (threadEnv L cid t) M₀ vl_t2 = some (rv.cuts 153 (ctaKeyVal cid) 0) := by
    have h := evalIntRV_cutValue (s := 153) (w := .w32) hcta (evalIntRV_const _ _ _ 0)
    simpa [vl_t2, vl_ctaKey] using h
  have ht91_te := evalIntRV_vl_t91 (rv := rv) F hte
  have heq := evalIntRV_zcmp (c := .eq) ht2_te ht91_te
  rw [holdsInRV_iff_evalIntRV heq] at hcf
  simp only [Cmp.eval, decide_eq_true_eq] at hcf
  have hcut : rv.cuts 153 (ctaKeyVal cid) 0 = ctaBidb L rv cid := by split_ifs at hcf <;> omega
  have ht2 : evalIntRV rv env M₀ vl_t2 = some (ctaBidb L rv cid) := by
    have h := evalIntRV_cutValue (s := 153) (w := .w32) (evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he) (evalIntRV_const _ _ _ 0)
    rw [hcut] at h; simpa [vl_t2, vl_ctaKey] using h
  have hbd : 0 ≤ ctaBidb L rv cid ∧ ctaBidb L rv cid < 2 ^ 31 := by
    rcases F.halgo_01 with h0 | h1
    · simp only [ctaBidb, h0, ↓reduceIte]
      have hgz := F.hgz_algo0 h0; have := hg.2.2.1; have := F.hB_lt; omega
    · simp only [ctaBidb, h1, one_ne_zero, ↓reduceIte]
      have hb := vl_cut141_143_bounds hc hcuts hg
      exact ⟨hb.1, hb.2.1⟩
  exact ⟨ht2, ht91, hbd.1, hbd.2⟩

theorem evalIntRV_vl_cut190 {E : StructuralSummary} {BM maxS sBcast : ℕ}
    (hc : VlCutFacts E BM maxS sBcast)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv BK : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (hnx : L.nctaid.x < 2 ^ 31)
    (hbidb_lt : ctaBidb L rv cid < (B : ℤ))
    (hcuts : E.CutValSatisfiesRV L M₀ rv)
    (he : EnvAgrees L cid t env) (hg : InGrid L 256 cid t) :
    evalIntRV rv env M₀ vl_t3 = some 0 ∧
    evalIntRV rv env M₀ vl_t4 = some 1 ∧
    evalIntRV rv env M₀ vl_t5 = some (ctaMBlock L rv cid) ∧
    evalIntRV rv env M₀ vl_t1376 = some (ctaMBlock L rv cid) ∧
    0 ≤ ctaMBlock L rv cid ∧ ctaMBlock L rv cid < 2 ^ 31 := by
  have hB := F.hB_lt
  have ⟨ht2, _, hbidb0, hbidb31⟩ := evalIntRV_vl_cut153 hc F hcuts he hg
  have hp0 := evalIntRV_env_param (rv := rv) he M₀ F.hload_0
  rw [F.hB_eq] at hp0
  have ht3 : evalIntRV rv env M₀ vl_t3 = some 0 := by
    have h := evalIntRV_setp_s32 (c := .ge) ht2 hp0
    rw [toSigned_w32_of_lt hbidb31, toSigned_w32_of_lt (by omega)] at h
    simpa [vl_t3, Cmp.eval, show ¬(ctaBidb L rv cid ≥ (B : ℤ)) by omega] using h
  have ht4 : evalIntRV rv env M₀ vl_t4 = some 1 := evalIntRV_pnot_zero ht3
  have ht1376 := evalIntRV_vl_t1376 (rv := rv) F he
  have hcf := hcuts _ hc.hcf5 cid t (by rw [hc.hntid]; exact hg)
  have hte := envAgrees_threadEnv L cid t
  have ⟨ht2_te, _, _, _⟩ := evalIntRV_vl_cut153 hc F hcuts hte hg
  have hp0_te := evalIntRV_env_param (rv := rv) hte M₀ F.hload_0; rw [F.hB_eq] at hp0_te
  have ht3_te : evalIntRV rv (threadEnv L cid t) M₀ vl_t3 = some 0 := by
    have h := evalIntRV_setp_s32 (c := .ge) ht2_te hp0_te
    rw [toSigned_w32_of_lt hbidb31, toSigned_w32_of_lt (by omega)] at h
    simpa [vl_t3, Cmp.eval, show ¬(ctaBidb L rv cid ≥ (B : ℤ)) by omega] using h
  have heq_holds := holdsInRV_pbin_or_right_of_zero hcf ht3_te
  have hcta := evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) hte
  have ht5_te : evalIntRV rv (threadEnv L cid t) M₀ vl_t5 = some (rv.cuts 190 (ctaKeyVal cid) 0) := by
    simpa [vl_t5, vl_ctaKey] using evalIntRV_cutValue (s := 190) (w := .w32) hcta (evalIntRV_const _ _ _ 0)
  have ht1376_te := evalIntRV_vl_t1376 (rv := rv) F hte
  have heq := evalIntRV_zcmp (c := .eq) ht5_te ht1376_te
  rw [holdsInRV_iff_evalIntRV heq] at heq_holds
  simp only [Cmp.eval, decide_eq_true_eq] at heq_holds
  have hcut : rv.cuts 190 (ctaKeyVal cid) 0 = ctaMBlock L rv cid := by split_ifs at heq_holds <;> omega
  have ht5 : evalIntRV rv env M₀ vl_t5 = some (ctaMBlock L rv cid) := by
    have h := evalIntRV_cutValue (s := 190) (w := .w32) (evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he) (evalIntRV_const _ _ _ 0)
    rw [hcut] at h; simpa [vl_t5, vl_ctaKey] using h
  have hmb_bd : 0 ≤ ctaMBlock L rv cid ∧ ctaMBlock L rv cid < 2 ^ 31 := by
    rcases F.halgo_01 with h0 | h1
    · simp only [ctaMBlock, h0, ↓reduceIte]; have := hg.1; omega
    · simp only [ctaMBlock, h1, one_ne_zero, ↓reduceIte]
      have hb := vl_cut141_143_bounds hc hcuts hg
      exact ⟨hb.2.2.1, hb.2.2.2⟩
  exact ⟨ht3, ht4, ht5, ht1376, hmb_bd.1, hmb_bd.2⟩

theorem evalIntRV_vl_t24_elim {E : StructuralSummary} {BM maxS sBcast : ℕ}
    (hc : VlCutFacts E BM maxS sBcast)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv BK : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (hBM : BM = 16 ∨ BM = 8) (hmaxS_lt : maxS < 2 ^ 31)
    (hnx : L.nctaid.x < 2 ^ 31) (hny : L.nctaid.y < 2 ^ 16)
    (hSafeBM : ∀ b : Fin B, (H : ℤ) * (seqlen_q b : ℤ) + (BM - 1 : ℕ) < 2 ^ 31)
    (hcuts : E.CutValSatisfiesRV L M₀ rv)
    (he : EnvAgrees L cid t env) (hg : InGrid L 256 cid t)
    (h24 : HoldsInRV rv env M₀ (vl_t24 BM)) :
    ∃ (b : Fin B) (mb : ℕ),
      ctaBidb L rv cid = (b : ℤ) ∧ ctaMBlock L rv cid = (mb : ℤ) ∧
      2 ≤ (numSplits b : ℤ) ∧ (numSplits b : ℤ) ≤ maxS ∧
      (mb : ℤ) * BM < (H : ℤ) * (seqlen_q b : ℤ) ∧
      0 < (seqlen_q b : ℤ) ∧
      (mb : ℤ) < 2 ^ 31 ∧ (cid.y : ℤ) < 2 ^ 31 ∧ (b : ℤ) < 2 ^ 31 ∧
      evalIntRV rv env M₀ vl_t2 = some (b : ℤ) ∧
      evalIntRV rv env M₀ vl_t5 = some (mb : ℤ) ∧
      evalIntRV rv env M₀ vl_t14 = some (cuStartOf L M₀ b) ∧
      evalIntRV rv env M₀ vl_t84 = some (cuStartOf L M₀ b) ∧
      evalIntRV rv env M₀ vl_t16 = some (seqlen_q b : ℤ) ∧
      evalIntRV rv env M₀ vl_t17 = some ((H : ℤ) * (seqlen_q b : ℤ)) ∧
      evalIntRV rv env M₀ vl_t23 = some (numSplits b : ℤ) ∧
      evalIntRV rv env M₀ vl_t38 = some (seqlen_q b : ℤ) ∧
      evalIntRV rv env M₀ (vl_t24 BM) = some 1 := by
  have ⟨ht2, _, hbidb0, hbidb31⟩ := evalIntRV_vl_cut153 hc F hcuts he hg
  obtain ⟨h20, h23_ge2⟩ := holdsInRV_pbin_and_elim h24
  obtain ⟨ht4_h, hcx_not_ge⟩ := holdsInRV_pbin_and_elim h20
  have hbidb_lt : ctaBidb L rv cid < (B : ℤ) := by
    have hp0 := evalIntRV_env_param (rv := rv) he M₀ F.hload_0
    rw [F.hB_eq] at hp0
    have hge := evalIntRV_setp_s32 (c := .ge) ht2 hp0
    rw [toSigned_w32_of_lt hbidb31, toSigned_w32_of_lt (by have := F.hB_lt; omega)] at hge
    have hnot := evalIntRV_pnot hge
    unfold vl_t4 vl_t3 at ht4_h
    rw [holdsInRV_iff_evalIntRV hnot] at ht4_h
    simp [Cmp.eval] at ht4_h; omega
  have ⟨_, ht4, ht5, _, hmb0, hmb31⟩ := evalIntRV_vl_cut190 hc F hnx hbidb_lt hcuts he hg
  let b : Fin B := ⟨(ctaBidb L rv cid).toNat, by omega⟩
  have hb_eq : ctaBidb L rv cid = (b : ℤ) := by dsimp [b]; omega
  let mb : ℕ := (ctaMBlock L rv cid).toNat
  have hmb_eq : ctaMBlock L rv cid = (mb : ℤ) := by dsimp [mb]; omega
  rw [hb_eq] at ht2
  rw [hmb_eq] at ht5 hmb31
  have hbm := evalIntRV_vl_bMem_selp F he b ht2
  obtain ⟨_, _, ht14, _⟩ := evalIntRV_vl_cuStart_cuEnd F he b hbm
  have ⟨ht7, ht16⟩ := evalIntRV_vl_seqlen F he b hbm
  have ht84 : evalIntRV rv env M₀ vl_t84 = some (cuStartOf L M₀ b) := by
    have hcu := F.hcu_mem b
    exact evalIntRV_selp_false_int ht7 (evalIntRV_cvt_s32_64 (ds := false) ht14 (by omega) (by omega))
  have hp88 := evalIntRV_env_param (rv := rv) he M₀ F.hload_88; rw [F.hH_eq] at hp88
  have hml := F.hmax_idx_lt b
  have ht17 : evalIntRV rv env M₀ vl_t17 = some ((H : ℤ) * (seqlen_q b : ℤ)) :=
    evalIntRV_mulLo32_exact (bas := .s) hp88 ht16 (by positivity) (by omega)
  have ht23 : evalIntRV rv env M₀ vl_t23 = some (numSplits b : ℤ) := evalIntRV_vl_ns F he b ht2
  have hns_le := F.hns_lt b
  have hns_ge2 : 2 ≤ (numSplits b : ℤ) := by
    have hlt := evalIntRV_setp_s32 (c := .lt) ht23 (evalIntRV_const _ _ _ 2)
    rw [toSigned_w32_of_lt (by omega), toSigned_w32_of_lt (by norm_num)] at hlt
    rw [holdsInRV_iff_evalIntRV (evalIntRV_pnot hlt)] at h23_ge2
    simp [Cmp.eval] at h23_ge2; omega
  have hmlBM := hSafeBM b
  have hml_nn : 0 ≤ (H : ℤ) * (seqlen_q b : ℤ) := by positivity
  have ht18 : evalIntRV rv env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) vl_t17 (.const ((BM - 1 : ℕ) : ℤ))) =
      some ((H : ℤ) * (seqlen_q b : ℤ) + (BM - 1 : ℕ)) :=
    evalIntRV_add32_exact (bas := .s) ht17 (evalIntRV_const _ _ _ _) (by omega) (by omega)
  have hsh31 := evalIntRV_shr_s32_of_lt (k := 31) ht18 (evalIntRV_const _ _ _ 31) (by decide) (by omega) (by omega)
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)] at hsh31
  have hcy_lt31 : (cid.y : ℤ) < 2 ^ 31 := by have := hg.2.1; omega
  have hb_lt31 : (b : ℤ) < 2 ^ 31 := by have := F.hB_lt; omega
  have hmb_mul_lt : (mb : ℤ) * BM < (H : ℤ) * (seqlen_q b : ℤ) ∧
      evalIntRV rv env M₀ (vl_t20 BM) = some 1 := by
    rcases hBM with rfl | rfl
    · have hush := evalIntRV_shr_u32 (k := 28) hsh31 (evalIntRV_const _ _ _ 28) (by decide) (by norm_num) (by norm_num)
      rw [Int.zero_ediv] at hush
      have ht19 := evalIntRV_add32_exact (bas := .s) ht18 hush (by omega) (by omega)
      simp only [add_zero] at ht19
      have hdiv := evalIntRV_shr_s32_of_lt (k := 4) ht19 (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
      have hge := evalIntRV_setp_s32 (c := .ge) ht5 hdiv
      rw [toSigned_w32_of_lt hmb31,
          toSigned_w32_of_lt (by have := Int.ediv_le_self ((H : ℤ) * (seqlen_q b : ℤ) + 15) (by omega); omega)] at hge
      have hnot := evalIntRV_pnot hge
      simp only [↓reduceIte] at hcx_not_ge
      rw [holdsInRV_iff_evalIntRV hnot] at hcx_not_ge
      simp [Cmp.eval] at hcx_not_ge
      have hlt : (mb : ℤ) * 16 < (H : ℤ) * (seqlen_q b : ℤ) := by omega
      have hnot1 : evalIntRV rv env M₀ (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) vl_t5
          (.app2 (.shr ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩)
            (.app2 (.ibin .add ⟨.s, .w32⟩) vl_t17 (.const ((16 - 1 : ℕ) : ℤ)))
            (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) vl_t17 (.const ((16 - 1 : ℕ) : ℤ))) (.const 31)) (.const 28)))
          (.const 4)))) = some 1 := by
        rw [hnot, Option.some.injEq]; simp [Cmp.eval, show ¬((mb : ℤ) ≥ ((H : ℤ) * (seqlen_q b : ℤ) + 15) / 16) by omega]
      exact ⟨hlt, evalIntRV_pbin_and_ones ht4 hnot1⟩
    · have hush := evalIntRV_shr_u32 (k := 29) hsh31 (evalIntRV_const _ _ _ 29) (by decide) (by norm_num) (by norm_num)
      rw [Int.zero_ediv] at hush
      have ht19 := evalIntRV_add32_exact (bas := .s) ht18 hush (by omega) (by omega)
      simp only [add_zero] at ht19
      have hdiv := evalIntRV_shr_s32_of_lt (k := 3) ht19 (evalIntRV_const _ _ _ 3) (by decide) (by omega) (by omega)
      have hge := evalIntRV_setp_s32 (c := .ge) ht5 hdiv
      rw [toSigned_w32_of_lt hmb31,
          toSigned_w32_of_lt (by have := Int.ediv_le_self ((H : ℤ) * (seqlen_q b : ℤ) + 7) (by omega); omega)] at hge
      have hnot := evalIntRV_pnot hge
      simp only [show (8 = 16) ↔ False by decide, ↓reduceIte] at hcx_not_ge
      rw [holdsInRV_iff_evalIntRV hnot] at hcx_not_ge
      simp [Cmp.eval] at hcx_not_ge
      have hlt : (mb : ℤ) * 8 < (H : ℤ) * (seqlen_q b : ℤ) := by omega
      have hnot1 : evalIntRV rv env M₀ (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) vl_t5
          (.app2 (.shr ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩)
            (.app2 (.ibin .add ⟨.s, .w32⟩) vl_t17 (.const ((8 - 1 : ℕ) : ℤ)))
            (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) vl_t17 (.const ((8 - 1 : ℕ) : ℤ))) (.const 31)) (.const 29)))
          (.const 3)))) = some 1 := by
        rw [hnot, Option.some.injEq]; simp [Cmp.eval, show ¬((mb : ℤ) ≥ ((H : ℤ) * (seqlen_q b : ℤ) + 7) / 8) by omega]
      exact ⟨hlt, evalIntRV_pbin_and_ones ht4 hnot1⟩
  have hseq_pos : 0 < (seqlen_q b : ℤ) := by
    by_contra h0
    have h0' : (seqlen_q b : ℤ) = 0 := by omega
    rw [h0', mul_zero] at hmb_mul_lt
    have : (0 : ℤ) ≤ (mb : ℤ) * BM := by positivity
    omega
  have h24_1 : evalIntRV rv env M₀ (vl_t24 BM) = some 1 := by
    have hlt := evalIntRV_setp_s32 (c := .lt) ht23 (evalIntRV_const _ _ _ 2)
    rw [toSigned_w32_of_lt (by omega), toSigned_w32_of_lt (by norm_num)] at hlt
    have hlt0 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) vl_t23 (.const 2)) = some 0 := by
      rw [hlt, Option.some.injEq]; simp [Cmp.eval, show ¬((numSplits b : ℤ) < 2) by omega]
    exact evalIntRV_pbin_and_ones hmb_mul_lt.2 (evalIntRV_pnot_zero hlt0)
  have ht38 : evalIntRV rv env M₀ vl_t38 = some (seqlen_q b : ℤ) := by
    have hte := envAgrees_threadEnv L cid t
    have hcf8 := hcuts _ hc.hcf8 cid t (by rw [hc.hntid]; exact hg)
    have ⟨ht2_te, _, _, _⟩ := evalIntRV_vl_cut153 hc F hcuts hte hg
    have ⟨_, ht4_te, ht5_te, _, _, _⟩ := evalIntRV_vl_cut190 hc F hnx hbidb_lt hcuts hte hg
    rw [hb_eq] at ht2_te
    rw [hmb_eq] at ht5_te
    have hbm_te := evalIntRV_vl_bMem_selp F hte b ht2_te
    have ⟨_, ht16_te⟩ := evalIntRV_vl_seqlen F hte b hbm_te
    have hp88_te := evalIntRV_env_param (rv := rv) hte M₀ F.hload_88; rw [F.hH_eq] at hp88_te
    have ht17_te : evalIntRV rv (threadEnv L cid t) M₀ vl_t17 = some ((H : ℤ) * (seqlen_q b : ℤ)) :=
      evalIntRV_mulLo32_exact (bas := .s) hp88_te ht16_te (by omega) (by omega)
    have ht23_te : evalIntRV rv (threadEnv L cid t) M₀ vl_t23 = some (numSplits b : ℤ) :=
      evalIntRV_vl_ns F hte b ht2_te
    have ht18_te := evalIntRV_add32_exact (bas := .s) ht17_te (evalIntRV_const _ _ _ ((BM - 1 : ℕ) : ℤ)) (by omega) (by omega)
    have hsh31_te := evalIntRV_shr_s32_of_lt (k := 31) ht18_te (evalIntRV_const _ _ _ 31) (by decide) (by omega) (by omega)
    rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)] at hsh31_te
    have h20_te : evalIntRV rv (threadEnv L cid t) M₀ (vl_t20 BM) = some 1 := by
      rcases hBM with rfl | rfl
      · have hush := evalIntRV_shr_u32 (k := 28) hsh31_te (evalIntRV_const _ _ _ 28) (by decide) (by norm_num) (by norm_num)
        rw [Int.zero_ediv] at hush
        have ht19 := evalIntRV_add32_exact (bas := .s) ht18_te hush (by omega) (by omega)
        simp only [add_zero] at ht19
        have hdiv := evalIntRV_shr_s32_of_lt (k := 4) ht19 (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
        have hge := evalIntRV_setp_s32 (c := .ge) ht5_te hdiv
        rw [toSigned_w32_of_lt hmb31,
            toSigned_w32_of_lt (by have := Int.ediv_le_self ((H : ℤ) * (seqlen_q b : ℤ) + 15) (by omega); omega)] at hge
        have hnot := evalIntRV_pnot hge
        have hnot1 : evalIntRV rv (threadEnv L cid t) M₀ (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) vl_t5
            (.app2 (.shr ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩)
              (.app2 (.ibin .add ⟨.s, .w32⟩) vl_t17 (.const ((16 - 1 : ℕ) : ℤ)))
              (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) vl_t17 (.const ((16 - 1 : ℕ) : ℤ))) (.const 31)) (.const 28)))
            (.const 4)))) = some 1 := by
          rw [hnot, Option.some.injEq]; simp [Cmp.eval, show ¬((mb : ℤ) ≥ ((H : ℤ) * (seqlen_q b : ℤ) + 15) / 16) by omega]
        exact evalIntRV_pbin_and_ones ht4_te hnot1
      · have hush := evalIntRV_shr_u32 (k := 29) hsh31_te (evalIntRV_const _ _ _ 29) (by decide) (by norm_num) (by norm_num)
        rw [Int.zero_ediv] at hush
        have ht19 := evalIntRV_add32_exact (bas := .s) ht18_te hush (by omega) (by omega)
        simp only [add_zero] at ht19
        have hdiv := evalIntRV_shr_s32_of_lt (k := 3) ht19 (evalIntRV_const _ _ _ 3) (by decide) (by omega) (by omega)
        have hge := evalIntRV_setp_s32 (c := .ge) ht5_te hdiv
        rw [toSigned_w32_of_lt hmb31,
            toSigned_w32_of_lt (by have := Int.ediv_le_self ((H : ℤ) * (seqlen_q b : ℤ) + 7) (by omega); omega)] at hge
        have hnot := evalIntRV_pnot hge
        have hnot1 : evalIntRV rv (threadEnv L cid t) M₀ (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) vl_t5
            (.app2 (.shr ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩)
              (.app2 (.ibin .add ⟨.s, .w32⟩) vl_t17 (.const ((8 - 1 : ℕ) : ℤ)))
              (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) vl_t17 (.const ((8 - 1 : ℕ) : ℤ))) (.const 31)) (.const 29)))
            (.const 3)))) = some 1 := by
          rw [hnot, Option.some.injEq]; simp [Cmp.eval, show ¬((mb : ℤ) ≥ ((H : ℤ) * (seqlen_q b : ℤ) + 7) / 8) by omega]
        exact evalIntRV_pbin_and_ones ht4_te hnot1
    have h24_te : evalIntRV rv (threadEnv L cid t) M₀ (vl_t24 BM) = some 1 := by
      have hlt := evalIntRV_setp_s32 (c := .lt) ht23_te (evalIntRV_const _ _ _ 2)
      rw [toSigned_w32_of_lt (by omega), toSigned_w32_of_lt (by norm_num)] at hlt
      have hlt0 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) vl_t23 (.const 2)) = some 0 := by
        rw [hlt, Option.some.injEq]; simp [Cmp.eval, show ¬((numSplits b : ℤ) < 2) by omega]
      exact evalIntRV_pbin_and_ones h20_te (evalIntRV_pnot_zero hlt0)
    have heq_holds := holdsInRV_pbin_or_right_of_zero hcf8 (evalIntRV_pnot_one h24_te)
    have ht38_te : evalIntRV rv (threadEnv L cid t) M₀ vl_t38 = some (rv.cuts 203 (ctaKeyVal cid) 0) := by
      simpa [vl_t38, vl_ctaKey] using evalIntRV_cutValue (s := 203) (w := .w32)
        (evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) hte) (evalIntRV_const _ _ _ 0)
    have ht16_te' : evalIntRV rv (threadEnv L cid t) M₀ vl_t16 = some (seqlen_q b : ℤ) := ht16_te
    have heq := evalIntRV_zcmp (c := .eq) ht38_te ht16_te'
    rw [holdsInRV_iff_evalIntRV heq] at heq_holds
    simp only [Cmp.eval, decide_eq_true_eq] at heq_holds
    have hcut : rv.cuts 203 (ctaKeyVal cid) 0 = (seqlen_q b : ℤ) := by split_ifs at heq_holds <;> omega
    have h := evalIntRV_cutValue (s := 203) (w := .w32)
      (evalIntRV_cta_id_nv (rv := rv) (M₀ := M₀) he) (evalIntRV_const _ _ _ 0)
    rw [hcut] at h; simpa [vl_t38, vl_ctaKey] using h
  exact ⟨b, mb, hb_eq, hmb_eq, hns_ge2, by exact_mod_cast hns_le, hmb_mul_lt.1, hseq_pos,
    hmb31, hcy_lt31, hb_lt31, ht2, ht5, ht14, ht84, ht16, ht17, ht23, ht38, h24_1⟩

theorem evalIntRV_vl_t24_intro {E : StructuralSummary} {BM maxS sBcast : ℕ}
    (hc : VlCutFacts E BM maxS sBcast)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv BK : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (hBM : BM = 16 ∨ BM = 8) (hmaxS_lt : maxS < 2 ^ 31)
    (hnx : L.nctaid.x < 2 ^ 31)
    (hSafeBM : ∀ b : Fin B, (H : ℤ) * (seqlen_q b : ℤ) + (BM - 1 : ℕ) < 2 ^ 31)
    (hcuts : E.CutValSatisfiesRV L M₀ rv)
    (he : EnvAgrees L cid t env) (hg : InGrid L 256 cid t)
    (b : Fin B) (mb : ℕ)
    (hb : ctaBidb L rv cid = (b : ℤ))
    (hmb : ctaMBlock L rv cid = (mb : ℤ))
    (hns_ge2 : 2 ≤ (numSplits b : ℤ))
    (hmb_mul : (mb : ℤ) * BM < (H : ℤ) * (seqlen_q b : ℤ)) :
    evalIntRV rv env M₀ (vl_t24 BM) = some 1 := by
  have ⟨ht2, _, _, _⟩ := evalIntRV_vl_cut153 hc F hcuts he hg
  have ⟨_, ht4, ht5, _, _, hmb31⟩ := evalIntRV_vl_cut190 hc F hnx (by rw [hb]; exact_mod_cast b.2) hcuts he hg
  rw [hb] at ht2
  rw [hmb] at ht5 hmb31
  have hbm := evalIntRV_vl_bMem_selp F he b ht2
  have ⟨_, ht16⟩ := evalIntRV_vl_seqlen F he b hbm
  have hp88 := evalIntRV_env_param (rv := rv) he M₀ F.hload_88; rw [F.hH_eq] at hp88
  have hml := F.hmax_idx_lt b
  have hml_nn : 0 ≤ (H : ℤ) * (seqlen_q b : ℤ) := by positivity
  have ht17 : evalIntRV rv env M₀ vl_t17 = some ((H : ℤ) * (seqlen_q b : ℤ)) :=
    evalIntRV_mulLo32_exact (bas := .s) hp88 ht16 (by omega) (by omega)
  have ht23 : evalIntRV rv env M₀ vl_t23 = some (numSplits b : ℤ) := evalIntRV_vl_ns F he b ht2
  have hns_le := F.hns_lt b
  have hmlBM := hSafeBM b
  have ht18 := evalIntRV_add32_exact (bas := .s) ht17 (evalIntRV_const _ _ _ ((BM - 1 : ℕ) : ℤ)) (by omega) (by omega)
  have hsh31 := evalIntRV_shr_s32_of_lt (k := 31) ht18 (evalIntRV_const _ _ _ 31) (by decide) (by omega) (by omega)
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)] at hsh31
  have h20 : evalIntRV rv env M₀ (vl_t20 BM) = some 1 := by
    rcases hBM with rfl | rfl
    · have hush := evalIntRV_shr_u32 (k := 28) hsh31 (evalIntRV_const _ _ _ 28) (by decide) (by norm_num) (by norm_num)
      rw [Int.zero_ediv] at hush
      have ht19 := evalIntRV_add32_exact (bas := .s) ht18 hush (by omega) (by omega)
      simp only [add_zero] at ht19
      have hdiv := evalIntRV_shr_s32_of_lt (k := 4) ht19 (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
      have hge := evalIntRV_setp_s32 (c := .ge) ht5 hdiv
      rw [toSigned_w32_of_lt hmb31,
          toSigned_w32_of_lt (by have := Int.ediv_le_self ((H : ℤ) * (seqlen_q b : ℤ) + 15) (by omega); omega)] at hge
      have hnot := evalIntRV_pnot hge
      have hnot1 : evalIntRV rv env M₀ (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) vl_t5
          (.app2 (.shr ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩)
            (.app2 (.ibin .add ⟨.s, .w32⟩) vl_t17 (.const ((16 - 1 : ℕ) : ℤ)))
            (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) vl_t17 (.const ((16 - 1 : ℕ) : ℤ))) (.const 31)) (.const 28)))
          (.const 4)))) = some 1 := by
        rw [hnot, Option.some.injEq]; simp [Cmp.eval, show ¬((mb : ℤ) ≥ ((H : ℤ) * (seqlen_q b : ℤ) + 15) / 16) by omega]
      exact evalIntRV_pbin_and_ones ht4 hnot1
    · have hush := evalIntRV_shr_u32 (k := 29) hsh31 (evalIntRV_const _ _ _ 29) (by decide) (by norm_num) (by norm_num)
      rw [Int.zero_ediv] at hush
      have ht19 := evalIntRV_add32_exact (bas := .s) ht18 hush (by omega) (by omega)
      simp only [add_zero] at ht19
      have hdiv := evalIntRV_shr_s32_of_lt (k := 3) ht19 (evalIntRV_const _ _ _ 3) (by decide) (by omega) (by omega)
      have hge := evalIntRV_setp_s32 (c := .ge) ht5 hdiv
      rw [toSigned_w32_of_lt hmb31,
          toSigned_w32_of_lt (by have := Int.ediv_le_self ((H : ℤ) * (seqlen_q b : ℤ) + 7) (by omega); omega)] at hge
      have hnot := evalIntRV_pnot hge
      have hnot1 : evalIntRV rv env M₀ (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) vl_t5
          (.app2 (.shr ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩)
            (.app2 (.ibin .add ⟨.s, .w32⟩) vl_t17 (.const ((8 - 1 : ℕ) : ℤ)))
            (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) vl_t17 (.const ((8 - 1 : ℕ) : ℤ))) (.const 31)) (.const 29)))
          (.const 3)))) = some 1 := by
        rw [hnot, Option.some.injEq]; simp [Cmp.eval, show ¬((mb : ℤ) ≥ ((H : ℤ) * (seqlen_q b : ℤ) + 7) / 8) by omega]
      exact evalIntRV_pbin_and_ones ht4 hnot1
  have hlt := evalIntRV_setp_s32 (c := .lt) ht23 (evalIntRV_const _ _ _ 2)
  rw [toSigned_w32_of_lt (by omega), toSigned_w32_of_lt (by norm_num)] at hlt
  have hlt0 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) vl_t23 (.const 2)) = some 0 := by
    rw [hlt, Option.some.injEq]; simp [Cmp.eval, show ¬((numSplits b : ℤ) < 2) by omega]
  exact evalIntRV_pbin_and_ones h20 (evalIntRV_pnot_zero hlt0)

theorem evalIntRV_vl_t45 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) :
    evalIntRV rv env M₀ vl_t7 = some 0 ∧
    evalIntRV rv env M₀ (.app3 .selp vl_t6 (.app1 .pnot vl_t7) (.const 1)) = some 1 := by
  have hp200 := evalIntRV_env_param (rv := rv) he M₀ F.hload_200
  have hp208 := evalIntRV_env_param (rv := rv) he M₀ F.hload_208
  have h7_0 : evalIntRV rv env M₀ vl_t7 = some 0 := by
    have h := evalIntRV_setp_s64 (c := .eq) hp200 (evalIntRV_const _ _ _ 0)
    have hneq : toSigned .w64 (paramInt L 200 .w64) ≠ 0 := by
      unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]
      have := F.hp200_b; have := F.hp200_ne0; split_ifs <;> omega
    simpa [vl_t7, toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval, hneq] using h
  refine ⟨h7_0, ?_⟩
  have h6 := evalIntRV_setp_s64 (c := .eq) hp208 (evalIntRV_const _ _ _ 0)
  by_cases h208 : paramInt L 208 .w64 = 0
  · rw [h208] at h6
    have h6_1 : evalIntRV rv env M₀ vl_t6 = some 1 := by
      simpa [vl_t6, toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval] using h6
    exact evalIntRV_selp_true_int h6_1 (evalIntRV_pnot_zero h7_0)
  · have hneq : toSigned .w64 (paramInt L 208 .w64) ≠ 0 := by
      unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]
      have := F.hp208_b; split_ifs <;> omega
    have h6_0 : evalIntRV rv env M₀ vl_t6 = some 0 := by
      simpa [vl_t6, toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval, hneq] using h6
    exact evalIntRV_selp_false_int h6_0 (evalIntRV_const _ _ _ 1)

theorem evalIntRV_vl_seqlen_signed {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ} {B H Dv BM BK maxS : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {tB : SymTerm}
    (F : PreFactsVL BM BK maxS L M₀ B H Dv seqlen_q numSplits)
    (he : EnvAgrees L cid t env) (b : Fin B)
    (htB : evalIntRV rv env M₀ tB = some (b : ℤ)) :
    let tBM := SymTerm.app3 .selp vl_t8 tB
      (.app1 (.initCell .w32) (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.app2 (.mulWide ⟨.s, .w32⟩) tB (.const 4))))
    let tOff := SymTerm.app2 (.mulWide ⟨.s, .w32⟩) tBM (.const 4)
    let tCu := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 200 .w64)) tOff
    let tDiff := SymTerm.app2 (.ibin .sub ⟨.s, .w32⟩)
      (.app1 (.initCell .w32) (.app2 (.ibin .add ⟨.b, .w64⟩) tCu (.const 4)))
      (.app1 (.initCell .w32) tCu)
    let tSu := SymTerm.app1 (.initCell .w32) (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 208 .w64)) tOff)
    evalIntRV rv env M₀ (.app3 .selp vl_t6 (signed32Term tDiff) (signed32Term tSu)) = some (seqlen_q b : ℤ) := by
  have hp208 := evalIntRV_env_param (rv := rv) he M₀ F.hload_208
  have hbm_eval := evalIntRV_vl_bMem_selp F he b htB
  have hbm := F.hbMem_b b; have hB := F.hB_lt; have hcu := F.hcu_mem b
  have hseq_lt : (seqlen_q b : ℤ) < 2 ^ 31 := by
    by_cases h208 : paramInt L 208 .w64 = 0
    · have := (F.hseq_mem b).1 h208; omega
    · have := ((F.hseq_mem b).2 h208).2; omega
  have h6 := evalIntRV_setp_s64 (c := .eq) hp208 (evalIntRV_const _ _ _ 0)
  by_cases h208 : paramInt L 208 .w64 = 0
  · rw [h208] at h6
    have h6_1 : evalIntRV rv env M₀ vl_t6 = some 1 := by
      simpa [vl_t6, toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval] using h6
    obtain ⟨_, _, hc0, hc1⟩ := evalIntRV_vl_cuStart_cuEnd F he b hbm_eval
    have hsub := evalIntRV_sub32_exact (bas := .s) hc1 hc0 (by omega) (by omega)
    rw [← (F.hseq_mem b).1 h208] at hsub
    dsimp only; exact evalIntRV_selp_true_int h6_1 (evalIntRV_signed32_of_lt hsub (Int.natCast_nonneg _) hseq_lt)
  · have hneq : toSigned .w64 (paramInt L 208 .w64) ≠ 0 := by
      unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]
      have := F.hp208_b; split_ifs <;> omega
    have h6_0 : evalIntRV rv env M₀ vl_t6 = some 0 := by
      simpa [vl_t6, toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval, hneq] using h6
    have h11 : evalIntRV rv env M₀ (.app2 (.mulWide ⟨.s, .w32⟩)
        (.app3 .selp vl_t8 tB (.app1 (.initCell .w32) (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.app2 (.mulWide ⟨.s, .w32⟩) tB (.const 4)))))
        (.const 4)) = some (bMemOf L M₀ b * 4) := by
      have hbm_e : evalIntRV rv env M₀ (.app3 .selp vl_t8 tB (.app1 (.initCell .w32)
          (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.app2 (.mulWide ⟨.s, .w32⟩) tB (.const 4))))) =
          some (bMemOf L M₀ b) := hbm_eval
      have h := evalIntRV_mulWide (t := ⟨.s, .w32⟩) (by decide) hbm_e (evalIntRV_const _ _ _ 4)
      simp only [ITy.read, Width.dbl, Width.bits, ↓reduceIte,
        toSigned_w32_of_lt (by omega : bMemOf L M₀ b < 2 ^ 31),
        toSigned_w32_of_lt (by norm_num : (4 : ℤ) < 2 ^ 31)] at h
      rw [h, Option.some.injEq, Int.emod_eq_of_lt (by omega) (by omega)]
    have hcap := F.hp208_cap h208
    have h15 := evalIntRV_add64_exact (bas := .s) hp208 h11 (by have := F.hp208_b; omega) (by omega)
    have hcell := evalIntRV_initCell (rv := rv) h15 (by have := F.hp208_b; omega) ((F.hseq_mem b).2 h208).1
    exact evalIntRV_selp_false_int h6_0 (evalIntRV_signed32_of_lt hcell (Int.natCast_nonneg _) hseq_lt)

theorem evalIntRV_vl_div_selp {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {t45 tRowS tSeqS tCut tFast : SymTerm} {row seq : ℤ}
    (h45 : evalIntRV rv env M t45 = some 1)
    (hrow : evalIntRV rv env M tRowS = some row)
    (hseq : evalIntRV rv env M tSeqS = some seq)
    (hrow0 : 0 ≤ row) (hseq1 : 1 ≤ seq) :
    let cond := SymTerm.app2 (.pbin .and)
      (.app2 (.zcmp .le) (.const 0) tRowS)
      (.app2 (.zcmp .le) (.const 1) (.app3 .selp t45 tSeqS .unknown))
    evalIntRV rv env M (.app3 .selp t45 (.app3 .selp cond (.app2 (.zbin .ediv .int) tRowS tSeqS) tCut) tFast) =
      some (row / seq) := by
  have h1 : evalIntRV rv env M (.app2 (.zcmp .le) (.const 0) tRowS) = some 1 := by
    simpa [Cmp.eval, hrow0] using evalIntRV_zcmp (c := .le) (evalIntRV_const rv env M 0) hrow
  have h2 : evalIntRV rv env M (.app2 (.zcmp .le) (.const 1) (.app3 .selp t45 tSeqS .unknown)) = some 1 := by
    simpa [Cmp.eval, hseq1] using evalIntRV_zcmp (c := .le) (evalIntRV_const rv env M 1) (evalIntRV_selp_true_int h45 hseq)
  exact evalIntRV_selp_true_int h45
    (evalIntRV_selp_true_int (evalIntRV_pbin_and_ones h1 h2) (evalIntRV_zbin_ediv hrow hseq))

theorem evalIntRV_vl_mod_selp {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {t45 tRowS tSeqS tCut tFast : SymTerm} {row seq : ℤ}
    (h45 : evalIntRV rv env M t45 = some 1)
    (hrow : evalIntRV rv env M tRowS = some row)
    (hseq : evalIntRV rv env M tSeqS = some seq)
    (hrow0 : 0 ≤ row) (hseq1 : 1 ≤ seq) :
    let cond := SymTerm.app2 (.pbin .and)
      (.app2 (.zcmp .le) (.const 0) tRowS)
      (.app2 (.zcmp .le) (.const 1) (.app3 .selp t45 tSeqS .unknown))
    evalIntRV rv env M (.app3 .selp t45 (.app3 .selp cond (.app2 (.zbin .emod .int) tRowS tSeqS) tCut) tFast) =
      some (row % seq) := by
  have h1 : evalIntRV rv env M (.app2 (.zcmp .le) (.const 0) tRowS) = some 1 := by
    simpa [Cmp.eval, hrow0] using evalIntRV_zcmp (c := .le) (evalIntRV_const rv env M 0) hrow
  have h2 : evalIntRV rv env M (.app2 (.zcmp .le) (.const 1) (.app3 .selp t45 tSeqS .unknown)) = some 1 := by
    simpa [Cmp.eval, hseq1] using evalIntRV_zcmp (c := .le) (evalIntRV_const rv env M 1) (evalIntRV_selp_true_int h45 hseq)
  exact evalIntRV_selp_true_int h45
    (evalIntRV_selp_true_int (evalIntRV_pbin_and_ones h1 h2) (evalIntRV_zbin_emod hrow hseq))

theorem evalIntRV_vl_lse_accum_addr_sbh {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : Nat} (he : EnvAgrees L cid t env)
    {tS tCu tH tI : SymTerm} {s cu h i : ℤ}
    (hp72 : MemRead.load L.param 72 .w64 = some (.int (paramInt L 72 .w64)))
    (hp96 : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64)))
    (hp104 : MemRead.load L.param 104 .w64 = some (.int (paramInt L 104 .w64)))
    (hs : evalIntRV rv env M tS = some s)
    (hcu : evalIntRV rv env M tCu = some cu)
    (hh : evalIntRV rv env M tH = some h)
    (hi : evalIntRV rv env M tI = some i)
    (hs0 : 0 ≤ s) (hsl : s < 2 ^ 31)
    (hh0 : 0 ≤ h) (hhl : h < 2 ^ 31)
    (hi0 : 0 ≤ i) (hil : i < 2 ^ 31) :
    let sTerm := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 96 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) tS)
    let hTerm := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 104 .w64))
      (.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (.int true .w64) (.int true .w32) .w64 .w32) tH)
    let iTerm := SymTerm.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (.int true .w64) (.int true .w32) .w64 .w32) tI
    let idxSum := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) sTerm tCu) hTerm) iTerm
    evalIntRV rv env M (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 72 .w64))
      (.app2 (.shl ⟨.b, .w64⟩) idxSum (.const 2))) =
      some ((paramInt L 72 .w64 +
        (s * signedBits .w64 (paramInt L 96 .w64) +
         h * signedBits .w64 (paramInt L 104 .w64) +
         i + cu) * 4) % 2 ^ 64) := by
  have hs_c := evalIntRV_cvt_s32_64 (ds := true) hs hs0 hsl
  have hh_c := evalIntRV_cvtData_s32_s64 hh hh0 hhl
  have hi_c := evalIntRV_cvtData_s32_s64 hi hi0 hil
  have hp72_e := evalIntRV_env_param (rv := rv) he M hp72
  have hp96_e := evalIntRV_env_param (rv := rv) he M hp96
  have hp104_e := evalIntRV_env_param (rv := rv) he M hp104
  have hmulS := evalIntRV_mulLo64 (bas := .s) hp96_e hs_c
  have haddSC := evalIntRV_add64 (bas := .s) hmulS hcu
  have hmulH := evalIntRV_mulLo64 (bas := .s) hp104_e hh_c
  have haddSCH := evalIntRV_add64 (bas := .s) haddSC hmulH
  have haddAll := evalIntRV_add64 (bas := .s) haddSCH hi_c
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
  have hm1 : ∀ a b m : ℤ, (a % m * b) % m = (a * b) % m := fun a b m => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have hm2 : ∀ a b c m : ℤ, ((a % m + b) + c) % m = (a + b + c) % m := fun a b c m => by
    rw [Int.add_assoc, Int.emod_add_emod, ← Int.add_assoc]
  have hm3 : ∀ a b c m : ℤ, (a + b % m * c) % m = (a + b * c) % m := fun a b c m => by
    rw [Int.add_emod, hm1, ← Int.add_emod]
  repeat (first | rw [Int.add_emod_emod] | rw [Int.emod_add_emod] | rw [hm1] | rw [hm2] | rw [hm3])
  refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd
    ⟨(k104 * h + k96 * s) * 4, ?_⟩)
  rw [hk96, hk104]; ring

theorem evalIntRV_vl_lse_accum_addr_hcs {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : Nat} (he : EnvAgrees L cid t env)
    {tS tCu tH tI : SymTerm} {s cu h i : ℤ}
    (hp72 : MemRead.load L.param 72 .w64 = some (.int (paramInt L 72 .w64)))
    (hp96 : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64)))
    (hp104 : MemRead.load L.param 104 .w64 = some (.int (paramInt L 104 .w64)))
    (hs : evalIntRV rv env M tS = some s)
    (hcu : evalIntRV rv env M tCu = some cu)
    (hh : evalIntRV rv env M tH = some h)
    (hi : evalIntRV rv env M tI = some i)
    (hs0 : 0 ≤ s) (hsl : s < 2 ^ 31)
    (hh0 : 0 ≤ h) (hhl : h < 2 ^ 31)
    (hi0 : 0 ≤ i) (hil : i < 2 ^ 31) :
    let sTerm := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 96 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) tS)
    let hTerm := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 104 .w64))
      (.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (.int true .w64) (.int true .w32) .w64 .w32) tH)
    let iTerm := SymTerm.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false } (.int true .w64) (.int true .w32) .w64 .w32) tI
    let idxSum := SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) hTerm tCu) iTerm) sTerm
    evalIntRV rv env M (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 72 .w64))
      (.app2 (.shl ⟨.b, .w64⟩) idxSum (.const 2))) =
      some ((paramInt L 72 .w64 +
        (s * signedBits .w64 (paramInt L 96 .w64) +
         h * signedBits .w64 (paramInt L 104 .w64) +
         i + cu) * 4) % 2 ^ 64) := by
  have hs_c := evalIntRV_cvt_s32_64 (ds := true) hs hs0 hsl
  have hh_c := evalIntRV_cvtData_s32_s64 hh hh0 hhl
  have hi_c := evalIntRV_cvtData_s32_s64 hi hi0 hil
  have hp72_e := evalIntRV_env_param (rv := rv) he M hp72
  have hp96_e := evalIntRV_env_param (rv := rv) he M hp96
  have hp104_e := evalIntRV_env_param (rv := rv) he M hp104
  have hmulH := evalIntRV_mulLo64 (bas := .s) hp104_e hh_c
  have haddHC := evalIntRV_add64 (bas := .s) hmulH hcu
  have haddHCI := evalIntRV_add64 (bas := .s) haddHC hi_c
  have hmulS := evalIntRV_mulLo64 (bas := .s) hp96_e hs_c
  have haddAll := evalIntRV_add64 (bas := .s) haddHCI hmulS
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
  have hm1 : ∀ a b m : ℤ, (a % m * b) % m = (a * b) % m := fun a b m => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have hm2 : ∀ a b c m : ℤ, ((a % m + b) + c) % m = (a + b + c) % m := fun a b c m => by
    rw [Int.add_assoc, Int.emod_add_emod, ← Int.add_assoc]
  have hm3 : ∀ a b c m : ℤ, (a + b % m * c) % m = (a + b * c) % m := fun a b c m => by
    rw [Int.add_emod, hm1, ← Int.add_emod]
  repeat (first | rw [Int.add_emod_emod] | rw [Int.emod_add_emod] | rw [hm1] | rw [hm2] | rw [hm3])
  refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd
    ⟨(k104 * h + k96 * s) * 4, ?_⟩)
  rw [hk96, hk104]; ring

/-- Extract `0 ≤ v < 2^32`, `-1 ≤ toSigned .w32 v < maxS`, and `(row < mx → toSigned .w32 v < ns)`
from Varlen bcast `cutFacts` (`CF[20]` and `CF[21]`/`CF[22]`). -/
theorem extract_vl_bcast_bounds {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tBcast tAct tRowS tMxS tNsS tRest1 tRest2 tRest3 : SymTerm}
    {v row mx ns maxS : ℤ}
    (hv : evalIntRV rv env M tBcast = some v)
    (hact : evalIntRV rv env M tAct = some 1)
    (hrow : evalIntRV rv env M tRowS = some row)
    (hmx : evalIntRV rv env M tMxS = some mx)
    (hns : evalIntRV rv env M tNsS = some ns)
    (hcf20 : HoldsInRV rv env M (.app2 (.pbin .and)
      (.app2 (.zcmp .le) (.const 0) tBcast)
      (.app2 (.zcmp .lt) tBcast (.const 4294967296))))
    (hcf_body : HoldsInRV rv env M (.app2 (.pbin .or) (.app1 .pnot tAct)
      (.app2 (.pbin .and)
        (.app2 (.pbin .and)
          (.app2 (.pbin .and)
            (.app2 (.pbin .and)
              (.app2 (.pbin .and)
                (.app2 (.zcmp .le) (.const (-1)) (signed32Term tBcast))
                (.app2 (.zcmp .lt) (signed32Term tBcast) (.const maxS)))
              (.app2 (.pbin .or) (.app1 .pnot (.app2 (.zcmp .lt) tRowS tMxS))
                (.app2 (.zcmp .lt) (signed32Term tBcast) tNsS)))
            tRest1)
          tRest2)
        tRest3))) :
    0 ≤ v ∧ v < 2 ^ 32 ∧ -1 ≤ toSigned .w32 v ∧ toSigned .w32 v < maxS ∧
    (row < mx → toSigned .w32 v < ns) := by
  obtain ⟨h0, h32⟩ := holdsInRV_pbin_and_elim hcf20
  rw [holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ 0) hv)] at h0
  rw [holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .lt) hv (evalIntRV_const _ _ _ 4294967296))] at h32
  simp only [Cmp.eval, decide_eq_true_eq] at h0 h32
  have hv0 : 0 ≤ v := by split_ifs at h0 <;> omega
  have hv32 : v < 2 ^ 32 := by split_ifs at h32 <;> omega
  have hbody := holdsInRV_pbin_or_right_of_zero hcf_body (evalIntRV_pnot_one hact)
  obtain ⟨hL, _⟩ := holdsInRV_pbin_and_elim hbody
  obtain ⟨hL2, _⟩ := holdsInRV_pbin_and_elim hL
  obtain ⟨hL3, _⟩ := holdsInRV_pbin_and_elim hL2
  obtain ⟨hRng, hLtNs⟩ := holdsInRV_pbin_and_elim hL3
  obtain ⟨hGeM1, hLtMax⟩ := holdsInRV_pbin_and_elim hRng
  have hs : evalIntRV rv env M (signed32Term tBcast) = some (toSigned .w32 v) :=
    evalIntRV_signed32_selp hv
  rw [holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ (-1)) hs)] at hGeM1
  rw [holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .lt) hs (evalIntRV_const _ _ _ maxS))] at hLtMax
  simp only [Cmp.eval, decide_eq_true_eq] at hGeM1 hLtMax
  have hge1 : -1 ≤ toSigned .w32 v := by split_ifs at hGeM1 <;> omega
  have hltM : toSigned .w32 v < maxS := by split_ifs at hLtMax <;> omega
  refine ⟨hv0, hv32, hge1, hltM, fun hrm => ?_⟩
  have hrm1 : evalIntRV rv env M (.app2 (.zcmp .lt) tRowS tMxS) = some 1 := by
    simpa [Cmp.eval, hrm] using evalIntRV_zcmp (c := .lt) hrow hmx
  have hnsH := holdsInRV_pbin_or_right_of_zero hLtNs (evalIntRV_pnot_one hrm1)
  rw [holdsInRV_iff_evalIntRV (evalIntRV_zcmp (c := .lt) hs hns)] at hnsH
  simp only [Cmp.eval, decide_eq_true_eq] at hnsH
  split_ifs at hnsH <;> omega

/-- Short-circuit `bcast` rawVal when the warp-0 or warps-1..7 hit guard evaluates to `1`. -/
theorem evalIntRV_vl_bcast_warp0_hit {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tAct tHit tEqTid tVal tRest : SymTerm} {v : ℤ}
    (hact : evalIntRV rv env M tAct = some 1)
    (hhit : evalIntRV rv env M tHit = some 1)
    (hval : evalIntRV rv env M tVal = some v) :
    evalIntRV rv env M (.app3 .selp
      (.app2 (.pbin .or) (.app2 (.pbin .and) tAct tHit) (.app2 (.pbin .and) tEqTid tHit))
      tVal tRest) = some v :=
  evalIntRV_selp_true_int (evalIntRV_pbin_or_left (evalIntRV_pbin_and_ones hact hhit)) hval

/-- Short-circuit `bcast` rawVal for warps 1..7 (`(tAct ∧ tHit) ∨ (tEqTid ∧ tHit)`). -/
theorem evalIntRV_vl_bcast_warps_hit {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tAct tHit tEqTid tVal tRest : SymTerm} {v : ℤ}
    (hact : evalIntRV rv env M tAct = some 1)
    (hhit : evalIntRV rv env M tHit = some 1)
    (hval : evalIntRV rv env M tVal = some v) :
    evalIntRV rv env M (.app3 .selp
      (.app2 (.pbin .or) (.app2 (.pbin .and) tAct tHit) (.app2 (.pbin .and) tEqTid tHit))
      tVal tRest) = some v :=
  evalIntRV_selp_true_int (evalIntRV_pbin_or_left (evalIntRV_pbin_and_ones hact hhit)) hval

end VarlenCore

end FA_3.FlashAttnFwdCombine.Varlen
