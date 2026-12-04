import FA3.FlashAttnFwdSm90.sm90_8a3789d9a6.Internal.DRF.Summary
import FA3.FlashAttnFwdSm90.sm90_8a3789d9a6.Internal.DLF.Certificate

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 2000000
set_option maxHeartbeats 16000000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.DlfDrf
open PtxSem.Symbolic.Reconstruct.DlfDrf.DlfSummary
open FA_3.FlashAttnFwdSm90.«8a3789d9a6».DRF

namespace FA_3.FlashAttnFwdSm90.«8a3789d9a6».DRF.SoundCore

abbrev dSum : DlfSummary := FA_3.FlashAttnFwdSm90.«8a3789d9a6».DLF.summary

/-! ### 1. DisjointMod from concrete non-overlapping intervals -/

theorem disjointMod_of_intervals {a₁ a₂ : ℤ} {b₁ b₂ : Nat} {lo₁ hi₁ lo₂ hi₂ : ℤ}
    (hb1 : 1 ≤ b₁) (hb2 : 1 ≤ b₂)
    (h1lo : lo₁ ≤ a₁) (h1hi : a₁ + (b₁ : ℤ) ≤ hi₁)
    (h2lo : lo₂ ≤ a₂) (h2hi : a₂ + (b₂ : ℤ) ≤ hi₂)
    (hsep : hi₁ ≤ lo₂ ∨ hi₂ ≤ lo₁)
    (h01 : 0 ≤ lo₁) (h02 : 0 ≤ lo₂)
    (hcap1 : hi₁ ≤ 4294967296) (hcap2 : hi₂ ≤ 4294967296) :
    DisjointMod 4294967296 a₁ b₁ a₂ b₂ := by
  unfold DisjointMod
  rcases hsep with h12 | h21
  · have hmod1 : (a₂ - a₁) % 4294967296 = a₂ - a₁ := Int.emod_eq_of_lt (by omega) (by omega)
    have hmod2 : (a₁ - a₂) % 4294967296 = a₁ - a₂ + 4294967296 := by
      rw [← Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
    omega
  · have hmod1 : (a₂ - a₁) % 4294967296 = a₂ - a₁ + 4294967296 := by
      rw [← Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
    have hmod2 : (a₁ - a₂) % 4294967296 = a₁ - a₂ := Int.emod_eq_of_lt (by omega) (by omega)
    omega

/-! ### 2. `SymTerm.evalVal` → `evalValWith` (for reduce-free terms, e.g. all 406 guards) -/

def hasReduce : SymTerm → Bool
  | .const _ | .var _ | .unknown => false
  | .app1 _ a => hasReduce a
  | .app2 _ a b => hasReduce a || hasReduce b
  | .app3 (.reduce _ _) _ _ _ => true
  | .app3 _ a b c => hasReduce a || hasReduce b || hasReduce c

theorem evalVal_imp_evalValWith {onCarried : Nat → Nat → Nat → ℤ → ℤ → Option (Val ℝ)}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    (hnc : ∀ s c i za zb, env (.carriedAt s c i za zb) = none)
    {t : SymTerm} (hnr : hasReduce t = false) {v : Val ℝ}
    (h : t.evalVal env M₀ = some v) :
    evalValWith onCarried true env M₀ t = some v := by
  induction t generalizing v with
  | const z => simpa [SymTerm.evalVal, evalValWith] using h
  | var x => simpa [SymTerm.evalVal, evalValWith] using h
  | unknown => simp [SymTerm.evalVal] at h
  | app1 f a ih =>
    simp only [SymTerm.evalVal, Option.bind_eq_bind] at h
    cases ha : a.evalVal env M₀ with
    | none => rw [ha] at h; cases h
    | some va =>
      rw [ha] at h; simp only [Option.bind_some] at h
      simp only [evalValWith, Option.bind_eq_bind, ih hnr ha, Option.bind_some, h]
  | app2 f a b iha ihb =>
    simp only [hasReduce, Bool.or_eq_false_iff] at hnr
    cases f with
    | carried s c i =>
      simp only [SymTerm.evalVal, Option.bind_eq_bind] at h
      cases ha : a.evalVal env M₀ with
      | none => rw [ha] at h; cases h
      | some va =>
        rw [ha] at h; simp only [Option.bind_some] at h
        cases hb : b.evalVal env M₀ with
        | none => rw [hb] at h; cases h
        | some vb =>
          rw [hb] at h; simp only [Option.bind_some] at h
          cases va <;> cases vb <;> simp [Fn2.evalVal, hnc] at h
    | _ =>
      simp only [SymTerm.evalVal, Option.bind_eq_bind] at h
      cases ha : a.evalVal env M₀ with
      | none => rw [ha] at h; cases h
      | some va =>
        rw [ha] at h; simp only [Option.bind_some] at h
        cases hb : b.evalVal env M₀ with
        | none => rw [hb] at h; cases h
        | some vb =>
          rw [hb] at h; simp only [Option.bind_some] at h
          simp only [evalValWith, Option.bind_eq_bind, iha hnr.1 ha, ihb hnr.2 hb, Option.bind_some, h]
  | app3 f a b c iha ihb ihc =>
    cases f with
    | reduce _ _ => simp [hasReduce] at hnr
    | selp =>
      simp only [hasReduce, Bool.or_eq_false_iff] at hnr
      simp only [SymTerm.evalVal, Option.bind_eq_bind] at h
      cases ha : a.evalVal env M₀ with
      | none => rw [ha] at h; cases h
      | some va =>
        rw [ha] at h; simp only [Option.bind_some] at h
        simp only [evalValWith, Option.bind_eq_bind, iha hnr.1.1 ha, Option.bind_some]
        split_ifs at h ⊢
        · exact ihb hnr.1.2 h
        · exact ihc hnr.2 h
    | wgElemOf g s w =>
      simp only [hasReduce, Bool.or_eq_false_iff] at hnr
      simp only [SymTerm.evalVal, Option.bind_eq_bind] at h
      cases ha : a.evalVal env M₀ with
      | none => rw [ha] at h; cases h
      | some va =>
        rw [ha] at h; simp only [Option.bind_some] at h
        cases hb : b.evalVal env M₀ with
        | none => rw [hb] at h; cases h
        | some vb =>
          rw [hb] at h; simp only [Option.bind_some] at h
          cases hc : c.evalVal env M₀ with
          | none => rw [hc] at h; cases h
          | some vc =>
            rw [hc] at h; simp only [Option.bind_some] at h
            simp only [evalValWith, Option.bind_eq_bind, iha hnr.1.1 ha, ihb hnr.1.2 hb, ihc hnr.2 hc, Option.bind_some]
            exact h
    | familyReadOf g s fld =>
      simp only [hasReduce, Bool.or_eq_false_iff] at hnr
      simp only [SymTerm.evalVal, Option.bind_eq_bind] at h
      cases ha : a.evalVal env M₀ with
      | none => rw [ha] at h; cases h
      | some va =>
        rw [ha] at h; simp only [Option.bind_some] at h
        cases hb : b.evalVal env M₀ with
        | none => rw [hb] at h; cases h
        | some vb =>
          rw [hb] at h; simp only [Option.bind_some] at h
          simp only [evalValWith, Option.bind_eq_bind, iha hnr.1.1 ha, ihb hnr.1.2 hb, Option.bind_some]
          exact h
    | _ =>
      simp only [hasReduce, Bool.or_eq_false_iff] at hnr
      simp only [SymTerm.evalVal, Option.bind_eq_bind] at h
      cases ha : a.evalVal env M₀ with
      | none => rw [ha] at h; cases h
      | some va =>
        rw [ha] at h; simp only [Option.bind_some] at h
        cases hb : b.evalVal env M₀ with
        | none => rw [hb] at h; cases h
        | some vb =>
          rw [hb] at h; simp only [Option.bind_some] at h
          cases hc : c.evalVal env M₀ with
          | none => rw [hc] at h; cases h
          | some vc =>
            rw [hc] at h; simp only [Option.bind_some] at h
            simp only [evalValWith, Option.bind_eq_bind, iha hnr.1.1 ha, ihb hnr.1.2 hb, ihc hnr.2 hc, Option.bind_some, h]

theorem holdsIn_imp_evalIntExt {folds : List CarriedFoldSpec} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {c : SymTerm}
    (hnc : ∀ s c' i za zb, env (.carriedAt s c' i za zb) = none)
    (hnr : hasReduce c = false)
    (h : HoldsIn env M₀ c) :
    evalIntExt folds true env M₀ c = some 1 := by
  unfold HoldsIn at h
  unfold evalIntExt evalValExt
  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [evalVal_imp_evalValWith hnc hnr h]

theorem evalInt_imp_evalIntExt {folds : List CarriedFoldSpec} {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {c : SymTerm} {z : ℤ}
    (hnc : ∀ s c' i za zb, env (.carriedAt s c' i za zb) = none)
    (hnr : hasReduce c = false)
    (h : evalInt env M₀ c = some z) :
    evalIntExt folds true env M₀ c = some z := by
  unfold evalInt at h
  cases hv : c.evalVal env M₀ with
  | none => rw [hv] at h; cases h
  | some v =>
    rw [hv] at h
    cases v with
    | int z' =>
      simp only [Option.some.injEq] at h; subst h
      unfold evalIntExt evalValExt
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [evalVal_imp_evalValWith hnc hnr hv]
    | _ => cases h

/-! ### 3. `Fn1/Fn2/Fn3` pure-int soundness -/

def fn2IsPure (f : Fn2) : Bool :=
  !f.isData && match f with | .cutValue _ _ => false | _ => true

def fn3IsPure (f : Fn3) : Bool :=
  !f.isData && match f with | .selp => false | _ => true

theorem fn1_evalVal_of_not_isData (f : Fn1) (hf : f.isData = false) (M₀ : Mem ℝ) (za : ℤ) :
    f.evalVal M₀ (.int za) = (f.eval za).map Val.int := by
  cases f <;> simp [Fn1.isData, Fn1.evalVal, Fn1.eval] at hf ⊢

theorem fn2_evalVal_of_pure (f : Fn2) (hf : fn2IsPure f = true) (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (za zb : ℤ) :
    f.evalVal env M₀ (.int za) (.int zb) = (f.eval za zb).map Val.int := by
  cases f <;> simp [fn2IsPure, Fn2.isData, Fn2.evalVal, Fn2.eval] at hf ⊢

theorem fn3_evalVal_of_pure (f : Fn3) (hf : fn3IsPure f = true) (za zb zc : ℤ) :
    f.evalVal (.int za : Val ℝ) (.int zb) (.int zc) = (f.eval za zb zc).map Val.int := by
  cases f <;> simp [fn3IsPure, Fn3.isData, Fn3.evalVal, Fn3.eval] at hf ⊢

theorem evalIntExt_iff_evalValWith {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : SymTerm} {z : ℤ} :
    evalIntExt dSum.carriedFolds true env M₀ t = some z ↔
    evalValWith (evalCarried dSum.carriedFolds env M₀) true env M₀ t = some (.int z) := by
  unfold evalIntExt evalValExt
  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  cases evalValWith (evalCarried dSum.carriedFolds env M₀) true env M₀ t with
  | none => simp
  | some v => cases v <;> simp

theorem evalIntExt_const {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} (z : ℤ) :
    evalIntExt dSum.carriedFolds true env M₀ (.const z) = some z :=
  evalIntExt_iff_evalValWith.mpr rfl

theorem evalIntExt_app2_pure {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {f : Fn2} (hp : fn2IsPure f = true) {a b : SymTerm} {za zb z : ℤ}
    (ha : evalIntExt dSum.carriedFolds true env M₀ a = some za)
    (hb : evalIntExt dSum.carriedFolds true env M₀ b = some zb)
    (hf : f.eval za zb = some z) :
    evalIntExt dSum.carriedFolds true env M₀ (.app2 f a b) = some z := by
  rw [evalIntExt_iff_evalValWith]
  cases f with
  | carried _ _ _ => simp [fn2IsPure, Fn2.isData] at hp
  | _ =>
    simp only [evalValWith, Option.bind_eq_bind, evalIntExt_iff_evalValWith.mp ha,
      evalIntExt_iff_evalValWith.mp hb, Option.bind_some, fn2_evalVal_of_pure _ hp, hf, Option.map_some]

theorem evalIntExt_app3_pure {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {f : Fn3} (hp : fn3IsPure f = true) {a b c : SymTerm} {za zb zc z : ℤ}
    (ha : evalIntExt dSum.carriedFolds true env M₀ a = some za)
    (hb : evalIntExt dSum.carriedFolds true env M₀ b = some zb)
    (hc : evalIntExt dSum.carriedFolds true env M₀ c = some zc)
    (hf : f.eval za zb zc = some z) :
    evalIntExt dSum.carriedFolds true env M₀ (.app3 f a b c) = some z := by
  rw [evalIntExt_iff_evalValWith]
  cases f with
  | selp => simp [fn3IsPure] at hp
  | wgElemOf _ _ _ => simp [fn3IsPure, Fn3.isData] at hp
  | familyReadOf _ _ _ => simp [fn3IsPure, Fn3.isData] at hp
  | reduce _ _ => simp [fn3IsPure, Fn3.isData] at hp
  | _ =>
    simp only [evalValWith, Option.bind_eq_bind, evalIntExt_iff_evalValWith.mp ha,
      evalIntExt_iff_evalValWith.mp hb, evalIntExt_iff_evalValWith.mp hc,
      Option.bind_some, fn3_evalVal_of_pure _ hp, hf, Option.map_some]

private theorem find?_atoms_sound {atoms : List (SymTerm × ℤ)}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    (hat : ∀ p ∈ atoms, evalIntExt dSum.carriedFolds true env M₀ p.1 = some p.2)
    {t : SymTerm} {p : SymTerm × ℤ}
    (hf : atoms.find? (fun q => symTermEq t q.1) = some p) :
    evalIntExt dSum.carriedFolds true env M₀ t = some p.2 := by
  have hmem := List.mem_of_find?_eq_some hf
  have hpred := List.find?_some hf
  rw [(symTermEq_iff t p.1).mp hpred]; exact hat p hmem

/-! ### 4. `evalPure` soundness -/

def fn3IsSelp : Fn3 → Bool | .selp => true | _ => false

theorem fn3IsSelp_iff (f : Fn3) : fn3IsSelp f = true ↔ f = .selp := by
  cases f <;> simp [fn3IsSelp]

def evalPure (atoms : List (SymTerm × ℤ)) (tid part : Nat) : SymTerm → Option ℤ
  | .const z => some z
  | .var .tid => some (tid : ℤ)
  | .var .accessPart => some (part : ℤ)
  | .var v => (atoms.find? (fun p => symTermEq (.var v) p.1)).map (·.2)
  | .unknown => none
  | .app1 f a =>
    match atoms.find? (fun p => symTermEq (.app1 f a) p.1) with
    | some (_, z) => some z
    | none => if f.isData then none else (evalPure atoms tid part a).bind fun za => f.eval za
  | .app2 f a b =>
    match atoms.find? (fun p => symTermEq (.app2 f a b) p.1) with
    | some (_, z) => some z
    | none => if !fn2IsPure f then none else
      (evalPure atoms tid part a).bind fun za =>
        (evalPure atoms tid part b).bind fun zb => f.eval za zb
  | .app3 f a b c =>
    match atoms.find? (fun p => symTermEq (.app3 f a b c) p.1) with
    | some (_, z) => some z
    | none =>
      if fn3IsSelp f then
        (evalPure atoms tid part a).bind fun za =>
          if za == 1 then evalPure atoms tid part b else evalPure atoms tid part c
      else if !fn3IsPure f then none else
        (evalPure atoms tid part a).bind fun za =>
          (evalPure atoms tid part b).bind fun zb =>
            (evalPure atoms tid part c).bind fun zc => f.eval za zb zc

theorem evalPure_sound {atoms : List (SymTerm × ℤ)} {tid part : Nat}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    (hat : ∀ p ∈ atoms, evalIntExt dSum.carriedFolds true env M₀ p.1 = some p.2)
    (htid : env .tid = some (.int (tid : ℤ)))
    (hpart : env .accessPart = some (.int (part : ℤ)))
    {t : SymTerm} {z : ℤ}
    (h : evalPure atoms tid part t = some z) :
    evalIntExt dSum.carriedFolds true env M₀ t = some z := by
  induction t generalizing z with
  | const c => simp only [evalPure, Option.some.injEq] at h; subst h; rw [evalIntExt_iff_evalValWith]; rfl
  | var v =>
    cases v with
    | tid => simp only [evalPure, Option.some.injEq] at h; subst h; rw [evalIntExt_iff_evalValWith]; exact htid
    | accessPart => simp only [evalPure, Option.some.injEq] at h; subst h; rw [evalIntExt_iff_evalValWith]; exact hpart
    | _ =>
      simp only [evalPure] at h
      cases hf : atoms.find? (fun p => symTermEq (.var _) p.1) with
      | none => rw [hf] at h; cases h
      | some p => rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; exact find?_atoms_sound hat hf
  | unknown => cases h
  | app1 f a iha =>
    simp only [evalPure] at h
    cases hf : atoms.find? (fun p => symTermEq (.app1 f a) p.1) with
    | some p => rw [hf] at h; simp only [Option.some.injEq] at h; subst h; exact find?_atoms_sound hat hf
    | none =>
      rw [hf] at h
      cases hd : f.isData with
      | true => rw [hd] at h; simp at h
      | false =>
        rw [hd] at h; simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h
        obtain ⟨za, hza, hfz⟩ := h
        rw [evalIntExt_iff_evalValWith]
        simp only [evalValWith, Option.bind_eq_bind, evalIntExt_iff_evalValWith.mp (iha hza),
          Option.bind_some, fn1_evalVal_of_not_isData f hd, hfz, Option.map_some]
  | app2 f a b iha ihb =>
    simp only [evalPure] at h
    cases hf : atoms.find? (fun p => symTermEq (.app2 f a b) p.1) with
    | some p => rw [hf] at h; simp only [Option.some.injEq] at h; subst h; exact find?_atoms_sound hat hf
    | none =>
      rw [hf] at h
      cases hp : fn2IsPure f with
      | false => rw [hp] at h; simp at h
      | true =>
        rw [hp] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h
        obtain ⟨za, hza, zb, hzb, hfz⟩ := h
        exact evalIntExt_app2_pure hp (iha hza) (ihb hzb) hfz
  | app3 f a b c iha ihb ihc =>
    simp only [evalPure] at h
    cases hf : atoms.find? (fun p => symTermEq (.app3 f a b c) p.1) with
    | some p => rw [hf] at h; simp only [Option.some.injEq] at h; subst h; exact find?_atoms_sound hat hf
    | none =>
      rw [hf] at h; dsimp only at h
      by_cases hs : fn3IsSelp f = true
      · simp only [hs, ↓reduceIte, Option.bind_eq_some_iff] at h
        have rfl_f := (fn3IsSelp_iff f).mp hs; subst rfl_f
        obtain ⟨za, hza, hres⟩ := h
        rw [evalIntExt_iff_evalValWith]
        simp only [evalValWith, Option.bind_eq_bind, evalIntExt_iff_evalValWith.mp (iha hza), Option.bind_some]
        by_cases h1 : za = 1
        · subst h1; simp only [beq_self_eq_true, ↓reduceIte] at hres ⊢
          exact evalIntExt_iff_evalValWith.mp (ihb hres)
        · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, Val.int.injEq, h1] at hres ⊢
          exact evalIntExt_iff_evalValWith.mp (ihc hres)
      · simp only [hs, ↓reduceIte] at h
        cases hp : fn3IsPure f with
        | false => rw [hp] at h; simp at h
        | true =>
          rw [hp] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h
          obtain ⟨za, hza, zb, hzb, zc, hzc, hfz⟩ := h
          exact evalIntExt_app3_pure hp (iha hza) (ihb hzb) (ihc hzc) hfz

/-! ### 5. `Trie4` uniqueness soundness -/

inductive Trie4 where
  | empty | leaf | node (c0 c1 c2 c3 : Trie4)

def Trie4.insert : Nat → Nat → Trie4 → Option Trie4
  | 0, _, .empty => some .leaf
  | 0, _, _ => none
  | d + 1, x, .empty =>
    match x % 4 with
    | 0 => match Trie4.insert d (x / 4) .empty with | some t => some (.node t .empty .empty .empty) | none => none
    | 1 => match Trie4.insert d (x / 4) .empty with | some t => some (.node .empty t .empty .empty) | none => none
    | 2 => match Trie4.insert d (x / 4) .empty with | some t => some (.node .empty .empty t .empty) | none => none
    | _ => match Trie4.insert d (x / 4) .empty with | some t => some (.node .empty .empty .empty t) | none => none
  | d + 1, x, .node c0 c1 c2 c3 =>
    match x % 4 with
    | 0 => match Trie4.insert d (x / 4) c0 with | some t => some (.node t c1 c2 c3) | none => none
    | 1 => match Trie4.insert d (x / 4) c1 with | some t => some (.node c0 t c2 c3) | none => none
    | 2 => match Trie4.insert d (x / 4) c2 with | some t => some (.node c0 c1 t c3) | none => none
    | _ => match Trie4.insert d (x / 4) c3 with | some t => some (.node c0 c1 c2 t) | none => none
  | _ + 1, _, .leaf => none

def Trie4.mem : Nat → Nat → Trie4 → Bool
  | 0, _, .leaf => true
  | 0, _, _ => false
  | d + 1, x, .node c0 c1 c2 c3 =>
    match x % 4 with
    | 0 => Trie4.mem d (x / 4) c0
    | 1 => Trie4.mem d (x / 4) c1
    | 2 => Trie4.mem d (x / 4) c2
    | _ => Trie4.mem d (x / 4) c3
  | _ + 1, _, _ => false

theorem Trie4.mem_empty (d x : Nat) : Trie4.mem d x .empty = false := by
  cases d <;> rfl

theorem Trie4.insert_sound {d x : Nat} {tr tr' : Trie4}
    (hx : x < 4 ^ d) (h : Trie4.insert d x tr = some tr') :
    Trie4.mem d x tr = false ∧
    Trie4.mem d x tr' = true ∧
    ∀ y < 4 ^ d, y ≠ x → Trie4.mem d y tr' = Trie4.mem d y tr := by
  induction d generalizing x tr tr' with
  | zero =>
    cases tr with
    | empty =>
      simp only [Trie4.insert, Option.some.injEq] at h; subst h
      refine ⟨rfl, rfl, fun y hy hne => by omega⟩
    | leaf => cases h
    | node _ _ _ _ => cases h
  | succ d ih =>
    have hxq : x / 4 < 4 ^ d := by have : 4 ^ (d + 1) = 4 ^ d * 4 := Nat.pow_succ _ _; omega
    have hmod : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    cases tr with
    | leaf => cases h
    | empty =>
      rcases hmod with hm | hm | hm | hm <;>
        (simp only [Trie4.insert, hm] at h
         cases hi : Trie4.insert d (x / 4) .empty with
         | none => rw [hi] at h; cases h
         | some t =>
           rw [hi] at h; simp only [Option.some.injEq] at h; subst h
           obtain ⟨h1, h2, h3⟩ := ih hxq hi
           refine ⟨Trie4.mem_empty _ _, by simp [Trie4.mem, hm, h2], fun y hy hne => ?_⟩
           have hyq : y / 4 < 4 ^ d := by have : 4 ^ (d + 1) = 4 ^ d * 4 := Nat.pow_succ _ _; omega
           have hym : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
           rcases hym with hmy | hmy | hmy | hmy <;>
             (simp [Trie4.mem, hmy, Trie4.mem_empty]; try rw [h3 (y / 4) hyq (by omega), Trie4.mem_empty]))
    | node c0 c1 c2 c3 =>
      rcases hmod with hm | hm | hm | hm <;>
        (simp only [Trie4.insert, hm] at h
         cases hi : Trie4.insert d (x / 4) _ with
         | none => rw [hi] at h; cases h
         | some t =>
           rw [hi] at h; simp only [Option.some.injEq] at h; subst h
           obtain ⟨h1, h2, h3⟩ := ih hxq hi
           refine ⟨by simp [Trie4.mem, hm, h1], by simp [Trie4.mem, hm, h2], fun y hy hne => ?_⟩
           have hyq : y / 4 < 4 ^ d := by have : 4 ^ (d + 1) = 4 ^ d * 4 := Nat.pow_succ _ _; omega
           have hym : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
           rcases hym with hmy | hmy | hmy | hmy <;>
             (simp [Trie4.mem, hmy]; try exact h3 (y / 4) hyq (by omega)))

def Trie4.insertList (d : Nat) : List Nat → Trie4 → Option Trie4
  | [], tr => some tr
  | x :: xs, tr => match Trie4.insert d x tr with | some tr' => Trie4.insertList d xs tr' | none => none

theorem Trie4.insertList_sound {d : Nat} {xs : List Nat} {tr tr' : Trie4}
    (hbd : ∀ x ∈ xs, x < 4 ^ d)
    (h : Trie4.insertList d xs tr = some tr') :
    xs.Nodup ∧ (∀ x ∈ xs, Trie4.mem d x tr = false) ∧
    (∀ y < 4 ^ d, Trie4.mem d y tr' = (Trie4.mem d y tr || xs.contains y)) := by
  induction xs generalizing tr with
  | nil =>
    simp only [Trie4.insertList, Option.some.injEq] at h; subst h
    refine ⟨List.nodup_nil, (fun x hx => by cases hx), (fun y _ => by simp)⟩
  | cons x rest ih =>
    simp only [Trie4.insertList] at h
    cases hi : Trie4.insert d x tr with
    | none => rw [hi] at h; cases h
    | some t1 =>
      rw [hi] at h
      have hx : x < 4 ^ d := hbd x (List.mem_cons_self ..)
      obtain ⟨hm0, hm1, hoth⟩ := Trie4.insert_sound hx hi
      obtain ⟨hnd, hrest0, hres⟩ := ih (fun y hy => hbd y (List.mem_cons_of_mem _ hy)) h
      refine ⟨List.nodup_cons.mpr ⟨(fun hmem => by have := hrest0 x hmem; rw [hm1] at this; cases this), hnd⟩,
              ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hyr
        · exact hm0
        · have hyx : y ≠ x := fun heq => by subst heq; have := hrest0 y hyr; rw [hm1] at this; cases this
          have := hrest0 y hyr; rw [hoth y (hbd y hy) hyx] at this; exact this
      · intro y hy
        rw [hres y hy]
        by_cases hyx : y = x
        · subst hyx; simp [hm1]
        · rw [hoth y hy hyx]
          simp only [List.contains_cons, beq_false_of_ne hyx, Bool.false_or]

/-! ### 6. Bitwise arithmetic helpers + `evalDiv4` & `evalWL` soundness -/

private theorem bitsOf_w32_of_nat {n : Nat} (hn : n < 4096) : bitsOf .w32 (n : ℤ) = n := by
  unfold bitsOf Width.bits; dsimp only
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

private theorem toSigned_w32_of_nat {n : Nat} (hn : n < 4096) : toSigned .w32 (n : ℤ) = (n : ℤ) := by
  unfold toSigned Width.bits; dsimp only
  split_ifs <;> omega

private theorem ity_read_w32_of_nat (bs : Basic) {n : Nat} (hn : n < 4096) :
    ITy.read ⟨bs, .w32⟩ (n : ℤ) = (n : ℤ) := by
  cases bs <;> simp [ITy.read, toSigned_w32_of_nat hn]

private theorem nat_land_31 (n : Nat) : (n &&& 31) = n % 32 := by
  have : (31 : Nat) = 2 ^ 5 - 1 := rfl; rw [this, Nat.and_two_pow_sub_one_eq_mod]

private theorem nat_land_3 (n : Nat) : (n &&& 3) = n % 4 := by
  have : (3 : Nat) = 2 ^ 2 - 1 := rfl; rw [this, Nat.and_two_pow_sub_one_eq_mod]

private theorem eval_and31_w32 (ty : ITy) (hw : ty.width = .w32) (n : Nat) (hn : n < 4096) :
    (Fn2.ibin .and ty).eval (n : ℤ) 31 = some ((n % 32 : Nat) : ℤ) := by
  rcases ty with ⟨bs, w⟩; dsimp only at hw; subst hw
  have hrn := ity_read_w32_of_nat bs hn
  have hr31 : ITy.read ⟨bs, .w32⟩ 31 = 31 := ity_read_w32_of_nat bs (n := 31) (by omega)
  have hbn := bitsOf_w32_of_nat hn
  have hb31 : bitsOf .w32 31 = 31 := bitsOf_w32_of_nat (n := 31) (by omega)
  simp only [Fn2.eval, IBin.eval, hrn, hr31, hbn, hb31, nat_land_31, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem eval_and3_w32 (ty : ITy) (hw : ty.width = .w32) (n : Nat) (hn : n < 4096) :
    (Fn2.ibin .and ty).eval (n : ℤ) 3 = some ((n % 4 : Nat) : ℤ) := by
  rcases ty with ⟨bs, w⟩; dsimp only at hw; subst hw
  have hrn := ity_read_w32_of_nat bs hn
  have hr3 : ITy.read ⟨bs, .w32⟩ 3 = 3 := ity_read_w32_of_nat bs (n := 3) (by omega)
  have hbn := bitsOf_w32_of_nat hn
  have hb3 : bitsOf .w32 3 = 3 := bitsOf_w32_of_nat (n := 3) (by omega)
  simp only [Fn2.eval, IBin.eval, hrn, hr3, hbn, hb3, nat_land_3, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem eval_shr_w32 (ty : ITy) (hw : ty.width = .w32) (n k : Nat) (hn : n < 4096) (hk : k < 32) :
    (Fn2.shr ty).eval (n : ℤ) (k : ℤ) = some ((n / 2 ^ k : Nat) : ℤ) := by
  rcases ty with ⟨bs, w⟩; dsimp only at hw; subst hw
  have hrn := ity_read_w32_of_nat bs hn
  have hdiv : n / 2 ^ k < 4096 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn
  have hmod : ((n / 2 ^ k : Nat) : ℤ) % (2 ^ 32 : ℤ) = ((n / 2 ^ k : Nat) : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  have hmin : min k 32 = k := Nat.min_eq_left (by omega)
  simp only [Fn2.eval, Width.bits, Int.toNat_natCast, hmin, hrn, Option.some.injEq]
  rw [show (2 : ℤ) ^ k = ((2 ^ k : Nat) : ℤ) by simp, ← Int.natCast_ediv, hmod]

private theorem eval_add_w32 (ty : ITy) (hw : ty.width = .w32) (a b : Nat) (ha : a < 4096) (hb : b < 4096) :
    (Fn2.ibin .add ty).eval (a : ℤ) (b : ℤ) = some ((a + b : Nat) : ℤ) := by
  rcases ty with ⟨bs, w⟩; dsimp only at hw; subst hw
  simp only [Fn2.eval, IBin.eval, ity_read_w32_of_nat bs ha, ity_read_w32_of_nat bs hb, Width.bits, Option.map_some, Option.some.injEq]
  rw [← Int.natCast_add]; exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem eval_sub_w32 (ty : ITy) (hw : ty.width = .w32) (a b : Nat) (hba : b ≤ a) (ha : a < 4096) :
    (Fn2.ibin .sub ty).eval (a : ℤ) (b : ℤ) = some ((a - b : Nat) : ℤ) := by
  rcases ty with ⟨bs, w⟩; dsimp only at hw; subst hw
  simp only [Fn2.eval, IBin.eval, ity_read_w32_of_nat bs ha, ity_read_w32_of_nat bs (by omega : b < 4096), Width.bits, Option.map_some, Option.some.injEq]
  have heq : (a : ℤ) - (b : ℤ) = ((a - b : Nat) : ℤ) := by omega
  rw [heq]; exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem eval_add_neg128_w32 (ty : ITy) (hw : ty.width = .w32) (a : Nat) (h128 : 128 ≤ a) (ha : a < 4096) :
    (Fn2.ibin .add ty).eval (a : ℤ) 4294967168 = some ((a - 128 : Nat) : ℤ) := by
  rcases ty with ⟨bs, w⟩; dsimp only at hw; subst hw
  have hra := ity_read_w32_of_nat bs ha
  have htsa := toSigned_w32_of_nat ha
  have htsN : toSigned .w32 4294967168 = -128 := by decide
  cases bs <;>
    (simp only [Fn2.eval, IBin.eval, hra, ITy.read, htsa, htsN, Width.bits, Option.map_some, Option.some.injEq, reduceCtorEq, ↓reduceIte]
     omega)

inductive D4Val where
  | exact (z : ℤ) | tidRange (w : Nat) | tidMod32 (w8 : Nat)

def D4Val.Sat (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (r : Nat) (e : SymTerm) : D4Val → Prop
  | .exact z => evalIntExt dSum.carriedFolds true env M₀ e = some z
  | .tidRange w => w < 1024 ∧ evalIntExt dSum.carriedFolds true env M₀ e = some ((4 * w + r : Nat) : ℤ)
  | .tidMod32 w8 => w8 < 8 ∧ evalIntExt dSum.carriedFolds true env M₀ e = some ((4 * w8 + r : Nat) : ℤ)

def evalDiv4 (atoms : List (SymTerm × ℤ)) (w : Nat) : SymTerm → Option D4Val
  | .const z => some (.exact z)
  | .var .tid => if w < 512 then some (.tidRange w) else none
  | .var v => (atoms.find? (fun p => symTermEq (.var v) p.1)).map fun p => .exact p.2
  | .unknown => none
  | .app1 f a =>
    match atoms.find? (fun p => symTermEq (.app1 f a) p.1) with
    | some (_, z) => some (.exact z)
    | none =>
      if f.isData then none
      else match evalDiv4 atoms w a with
        | some (.exact za) => (f.eval za).map .exact
        | _ => none
  | .app2 f a b =>
    match atoms.find? (fun p => symTermEq (.app2 f a b) p.1) with
    | some (_, z) => some (.exact z)
    | none =>
      if !fn2IsPure f then none
      else match evalDiv4 atoms w a, evalDiv4 atoms w b with
        | some (.exact za), some (.exact zb) => (f.eval za zb).map .exact
        | some (.tidRange w'), some (.exact zb) =>
          if zb == 31 then match f with | .ibin .and { width := .w32, .. } => some (.tidMod32 (w' % 8)) | _ => none
          else if zb == 2 then match f with | .shr { width := .w32, .. } => some (.exact (w' : ℤ)) | _ => none
          else if zb == 5 then match f with | .shr { width := .w32, .. } => some (.exact ((w' / 8 : Nat) : ℤ)) | _ => none
          else if zb == 128 then match f with
            | .ibin .add { width := .w32, .. } => if w' + 32 < 1024 then some (.tidRange (w' + 32)) else none
            | .ibin .sub { width := .w32, .. } => if 32 ≤ w' then some (.tidRange (w' - 32)) else none
            | _ => none
          else if zb == 4294967168 then match f with
            | .ibin .add { width := .w32, .. } => if 32 ≤ w' then some (.tidRange (w' - 32)) else none
            | _ => none
          else none
        | some (.tidMod32 w8), some (.exact zb) =>
          if zb == 2 then match f with | .shr { width := .w32, .. } => some (.exact (w8 : ℤ)) | _ => none
          else none
        | _, _ => none
  | .app3 f a b c =>
    match atoms.find? (fun p => symTermEq (.app3 f a b c) p.1) with
    | some (_, z) => some (.exact z)
    | none =>
      if fn3IsSelp f then
        match evalDiv4 atoms w a with
        | some (.exact za) => if za == 1 then evalDiv4 atoms w b else evalDiv4 atoms w c
        | _ => none
      else if !fn3IsPure f then none
      else match evalDiv4 atoms w a, evalDiv4 atoms w b, evalDiv4 atoms w c with
        | some (.exact za), some (.exact zb), some (.exact zc) => (f.eval za zb zc).map .exact
        | _, _, _ => none

theorem evalDiv4_sound {atoms : List (SymTerm × ℤ)} {w r : Nat}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    (hat : ∀ p ∈ atoms, evalIntExt dSum.carriedFolds true env M₀ p.1 = some p.2)
    (hr : r < 4) (htid : env .tid = some (.int ((4 * w + r : Nat) : ℤ)))
    {e : SymTerm} {v : D4Val}
    (h : evalDiv4 atoms w e = some v) :
    v.Sat env M₀ r e := by
  induction e generalizing v with
  | const c => simp only [evalDiv4, Option.some.injEq] at h; subst h; rw [D4Val.Sat, evalIntExt_iff_evalValWith]; rfl
  | var x =>
    cases x with
    | tid =>
      simp only [evalDiv4] at h
      split_ifs at h with hw
      simp only [Option.some.injEq] at h; subst h
      exact ⟨by omega, evalIntExt_iff_evalValWith.mpr htid⟩
    | _ =>
      simp only [evalDiv4] at h
      cases hf : atoms.find? (fun p => symTermEq (.var _) p.1) with
      | none => rw [hf] at h; cases h
      | some p => rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; exact find?_atoms_sound hat hf
  | unknown => cases h
  | app1 f a iha =>
    simp only [evalDiv4] at h
    cases hf : atoms.find? (fun p => symTermEq (.app1 f a) p.1) with
    | some p => rw [hf] at h; simp only [Option.some.injEq] at h; subst h; exact find?_atoms_sound hat hf
    | none =>
      rw [hf] at h; dsimp only at h
      cases hd : f.isData with
      | true => rw [hd] at h; simp at h
      | false =>
        rw [hd] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases ha : evalDiv4 atoms w a with
        | none => rw [ha] at h; cases h
        | some va =>
          rw [ha] at h
          cases va with
          | exact za =>
            dsimp only at h
            cases hfz : f.eval za with
            | none => rw [hfz] at h; cases h
            | some z =>
              rw [hfz] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
              rw [D4Val.Sat, evalIntExt_iff_evalValWith]
              simp only [evalValWith, Option.bind_eq_bind, evalIntExt_iff_evalValWith.mp (iha ha),
                Option.bind_some, fn1_evalVal_of_not_isData f hd, hfz, Option.map_some]
          | tidRange _ => cases h
          | tidMod32 _ => cases h
  | app2 f a b iha ihb =>
    simp only [evalDiv4] at h
    cases hf : atoms.find? (fun p => symTermEq (.app2 f a b) p.1) with
    | some p => rw [hf] at h; simp only [Option.some.injEq] at h; subst h; exact find?_atoms_sound hat hf
    | none =>
      rw [hf] at h; dsimp only at h
      cases hp : fn2IsPure f with
      | false => rw [hp] at h; simp at h
      | true =>
        rw [hp] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases ha : evalDiv4 atoms w a with
        | none => rw [ha] at h; cases h
        | some va =>
          cases hb : evalDiv4 atoms w b with
          | none => rw [ha, hb] at h; cases va <;> simp at h
          | some vb =>
            rw [ha, hb] at h
            have hsa := iha ha; have hsb := ihb hb
            cases va with
            | exact za =>
              cases vb with
              | exact zb =>
                dsimp only at h
                cases hfz : f.eval za zb with
                | none => rw [hfz] at h; cases h
                | some z =>
                  rw [hfz] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                  exact evalIntExt_app2_pure hp hsa hsb hfz
              | tidRange _ => cases h
              | tidMod32 _ => cases h
            | tidRange w' =>
              obtain ⟨hw', hea⟩ := hsa
              cases vb with
              | exact zb =>
                dsimp only at h
                by_cases h31 : zb = 31
                · subst h31; simp only [beq_self_eq_true, ↓reduceIte] at h
                  cases f with
                  | ibin op ty =>
                    cases op with
                    | and =>
                      rcases ty with ⟨bs, wd⟩; cases wd with
                      | w32 =>
                        simp only [Option.some.injEq] at h; subst h
                        refine ⟨Nat.mod_lt _ (by omega), evalIntExt_app2_pure hp hea hsb ?_⟩
                        have heq := eval_and31_w32 ⟨bs, .w32⟩ rfl (4 * w' + r) (by omega)
                        have hm : (4 * w' + r) % 32 = 4 * (w' % 8) + r := by omega
                        simpa [hm] using heq
                      | _ => cases h
                    | _ => cases h
                  | _ => cases h
                · simp only [beq_false_of_ne h31, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases h2 : zb = 2
                  · subst h2; simp only [beq_self_eq_true, ↓reduceIte] at h
                    cases f with
                    | shr ty =>
                      rcases ty with ⟨bs, wd⟩; cases wd with
                      | w32 =>
                        simp only [Option.some.injEq] at h; subst h
                        refine evalIntExt_app2_pure hp hea hsb ?_
                        have heq := eval_shr_w32 ⟨bs, .w32⟩ rfl (4 * w' + r) 2 (by omega) (by omega)
                        have hd : (4 * w' + r) / 4 = w' := by omega
                        simpa [hd] using heq
                      | _ => cases h
                    | _ => cases h
                  · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases h5 : zb = 5
                    · subst h5; simp only [beq_self_eq_true, ↓reduceIte] at h
                      cases f with
                      | shr ty =>
                        rcases ty with ⟨bs, wd⟩; cases wd with
                        | w32 =>
                          simp only [Option.some.injEq] at h; subst h
                          refine evalIntExt_app2_pure hp hea hsb ?_
                          have heq := eval_shr_w32 ⟨bs, .w32⟩ rfl (4 * w' + r) 5 (by omega) (by omega)
                          have hd : (4 * w' + r) / 32 = w' / 8 := by omega
                          simpa [hd] using heq
                        | _ => cases h
                      | _ => cases h
                    · simp only [beq_false_of_ne h5, Bool.false_eq_true, ↓reduceIte] at h
                      by_cases h128 : zb = 128
                      · subst h128; simp only [beq_self_eq_true, ↓reduceIte] at h
                        cases f with
                        | ibin op ty =>
                          cases op with
                          | add =>
                            rcases ty with ⟨bs, wd⟩; cases wd <;> try cases h
                            dsimp only at h
                            split_ifs at h with hcap
                            simp only [Option.some.injEq] at h; subst h
                            refine ⟨hcap, evalIntExt_app2_pure hp hea hsb ?_⟩
                            have heq := eval_add_w32 ⟨bs, .w32⟩ rfl (4 * w' + r) 128 (by omega) (by omega)
                            have ha' : 4 * w' + r + 128 = 4 * (w' + 32) + r := by omega
                            simpa [ha'] using heq
                          | sub =>
                            rcases ty with ⟨bs, wd⟩; cases wd <;> try cases h
                            dsimp only at h
                            split_ifs at h with hge
                            simp only [Option.some.injEq] at h; subst h
                            refine ⟨by omega, evalIntExt_app2_pure hp hea hsb ?_⟩
                            have heq := eval_sub_w32 ⟨bs, .w32⟩ rfl (4 * w' + r) 128 (by omega) (by omega)
                            have hs' : 4 * w' + r - 128 = 4 * (w' - 32) + r := by omega
                            simpa [hs'] using heq
                          | _ => cases h
                        | _ => cases h
                      · simp only [beq_false_of_ne h128, Bool.false_eq_true, ↓reduceIte] at h
                        by_cases hN : zb = 4294967168
                        · subst hN; simp only [beq_self_eq_true, ↓reduceIte] at h
                          cases f with
                          | ibin op ty =>
                            cases op with
                            | add =>
                              rcases ty with ⟨bs, wd⟩; cases wd <;> try cases h
                              dsimp only at h
                              split_ifs at h with hge
                              simp only [Option.some.injEq] at h; subst h
                              refine ⟨by omega, evalIntExt_app2_pure hp hea hsb ?_⟩
                              have heq := eval_add_neg128_w32 ⟨bs, .w32⟩ rfl (4 * w' + r) (by omega) (by omega)
                              have hs' : 4 * w' + r - 128 = 4 * (w' - 32) + r := by omega
                              simpa [hs'] using heq
                            | _ => cases h
                          | _ => cases h
                        · simp only [beq_false_of_ne hN, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | tidRange _ => cases h
              | tidMod32 _ => cases h
            | tidMod32 w8 =>
              obtain ⟨hw8, hea⟩ := hsa
              cases vb with
              | exact zb =>
                dsimp only at h
                by_cases h2 : zb = 2
                · subst h2; simp only [beq_self_eq_true, ↓reduceIte] at h
                  cases f with
                  | shr ty =>
                    rcases ty with ⟨bs, wd⟩; cases wd with
                    | w32 =>
                      simp only [Option.some.injEq] at h; subst h
                      refine evalIntExt_app2_pure hp hea hsb ?_
                      have heq := eval_shr_w32 ⟨bs, .w32⟩ rfl (4 * w8 + r) 2 (by omega) (by omega)
                      have hd : (4 * w8 + r) / 4 = w8 := by omega
                      simpa [hd] using heq
                    | _ => cases h
                  | _ => cases h
                · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | tidRange _ => cases h
              | tidMod32 _ => cases h
  | app3 f a b c iha ihb ihc =>
    simp only [evalDiv4] at h
    cases hf : atoms.find? (fun p => symTermEq (.app3 f a b c) p.1) with
    | some p => rw [hf] at h; simp only [Option.some.injEq] at h; subst h; exact find?_atoms_sound hat hf
    | none =>
      rw [hf] at h; dsimp only at h
      by_cases hs : fn3IsSelp f = true
      · simp only [hs, ↓reduceIte] at h
        have rfl_f := (fn3IsSelp_iff f).mp hs; subst rfl_f
        cases ha : evalDiv4 atoms w a with
        | none => rw [ha] at h; cases h
        | some va =>
          rw [ha] at h
          cases va with
          | exact za =>
            dsimp only at h
            have hza : evalIntExt dSum.carriedFolds true env M₀ a = some za := iha ha
            by_cases h1 : za = 1
            · subst h1; simp only [beq_self_eq_true, ↓reduceIte] at h
              have hsb := ihb h
              have heval : evalIntExt dSum.carriedFolds true env M₀ (.app3 .selp a b c) = evalIntExt dSum.carriedFolds true env M₀ b := by
                unfold evalIntExt evalValExt; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, evalValWith, Option.bind_eq_bind, evalIntExt_iff_evalValWith.mp hza, Option.bind_some, ↓reduceIte]
              cases v <;> simpa [D4Val.Sat, heval] using hsb
            · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at h
              have hsc := ihc h
              have heval : evalIntExt dSum.carriedFolds true env M₀ (.app3 .selp a b c) = evalIntExt dSum.carriedFolds true env M₀ c := by
                unfold evalIntExt evalValExt; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, evalValWith, Option.bind_eq_bind, evalIntExt_iff_evalValWith.mp hza, Option.bind_some, Val.int.injEq, h1, ↓reduceIte]
              cases v <;> simpa [D4Val.Sat, heval] using hsc
          | tidRange _ => cases h
          | tidMod32 _ => cases h
      · simp only [hs, ↓reduceIte] at h
        cases hp : fn3IsPure f with
        | false => rw [hp] at h; simp at h
        | true =>
          rw [hp] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases ha : evalDiv4 atoms w a with
          | none => rw [ha] at h; cases h
          | some va =>
            cases hb : evalDiv4 atoms w b with
            | none => rw [ha, hb] at h; cases va <;> simp at h
            | some vb =>
              cases hc : evalDiv4 atoms w c with
              | none => rw [ha, hb, hc] at h; cases va <;> cases vb <;> simp at h
              | some vc =>
                rw [ha, hb, hc] at h
                cases va <;> cases vb <;> cases vc <;> try cases h
                dsimp only at h
                cases hfz : f.eval _ _ _ with
                | none => rw [hfz] at h; cases h
                | some z =>
                  rw [hfz] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                  exact evalIntExt_app3_pure hp (iha ha) (ihb hb) (ihc hc) hfz

/-! ### 7. `evalWL` soundness (for `vRead` 8-part bounds) -/

inductive WLVal where
  | exact (z : ℤ) | tidWL (warp lane4 : Nat)

def WLVal.Sat (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (q : Nat) (e : SymTerm) : WLVal → Prop
  | .exact z => evalIntExt dSum.carriedFolds true env M₀ e = some z
  | .tidWL wp ln => wp < 4 ∧ ln < 4 ∧ evalIntExt dSum.carriedFolds true env M₀ e = some ((32 * wp + 4 * q + ln : Nat) : ℤ)

def evalWL (atoms : List (SymTerm × ℤ)) (warp lane4 : Nat) : SymTerm → Option WLVal
  | .const z => some (.exact z)
  | .var .tid => if warp < 4 && lane4 < 4 then some (.tidWL warp lane4) else none
  | .var v => (atoms.find? (fun p => symTermEq (.var v) p.1)).map fun p => .exact p.2
  | .unknown => none
  | .app1 f a =>
    match atoms.find? (fun p => symTermEq (.app1 f a) p.1) with
    | some (_, z) => some (.exact z)
    | none =>
      if f.isData then none
      else match evalWL atoms warp lane4 a with
        | some (.exact za) => (f.eval za).map .exact
        | _ => none
  | .app2 f a b =>
    match atoms.find? (fun p => symTermEq (.app2 f a b) p.1) with
    | some (_, z) => some (.exact z)
    | none =>
      if !fn2IsPure f then none
      else match evalWL atoms warp lane4 a, evalWL atoms warp lane4 b with
        | some (.exact za), some (.exact zb) => (f.eval za zb).map .exact
        | some (.tidWL wp ln), some (.exact zb) =>
          if zb == 5 then match f with | .shr { width := .w32, .. } => some (.exact (wp : ℤ)) | _ => none
          else if zb == 3 then match f with | .ibin .and { width := .w32, .. } => some (.exact (ln : ℤ)) | _ => none
          else none
        | _, _ => none
  | .app3 f a b c =>
    match atoms.find? (fun p => symTermEq (.app3 f a b c) p.1) with
    | some (_, z) => some (.exact z)
    | none =>
      if fn3IsSelp f then
        match evalWL atoms warp lane4 a with
        | some (.exact za) => if za == 1 then evalWL atoms warp lane4 b else evalWL atoms warp lane4 c
        | _ => none
      else if !fn3IsPure f then none
      else match evalWL atoms warp lane4 a, evalWL atoms warp lane4 b, evalWL atoms warp lane4 c with
        | some (.exact za), some (.exact zb), some (.exact zc) => (f.eval za zb zc).map .exact
        | _, _, _ => none

theorem evalWL_sound {atoms : List (SymTerm × ℤ)} {warp lane4 q : Nat}
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    (hat : ∀ p ∈ atoms, evalIntExt dSum.carriedFolds true env M₀ p.1 = some p.2)
    (hq : q < 8) (htid : env .tid = some (.int ((32 * warp + 4 * q + lane4 : Nat) : ℤ)))
    {e : SymTerm} {v : WLVal}
    (h : evalWL atoms warp lane4 e = some v) :
    v.Sat env M₀ q e := by
  induction e generalizing v with
  | const c => simp only [evalWL, Option.some.injEq] at h; subst h; rw [WLVal.Sat, evalIntExt_iff_evalValWith]; rfl
  | var x =>
    cases x with
    | tid =>
      simp only [evalWL] at h
      split_ifs at h with hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [Option.some.injEq] at h; subst h
      exact ⟨hw.1, hw.2, evalIntExt_iff_evalValWith.mpr htid⟩
    | _ =>
      simp only [evalWL] at h
      cases hf : atoms.find? (fun p => symTermEq (.var _) p.1) with
      | none => rw [hf] at h; cases h
      | some p => rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; exact find?_atoms_sound hat hf
  | unknown => cases h
  | app1 f a iha =>
    simp only [evalWL] at h
    cases hf : atoms.find? (fun p => symTermEq (.app1 f a) p.1) with
    | some p => rw [hf] at h; simp only [Option.some.injEq] at h; subst h; exact find?_atoms_sound hat hf
    | none =>
      rw [hf] at h; dsimp only at h
      cases hd : f.isData with
      | true => rw [hd] at h; simp at h
      | false =>
        rw [hd] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases ha : evalWL atoms warp lane4 a with
        | none => rw [ha] at h; cases h
        | some va =>
          rw [ha] at h
          cases va with
          | exact za =>
            dsimp only at h
            cases hfz : f.eval za with
            | none => rw [hfz] at h; cases h
            | some z =>
              rw [hfz] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
              rw [WLVal.Sat, evalIntExt_iff_evalValWith]
              simp only [evalValWith, Option.bind_eq_bind, evalIntExt_iff_evalValWith.mp (iha ha),
                Option.bind_some, fn1_evalVal_of_not_isData f hd, hfz, Option.map_some]
          | tidWL _ _ => cases h
  | app2 f a b iha ihb =>
    simp only [evalWL] at h
    cases hf : atoms.find? (fun p => symTermEq (.app2 f a b) p.1) with
    | some p => rw [hf] at h; simp only [Option.some.injEq] at h; subst h; exact find?_atoms_sound hat hf
    | none =>
      rw [hf] at h; dsimp only at h
      cases hp : fn2IsPure f with
      | false => rw [hp] at h; simp at h
      | true =>
        rw [hp] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases ha : evalWL atoms warp lane4 a with
        | none => rw [ha] at h; cases h
        | some va =>
          cases hb : evalWL atoms warp lane4 b with
          | none => rw [ha, hb] at h; cases va <;> simp at h
          | some vb =>
            rw [ha, hb] at h
            have hsa := iha ha; have hsb := ihb hb
            cases va with
            | exact za =>
              cases vb with
              | exact zb =>
                dsimp only at h
                cases hfz : f.eval za zb with
                | none => rw [hfz] at h; cases h
                | some z =>
                  rw [hfz] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                  exact evalIntExt_app2_pure hp hsa hsb hfz
              | tidWL _ _ => cases h
            | tidWL wp ln =>
              obtain ⟨hwp, hln, hea⟩ := hsa
              cases vb with
              | exact zb =>
                dsimp only at h
                by_cases h5 : zb = 5
                · subst h5; simp only [beq_self_eq_true, ↓reduceIte] at h
                  cases f with
                  | shr ty =>
                    rcases ty with ⟨bs, wd⟩; cases wd with
                    | w32 =>
                      simp only [Option.some.injEq] at h; subst h
                      refine evalIntExt_app2_pure hp hea hsb ?_
                      have heq := eval_shr_w32 ⟨bs, .w32⟩ rfl (32 * wp + 4 * q + ln) 5 (by omega) (by omega)
                      have hd : (32 * wp + 4 * q + ln) / 32 = wp := by omega
                      simpa [hd] using heq
                    | _ => cases h
                  | _ => cases h
                · simp only [beq_false_of_ne h5, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases h3 : zb = 3
                  · subst h3; simp only [beq_self_eq_true, ↓reduceIte] at h
                    cases f with
                    | ibin op ty =>
                      cases op with
                      | and =>
                        rcases ty with ⟨bs, wd⟩; cases wd with
                        | w32 =>
                          simp only [Option.some.injEq] at h; subst h
                          refine evalIntExt_app2_pure hp hea hsb ?_
                          have heq := eval_and3_w32 ⟨bs, .w32⟩ rfl (32 * wp + 4 * q + ln) (by omega)
                          have hm : (32 * wp + 4 * q + ln) % 4 = ln := by omega
                          simpa [hm] using heq
                        | _ => cases h
                      | _ => cases h
                    | _ => cases h
                  · simp only [beq_false_of_ne h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | tidWL _ _ => cases h
  | app3 f a b c iha ihb ihc =>
    simp only [evalWL] at h
    cases hf : atoms.find? (fun p => symTermEq (.app3 f a b c) p.1) with
    | some p => rw [hf] at h; simp only [Option.some.injEq] at h; subst h; exact find?_atoms_sound hat hf
    | none =>
      rw [hf] at h; dsimp only at h
      by_cases hs : fn3IsSelp f = true
      · simp only [hs, ↓reduceIte] at h
        have rfl_f := (fn3IsSelp_iff f).mp hs; subst rfl_f
        cases ha : evalWL atoms warp lane4 a with
        | none => rw [ha] at h; cases h
        | some va =>
          rw [ha] at h
          cases va with
          | exact za =>
            dsimp only at h
            have hza : evalIntExt dSum.carriedFolds true env M₀ a = some za := iha ha
            by_cases h1 : za = 1
            · subst h1; simp only [beq_self_eq_true, ↓reduceIte] at h
              have hsb := ihb h
              have heval : evalIntExt dSum.carriedFolds true env M₀ (.app3 .selp a b c) = evalIntExt dSum.carriedFolds true env M₀ b := by
                unfold evalIntExt evalValExt; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, evalValWith, Option.bind_eq_bind, evalIntExt_iff_evalValWith.mp hza, Option.bind_some, ↓reduceIte]
              cases v <;> simpa [WLVal.Sat, heval] using hsb
            · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at h
              have hsc := ihc h
              have heval : evalIntExt dSum.carriedFolds true env M₀ (.app3 .selp a b c) = evalIntExt dSum.carriedFolds true env M₀ c := by
                unfold evalIntExt evalValExt; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, evalValWith, Option.bind_eq_bind, evalIntExt_iff_evalValWith.mp hza, Option.bind_some, Val.int.injEq, h1, ↓reduceIte]
              cases v <;> simpa [WLVal.Sat, heval] using hsc
          | tidWL _ _ => cases h
      · simp only [hs, ↓reduceIte] at h
        cases hp : fn3IsPure f with
        | false => rw [hp] at h; simp at h
        | true =>
          rw [hp] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases ha : evalWL atoms warp lane4 a with
          | none => rw [ha] at h; cases h
          | some va =>
            cases hb : evalWL atoms warp lane4 b with
            | none => rw [ha, hb] at h; cases va <;> simp at h
            | some vb =>
              cases hc : evalWL atoms warp lane4 c with
              | none => rw [ha, hb, hc] at h; cases va <;> cases vb <;> simp at h
              | some vc =>
                rw [ha, hb, hc] at h
                cases va <;> cases vb <;> cases vc <;> try cases h
                dsimp only at h
                cases hfz : f.eval _ _ _ with
                | none => rw [hfz] at h; cases h
                | some z =>
                  rw [hfz] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                  exact evalIntExt_app3_pure hp (iha ha) (ihb hb) (ihc hc) hfz

/-! ### 8. `extractBases4`, `extractBases8V`, `checkChunks`, `checkBounds8V` soundness -/

def partEqTerm (p : Nat) : SymTerm :=
  .app2 (.setp .eq { basic := .s, width := .w64 }) (.var .accessPart) (.const (p : ℤ))

def offEvenTerm : SymTerm :=
  .app2 (.shl { basic := .u, width := .w32 })
    (.app2 (.shl { basic := .u, width := .w32 })
      (.app2 (.ibin .and { basic := .u, width := .w32 }) (.var .tid) (.const 3))
      (.const 1))
    (.const 1)

def offOddTerm : SymTerm :=
  .app2 (.shl { basic := .u, width := .w32 })
    (.app2 (.ibin .add { basic := .u, width := .w32 })
      (.app2 (.shl { basic := .u, width := .w32 })
        (.app2 (.ibin .and { basic := .u, width := .w32 }) (.var .tid) (.const 3))
        (.const 1))
      (.const 1))
    (.const 1)

def offVReadTerm : SymTerm :=
  .app2 (.shl { basic := .u, width := .w32 })
    (.app2 (.shr { basic := .u, width := .w32 })
      (.app2 (.ibin .and { basic := .u, width := .w32 }) (.var .tid) (.const 31))
      (.const 2))
    (.const 1)

def matchAddOff (off : SymTerm) : SymTerm → Option SymTerm
  | .app2 (.ibin .add { basic := .u, width := .w32 }) b o => if symTermEq o off then some b else none
  | _ => none

def extractBases4 (t : SymTerm) : Option (List SymTerm) :=
  match t with
  | .app3 .selp c0 e0 (.app3 .selp c1 e1 (.app3 .selp c2 e2 (.app3 .selp c3 e3
      (.app3 .selp c4 e4 (.app3 .selp c5 e5 (.app3 .selp c6 e6 e7)))))) =>
    if symTermEq c0 (partEqTerm 0) && symTermEq c1 (partEqTerm 1) &&
       symTermEq c2 (partEqTerm 2) && symTermEq c3 (partEqTerm 3) &&
       symTermEq c4 (partEqTerm 4) && symTermEq c5 (partEqTerm 5) &&
       symTermEq c6 (partEqTerm 6) then
      match matchAddOff offEvenTerm e0, matchAddOff offOddTerm e1,
            matchAddOff offEvenTerm e2, matchAddOff offOddTerm e3,
            matchAddOff offEvenTerm e4, matchAddOff offOddTerm e5,
            matchAddOff offEvenTerm e6, matchAddOff offOddTerm e7 with
      | some b0, some b0', some b1, some b1', some b2, some b2', some b3, some b3' =>
        if symTermEq b0 b0' && symTermEq b1 b1' && symTermEq b2 b2' && symTermEq b3 b3' then
          some [b0, b1, b2, b3]
        else none
      | _, _, _, _, _, _, _, _ => none
    else none
  | _ => none

def extractBases8V (t : SymTerm) : Option (List SymTerm) :=
  match t with
  | .app3 .selp c0 e0 (.app3 .selp c1 e1 (.app3 .selp c2 e2 (.app3 .selp c3 e3
      (.app3 .selp c4 e4 (.app3 .selp c5 e5 (.app3 .selp c6 e6 e7)))))) =>
    if symTermEq c0 (partEqTerm 0) && symTermEq c1 (partEqTerm 1) &&
       symTermEq c2 (partEqTerm 2) && symTermEq c3 (partEqTerm 3) &&
       symTermEq c4 (partEqTerm 4) && symTermEq c5 (partEqTerm 5) &&
       symTermEq c6 (partEqTerm 6) then
      match matchAddOff offVReadTerm e0, matchAddOff offVReadTerm e1,
            matchAddOff offVReadTerm e2, matchAddOff offVReadTerm e3,
            matchAddOff offVReadTerm e4, matchAddOff offVReadTerm e5,
            matchAddOff offVReadTerm e6, matchAddOff offVReadTerm e7 with
      | some b0, some b1, some b2, some b3, some b4, some b5, some b6, some b7 =>
        some [b0, b1, b2, b3, b4, b5, b6, b7]
      | _, _, _, _, _, _, _, _ => none
    else none
  | _ => none

private theorem evalIntExt_var {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {v : Var} {z : ℤ}
    (h : env v = some (.int z)) :
    evalIntExt dSum.carriedFolds true env M₀ (.var v) = some z := by
  simp [evalIntExt, evalValExt, evalValWith, h]

theorem eval_partEq_direct {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {p q : Nat}
    (hp : p < 8) (hq : q < 8) (hpart : env .accessPart = some (.int (p : ℤ))) :
    evalIntExt dSum.carriedFolds true env M₀ (partEqTerm q) = some (if p = q then 1 else 0) := by
  apply evalIntExt_app2_pure (by decide) (evalIntExt_var hpart) (evalIntExt_const _)
  interval_cases p <;> interval_cases q <;> decide

theorem eval_offEven_direct {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : Nat}
    (ht : t < 384) (htid : env .tid = some (.int (t : ℤ))) :
    evalIntExt dSum.carriedFolds true env M₀ offEvenTerm = some ((4 * (t % 4) : Nat) : ℤ) := by
  have h1 := eval_and3_w32 { basic := .u, width := .w32 } rfl t (by omega)
  have he1 : evalIntExt dSum.carriedFolds true env M₀ (.app2 (.ibin .and { basic := .u, width := .w32 }) (.var .tid) (.const 3)) = some ((t % 4 : Nat) : ℤ) :=
    evalIntExt_app2_pure (by decide) (evalIntExt_var htid) (evalIntExt_const 3) h1
  have hr : t % 4 < 4 := Nat.mod_lt _ (by omega)
  have h2 : (Fn2.shl { basic := .u, width := .w32 }).eval ((t % 4 : Nat) : ℤ) 1 = some ((2 * (t % 4) : Nat) : ℤ) := by
    generalize t % 4 = r at hr; interval_cases r <;> decide
  have he2 := evalIntExt_app2_pure (by decide) he1 (evalIntExt_const 1) h2
  have h3 : (Fn2.shl { basic := .u, width := .w32 }).eval ((2 * (t % 4) : Nat) : ℤ) 1 = some ((4 * (t % 4) : Nat) : ℤ) := by
    generalize t % 4 = r at hr; interval_cases r <;> decide
  exact evalIntExt_app2_pure (by decide) he2 (evalIntExt_const 1) h3

theorem eval_offOdd_direct {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : Nat}
    (ht : t < 384) (htid : env .tid = some (.int (t : ℤ))) :
    evalIntExt dSum.carriedFolds true env M₀ offOddTerm = some ((4 * (t % 4) + 2 : Nat) : ℤ) := by
  have h1 := eval_and3_w32 { basic := .u, width := .w32 } rfl t (by omega)
  have he1 : evalIntExt dSum.carriedFolds true env M₀ (.app2 (.ibin .and { basic := .u, width := .w32 }) (.var .tid) (.const 3)) = some ((t % 4 : Nat) : ℤ) :=
    evalIntExt_app2_pure (by decide) (evalIntExt_var htid) (evalIntExt_const 3) h1
  have hr : t % 4 < 4 := Nat.mod_lt _ (by omega)
  have h2 : (Fn2.shl { basic := .u, width := .w32 }).eval ((t % 4 : Nat) : ℤ) 1 = some ((2 * (t % 4) : Nat) : ℤ) := by
    generalize t % 4 = r at hr; interval_cases r <;> decide
  have he2 := evalIntExt_app2_pure (by decide) he1 (evalIntExt_const 1) h2
  have h3 : (Fn2.ibin .add { basic := .u, width := .w32 }).eval ((2 * (t % 4) : Nat) : ℤ) 1 = some ((2 * (t % 4) + 1 : Nat) : ℤ) := by
    generalize t % 4 = r at hr; interval_cases r <;> decide
  have he3 := evalIntExt_app2_pure (by decide) he2 (evalIntExt_const 1) h3
  have h4 : (Fn2.shl { basic := .u, width := .w32 }).eval ((2 * (t % 4) + 1 : Nat) : ℤ) 1 = some ((4 * (t % 4) + 2 : Nat) : ℤ) := by
    generalize t % 4 = r at hr; interval_cases r <;> decide
  exact evalIntExt_app2_pure (by decide) he3 (evalIntExt_const 1) h4

theorem eval_offVRead_direct {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : Nat}
    (ht : t < 128) (htid : env .tid = some (.int (t : ℤ))) :
    evalIntExt dSum.carriedFolds true env M₀ offVReadTerm = some ((2 * ((t % 32) / 4) : Nat) : ℤ) := by
  have h1 := eval_and31_w32 { basic := .u, width := .w32 } rfl t (by omega)
  have he1 : evalIntExt dSum.carriedFolds true env M₀ (.app2 (.ibin .and { basic := .u, width := .w32 }) (.var .tid) (.const 31)) = some ((t % 32 : Nat) : ℤ) :=
    evalIntExt_app2_pure (by decide) (evalIntExt_var htid) (evalIntExt_const 31) h1
  have h2 : (Fn2.shr { basic := .u, width := .w32 }).eval ((t % 32 : Nat) : ℤ) 2 = some (((t % 32) / 4 : Nat) : ℤ) :=
    eval_shr_w32 { basic := .u, width := .w32 } rfl (t % 32) 2 (by omega) (by omega)
  have he2 := evalIntExt_app2_pure (by decide) he1 (evalIntExt_const 2) h2
  have hq : (t % 32) / 4 < 8 := by omega
  have h3 : (Fn2.shl { basic := .u, width := .w32 }).eval (((t % 32) / 4 : Nat) : ℤ) 1 = some ((2 * ((t % 32) / 4) : Nat) : ℤ) := by
    generalize (t % 32) / 4 = q at hq; interval_cases q <;> decide
  exact evalIntExt_app2_pure (by decide) he2 (evalIntExt_const 1) h3

theorem eval_add_u32_small {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {b o : SymTerm} {zb zo : ℤ}
    (hb : evalIntExt dSum.carriedFolds true env M₀ b = some zb)
    (ho : evalIntExt dSum.carriedFolds true env M₀ o = some zo)
    (h0b : 0 ≤ zb) (h0o : 0 ≤ zo) (hcap : zb + zo < 4294967296) :
    evalIntExt dSum.carriedFolds true env M₀ (.app2 (.ibin .add { basic := .u, width := .w32 }) b o) = some (zb + zo) := by
  apply evalIntExt_app2_pure (by decide) hb ho
  simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (by omega) hcap

private theorem matchAddOff_eq {off e b : SymTerm} (hm : matchAddOff off e = some b) :
    e = .app2 (.ibin .add { basic := .u, width := .w32 }) b off := by
  cases e with
  | app2 f x y =>
    cases f with
    | ibin op ty =>
      cases op with
      | add =>
        rcases ty with ⟨bs, wd⟩; cases bs <;> cases wd <;> simp [matchAddOff] at hm
        rcases hm with ⟨ho, rfl⟩
        rw [(symTermEq_iff y off).mp ho]
      | _ => simp [matchAddOff] at hm
    | _ => simp [matchAddOff] at hm
  | _ => simp [matchAddOff] at hm

private theorem extractBases4_spec {ad : SymTerm} {bs : List SymTerm} (hex : extractBases4 ad = some bs) :
    ∃ b0 b1 b2 b3, bs = [b0, b1, b2, b3] ∧
      ad = .app3 .selp (partEqTerm 0) (.app2 (.ibin .add { basic := .u, width := .w32 }) b0 offEvenTerm)
        (.app3 .selp (partEqTerm 1) (.app2 (.ibin .add { basic := .u, width := .w32 }) b0 offOddTerm)
          (.app3 .selp (partEqTerm 2) (.app2 (.ibin .add { basic := .u, width := .w32 }) b1 offEvenTerm)
            (.app3 .selp (partEqTerm 3) (.app2 (.ibin .add { basic := .u, width := .w32 }) b1 offOddTerm)
              (.app3 .selp (partEqTerm 4) (.app2 (.ibin .add { basic := .u, width := .w32 }) b2 offEvenTerm)
                (.app3 .selp (partEqTerm 5) (.app2 (.ibin .add { basic := .u, width := .w32 }) b2 offOddTerm)
                  (.app3 .selp (partEqTerm 6) (.app2 (.ibin .add { basic := .u, width := .w32 }) b3 offEvenTerm)
                    (.app2 (.ibin .add { basic := .u, width := .w32 }) b3 offOddTerm))))))) := by
  unfold extractBases4 at hex
  split at hex
  · rename_i c0 e0 c1 e1 c2 e2 c3 e3 c4 e4 c5 e5 c6 e6 e7
    split_ifs at hex with hc
    · simp only [Bool.and_eq_true, symTermEq_iff] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      cases hm0 : matchAddOff offEvenTerm e0 with
      | none => rw [hm0] at hex; cases hex
      | some b0 =>
        cases hm1 : matchAddOff offOddTerm e1 with
        | none => rw [hm0, hm1] at hex; cases hex
        | some b0' =>
          cases hm2 : matchAddOff offEvenTerm e2 with
          | none => rw [hm0, hm1, hm2] at hex; cases hex
          | some b1 =>
            cases hm3 : matchAddOff offOddTerm e3 with
            | none => rw [hm0, hm1, hm2, hm3] at hex; cases hex
            | some b1' =>
              cases hm4 : matchAddOff offEvenTerm e4 with
              | none => rw [hm0, hm1, hm2, hm3, hm4] at hex; cases hex
              | some b2 =>
                cases hm5 : matchAddOff offOddTerm e5 with
                | none => rw [hm0, hm1, hm2, hm3, hm4, hm5] at hex; cases hex
                | some b2' =>
                  cases hm6 : matchAddOff offEvenTerm e6 with
                  | none => rw [hm0, hm1, hm2, hm3, hm4, hm5, hm6] at hex; cases hex
                  | some b3 =>
                    cases hm7 : matchAddOff offOddTerm e7 with
                    | none => rw [hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7] at hex; cases hex
                    | some b3' =>
                      rw [hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7] at hex
                      dsimp only at hex
                      split_ifs at hex with hbeq
                      · simp only [Bool.and_eq_true, symTermEq_iff] at hbeq
                        rcases hbeq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
                        simp only [Option.some.injEq] at hex
                        refine ⟨b0, b1, b2, b3, hex.symm, ?_⟩
                        rw [matchAddOff_eq hm0, matchAddOff_eq hm1, matchAddOff_eq hm2, matchAddOff_eq hm3,
                            matchAddOff_eq hm4, matchAddOff_eq hm5, matchAddOff_eq hm6, matchAddOff_eq hm7]
  · cases hex

private theorem extractBases8V_spec {ad : SymTerm} {bs : List SymTerm} (hex : extractBases8V ad = some bs) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, bs = [b0, b1, b2, b3, b4, b5, b6, b7] ∧
      ad = .app3 .selp (partEqTerm 0) (.app2 (.ibin .add { basic := .u, width := .w32 }) b0 offVReadTerm)
        (.app3 .selp (partEqTerm 1) (.app2 (.ibin .add { basic := .u, width := .w32 }) b1 offVReadTerm)
          (.app3 .selp (partEqTerm 2) (.app2 (.ibin .add { basic := .u, width := .w32 }) b2 offVReadTerm)
            (.app3 .selp (partEqTerm 3) (.app2 (.ibin .add { basic := .u, width := .w32 }) b3 offVReadTerm)
              (.app3 .selp (partEqTerm 4) (.app2 (.ibin .add { basic := .u, width := .w32 }) b4 offVReadTerm)
                (.app3 .selp (partEqTerm 5) (.app2 (.ibin .add { basic := .u, width := .w32 }) b5 offVReadTerm)
                  (.app3 .selp (partEqTerm 6) (.app2 (.ibin .add { basic := .u, width := .w32 }) b6 offVReadTerm)
                    (.app2 (.ibin .add { basic := .u, width := .w32 }) b7 offVReadTerm))))))) := by
  unfold extractBases8V at hex
  split at hex
  · rename_i c0 e0 c1 e1 c2 e2 c3 e3 c4 e4 c5 e5 c6 e6 e7
    split_ifs at hex with hc
    · simp only [Bool.and_eq_true, symTermEq_iff] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      cases hm0 : matchAddOff offVReadTerm e0 with
      | none => rw [hm0] at hex; cases hex
      | some b0 =>
        cases hm1 : matchAddOff offVReadTerm e1 with
        | none => rw [hm0, hm1] at hex; cases hex
        | some b1 =>
          cases hm2 : matchAddOff offVReadTerm e2 with
          | none => rw [hm0, hm1, hm2] at hex; cases hex
          | some b2 =>
            cases hm3 : matchAddOff offVReadTerm e3 with
            | none => rw [hm0, hm1, hm2, hm3] at hex; cases hex
            | some b3 =>
              cases hm4 : matchAddOff offVReadTerm e4 with
              | none => rw [hm0, hm1, hm2, hm3, hm4] at hex; cases hex
              | some b4 =>
                cases hm5 : matchAddOff offVReadTerm e5 with
                | none => rw [hm0, hm1, hm2, hm3, hm4, hm5] at hex; cases hex
                | some b5 =>
                  cases hm6 : matchAddOff offVReadTerm e6 with
                  | none => rw [hm0, hm1, hm2, hm3, hm4, hm5, hm6] at hex; cases hex
                  | some b6 =>
                    cases hm7 : matchAddOff offVReadTerm e7 with
                    | none => rw [hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7] at hex; cases hex
                    | some b7 =>
                      rw [hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7] at hex
                      dsimp only at hex
                      simp only [Option.some.injEq] at hex
                      refine ⟨b0, b1, b2, b3, b4, b5, b6, b7, hex.symm, ?_⟩
                      rw [matchAddOff_eq hm0, matchAddOff_eq hm1, matchAddOff_eq hm2, matchAddOff_eq hm3,
                          matchAddOff_eq hm4, matchAddOff_eq hm5, matchAddOff_eq hm6, matchAddOff_eq hm7]
  · cases hex

theorem extractBases4_length {ad : SymTerm} {bs : List SymTerm} (hex : extractBases4 ad = some bs) : bs.length = 4 := by
  obtain ⟨_, _, _, _, rfl, _⟩ := extractBases4_spec hex; rfl

theorem extractBases8V_length {ad : SymTerm} {bs : List SymTerm} (hex : extractBases8V ad = some bs) : bs.length = 8 := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := extractBases8V_spec hex; rfl

theorem extractBases4_sound {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t p : Nat}
    {ad : SymTerm} {bs : List SymTerm} {zb : ℤ}
    (ht : t < 384) (hp : p < 8)
    (htid : env .tid = some (.int (t : ℤ))) (hpart : env .accessPart = some (.int (p : ℤ)))
    (hex : extractBases4 ad = some bs)
    (hb : evalIntExt dSum.carriedFolds true env M₀ (bs[p / 2]'(by rw [extractBases4_length hex]; omega)) = some zb)
    (h0b : 0 ≤ zb) (hcap : zb + 16 < 4294967296) :
    evalIntExt dSum.carriedFolds true env M₀ ad = some (zb + 4 * (t % 4 : Nat) + 2 * (p % 2 : Nat)) := by
  obtain ⟨b0, b1, b2, b3, hbs, had⟩ := extractBases4_spec hex
  have hb' : evalIntExt dSum.carriedFolds true env M₀ ([b0, b1, b2, b3][p / 2]'(by simp; omega)) = some zb := by
    simpa [hbs] using hb
  rw [had]
  have hselp1 : ∀ {q a b}, p = q →
      evalIntExt dSum.carriedFolds true env M₀ (.app3 .selp (partEqTerm q) a b) = evalIntExt dSum.carriedFolds true env M₀ a := by
    intro q a b heq; subst heq
    have hc' := eval_partEq_direct (M₀ := M₀) hp hp hpart; simp at hc'
    unfold evalIntExt evalValExt; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, evalValWith, Option.bind_eq_bind, evalIntExt_iff_evalValWith.mp hc', Option.bind_some, ↓reduceIte]
  have hselp0 : ∀ {q a b}, q < 8 → p ≠ q →
      evalIntExt dSum.carriedFolds true env M₀ (.app3 .selp (partEqTerm q) a b) = evalIntExt dSum.carriedFolds true env M₀ b := by
    intro q a b hq hne
    have hc' := eval_partEq_direct (M₀ := M₀) hp hq hpart; simp [hne] at hc'
    unfold evalIntExt evalValExt; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, evalValWith, Option.bind_eq_bind, evalIntExt_iff_evalValWith.mp hc', Option.bind_some, Val.int.injEq, show (0 : ℤ) ≠ 1 by omega, ↓reduceIte]
  have hev := eval_offEven_direct (M₀ := M₀) ht htid
  have hod := eval_offOdd_direct (M₀ := M₀) ht htid
  have hmod4 : t % 4 < 4 := Nat.mod_lt _ (by omega)
  interval_cases p <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.reduceDiv, Nat.reduceMod] at hb' ⊢
  · rw [hselp1 rfl]; simpa [Int.add_assoc] using eval_add_u32_small hb' hev h0b (by omega) (by omega)
  · rw [hselp0 (by omega) (by omega), hselp1 rfl]; simpa [Int.add_assoc] using eval_add_u32_small hb' hod h0b (by omega) (by omega)
  · rw [hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp1 rfl]; simpa [Int.add_assoc] using eval_add_u32_small hb' hev h0b (by omega) (by omega)
  · rw [hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp1 rfl]; simpa [Int.add_assoc] using eval_add_u32_small hb' hod h0b (by omega) (by omega)
  · rw [hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp1 rfl]; simpa [Int.add_assoc] using eval_add_u32_small hb' hev h0b (by omega) (by omega)
  · rw [hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp1 rfl]; simpa [Int.add_assoc] using eval_add_u32_small hb' hod h0b (by omega) (by omega)
  · rw [hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp1 rfl]; simpa [Int.add_assoc] using eval_add_u32_small hb' hev h0b (by omega) (by omega)
  · rw [hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega)]; simpa [Int.add_assoc] using eval_add_u32_small hb' hod h0b (by omega) (by omega)

theorem extractBases8V_sound {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t p : Nat}
    {ad : SymTerm} {bs : List SymTerm} {zb : ℤ}
    (ht : t < 128) (hp : p < 8)
    (htid : env .tid = some (.int (t : ℤ))) (hpart : env .accessPart = some (.int (p : ℤ)))
    (hex : extractBases8V ad = some bs)
    (hb : evalIntExt dSum.carriedFolds true env M₀ (bs[p]'(by rw [extractBases8V_length hex]; omega)) = some zb)
    (h0b : 0 ≤ zb) (hcap : zb + 16 < 4294967296) :
    evalIntExt dSum.carriedFolds true env M₀ ad = some (zb + 2 * ((t % 32) / 4 : Nat)) := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hbs, had⟩ := extractBases8V_spec hex
  have hb' : evalIntExt dSum.carriedFolds true env M₀ ([b0, b1, b2, b3, b4, b5, b6, b7][p]'(by simp; omega)) = some zb := by
    simpa [hbs] using hb
  rw [had]
  have hselp1 : ∀ {q a b}, p = q →
      evalIntExt dSum.carriedFolds true env M₀ (.app3 .selp (partEqTerm q) a b) = evalIntExt dSum.carriedFolds true env M₀ a := by
    intro q a b heq; subst heq
    have hc' := eval_partEq_direct (M₀ := M₀) hp hp hpart; simp at hc'
    unfold evalIntExt evalValExt; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, evalValWith, Option.bind_eq_bind, evalIntExt_iff_evalValWith.mp hc', Option.bind_some, ↓reduceIte]
  have hselp0 : ∀ {q a b}, q < 8 → p ≠ q →
      evalIntExt dSum.carriedFolds true env M₀ (.app3 .selp (partEqTerm q) a b) = evalIntExt dSum.carriedFolds true env M₀ b := by
    intro q a b hq hne
    have hc' := eval_partEq_direct (M₀ := M₀) hp hq hpart; simp [hne] at hc'
    unfold evalIntExt evalValExt; simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, evalValWith, Option.bind_eq_bind, evalIntExt_iff_evalValWith.mp hc', Option.bind_some, Val.int.injEq, show (0 : ℤ) ≠ 1 by omega, ↓reduceIte]
  have hv := eval_offVRead_direct (M₀ := M₀) ht htid
  interval_cases p <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb' ⊢
  · rw [hselp1 rfl]; simpa using eval_add_u32_small hb' hv h0b (by omega) (by omega)
  · rw [hselp0 (by omega) (by omega), hselp1 rfl]; simpa using eval_add_u32_small hb' hv h0b (by omega) (by omega)
  · rw [hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp1 rfl]; simpa using eval_add_u32_small hb' hv h0b (by omega) (by omega)
  · rw [hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp1 rfl]; simpa using eval_add_u32_small hb' hv h0b (by omega) (by omega)
  · rw [hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp1 rfl]; simpa using eval_add_u32_small hb' hv h0b (by omega) (by omega)
  · rw [hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp1 rfl]; simpa using eval_add_u32_small hb' hv h0b (by omega) (by omega)
  · rw [hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp1 rfl]; simpa using eval_add_u32_small hb' hv h0b (by omega) (by omega)
  · rw [hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega), hselp0 (by omega) (by omega)]; simpa using eval_add_u32_small hb' hv h0b (by omega) (by omega)

/-! ### 9. `checkBounds8V` & `checkChunks` (flat collect + Trie4.insertList) soundness -/

def checkBounds8V (atoms : List (SymTerm × ℤ)) (addrs : List SymTerm) (lo hi : ℤ) : Bool :=
  addrs.all fun ad =>
    match extractBases8V ad with
    | none => false
    | some bs =>
      (List.range 4).all fun warp =>
        (List.range 4).all fun lane4 =>
          bs.all fun b =>
            match evalWL atoms warp lane4 b with
            | some (.exact z) => lo ≤ z && z + 16 ≤ hi
            | _ => false

theorem checkBounds8V_sound {atoms : List (SymTerm × ℤ)} {addrs : List SymTerm} {lo hi : ℤ}
    (hlo : 0 ≤ lo) (hhi : hi < 4294967296)
    (hchk : checkBounds8V atoms addrs lo hi = true)
    {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t p : Nat} {ad : SymTerm}
    (ht : t < 128) (hp : p < 8) (had : ad ∈ addrs)
    (hat : ∀ q ∈ atoms, evalIntExt dSum.carriedFolds true env M₀ q.1 = some q.2)
    (htid : env .tid = some (.int (t : ℤ))) (hpart : env .accessPart = some (.int (p : ℤ))) :
    ∃ z, evalIntExt dSum.carriedFolds true env M₀ ad = some z ∧ lo ≤ z ∧ z + 2 ≤ hi := by
  have h1 := List.all_eq_true.mp hchk ad had
  cases hex : extractBases8V ad with
  | none => rw [hex] at h1; cases h1
  | some bs =>
    rw [hex] at h1
    have hwp : t / 32 < 4 := by omega
    have hln : t % 4 < 4 := Nat.mod_lt _ (by omega)
    have hq : (t % 32) / 4 < 8 := by omega
    have h2 := List.all_eq_true.mp h1 (t / 32) (List.mem_range.mpr hwp)
    have h3 := List.all_eq_true.mp h2 (t % 4) (List.mem_range.mpr hln)
    have hplen : p < bs.length := by rw [extractBases8V_length hex]; exact hp
    have h4 := List.all_eq_true.mp h3 (bs[p]'hplen) (List.getElem_mem hplen)
    cases hev : evalWL atoms (t / 32) (t % 4) (bs[p]'hplen) with
    | none => rw [hev] at h4; cases h4
    | some v =>
      rw [hev] at h4
      cases v with
      | tidWL _ _ => cases h4
      | exact zb =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
        have htEq : 32 * (t / 32) + 4 * ((t % 32) / 4) + t % 4 = t := by omega
        have hzb : evalIntExt dSum.carriedFolds true env M₀ (bs[p]'hplen) = some zb :=
          evalWL_sound hat hq (by rw [htEq]; exact htid) hev
        have hres := extractBases8V_sound ht hp htid hpart hex hzb (by omega) (by omega)
        exact ⟨zb + 2 * ((t % 32) / 4 : Nat), hres, by omega, by omega⟩

-- Flat chunk table for `O` and `Vt` write-write disjointness
def evalDiv4Exact (atoms : List (SymTerm × ℤ)) (w : Nat) (t : SymTerm) : Option ℤ :=
  match evalDiv4 atoms w t with
  | some (.exact z) => some z
  | _ => none

def chunkOf (atoms : List (SymTerm × ℤ)) (addrs : List SymTerm) (wLo baseOff : Nat) (i n q : Nat) : Option Nat :=
  match addrs[i]? with
  | none => none
  | some ad =>
    match extractBases4 ad with
    | none => none
    | some bs =>
      match bs[q]? with
      | none => none
      | some b =>
        match evalDiv4Exact atoms (wLo + n) b with
        | some z => if (baseOff : ℤ) ≤ z && (z - (baseOff : ℤ)) % 16 == 0 then some ((z - (baseOff : ℤ)) / 16).toNat else none
        | none => none

def checkChunks (atoms : List (SymTerm × ℤ)) (addrs : List SymTerm) (wLo wCnt baseOff maxChunk : Nat) : Bool :=
  let keys := (List.range addrs.length).flatMap fun i =>
    (List.range wCnt).flatMap fun n =>
      (List.range 4).map fun q => (i, n, q)
  let rec go : List (Nat × Nat × Nat) → List Nat → Option (List Nat)
    | [], acc => some acc.reverse
    | (i, n, q) :: rest, acc =>
      match chunkOf atoms addrs wLo baseOff i n q with
      | some ch => if ch < maxChunk then go rest (ch :: acc) else none
      | none => none
  match go keys [] with
  | none => false
  | some chs => (Trie4.insertList 6 chs .empty).isSome

-- Even cleaner: use `keys.mapM` or direct `Option.map`! Let's prove `checkChunks_sound` on `mapM` directly!
def collectChunks (atoms : List (SymTerm × ℤ)) (addrs : List SymTerm) (wLo wCnt baseOff maxChunk : Nat) : Option (List Nat) :=
  let keys := (List.range addrs.length).flatMap fun i =>
    (List.range wCnt).flatMap fun n =>
      (List.range 4).map fun q => (i, n, q)
  keys.mapM fun (i, n, q) =>
    match chunkOf atoms addrs wLo baseOff i n q with
    | some ch => if ch < maxChunk then some ch else none
    | none => none

def checkChunksClean (atoms : List (SymTerm × ℤ)) (addrs : List SymTerm) (wLo wCnt baseOff maxChunk : Nat) : Bool :=
  match collectChunks atoms addrs wLo wCnt baseOff maxChunk with
  | none => false
  | some chs => (Trie4.insertList 6 chs .empty).isSome

theorem list_mapM_option_some {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) :
    ∃ hlen : ys.length = xs.length, ∀ i (hi : i < xs.length), f (xs[i]'hi) = some (ys[i]'(by omega)) := by
  induction xs generalizing ys with
  | nil =>
    simp [List.mapM, List.mapM.loop] at h; subst h; exact ⟨rfl, fun i hi => by simp at hi⟩
  | cons x rest ih =>
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      simp only [hx, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
      cases hr : rest.mapM f with
      | none => simp [hr] at h
      | some yr =>
        simp only [hr, Option.bind_some, Option.some.injEq] at h; subst h
        obtain ⟨hlen, hget⟩ := ih hr
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => simpa using hx
        | succ i' => exact hget i' (by simp at hi; omega)

private theorem flatMap_range_len {α : Type} (N c : Nat) (f : Nat → List α)
    (hf : ∀ j < N, (f j).length = c) : ((List.range N).flatMap f).length = N * c := by
  induction N with
  | zero => simp
  | succ m ihm =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        ihm (fun j hj => hf j (Nat.lt_succ_of_lt hj)), hf m (Nat.lt_succ_self m), Nat.succ_mul]

private theorem flatMap_range_getElem? {α : Type} (N c : Nat) (f : Nat → List α)
    (hf : ∀ j < N, (f j).length = c) {a b : Nat} (ha : a < N) (hb : b < c) :
    ((List.range N).flatMap f)[a * c + b]? = (f a)[b]? := by
  induction N with
  | zero => omega
  | succ m ihm =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hL0 := flatMap_range_len m c f (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    by_cases ham : a < m
    · rw [List.getElem?_append_left (by rw [hL0]; nlinarith)]
      exact ihm (fun j hj => hf j (Nat.lt_succ_of_lt hj)) ham
    · have haeq : a = m := by omega
      subst haeq; rw [List.getElem?_append_right (by rw [hL0]; omega), hL0, Nat.add_sub_cancel_left]

theorem checkChunksClean_sound {atoms : List (SymTerm × ℤ)} {addrs : List SymTerm} {wLo wCnt baseOff maxChunk : Nat}
    (hmax : maxChunk ≤ 4096) (hcap : (baseOff : ℤ) + 16 * (maxChunk : ℤ) < 4294967296)
    (hchk : checkChunksClean atoms addrs wLo wCnt baseOff maxChunk = true) :
    (∀ i < addrs.length, ∀ n < wCnt, ∀ q < 4,
      ∃ ch < maxChunk, chunkOf atoms addrs wLo baseOff i n q = some ch) ∧
    (∀ i₁ < addrs.length, ∀ n₁ < wCnt, ∀ q₁ < 4,
     ∀ i₂ < addrs.length, ∀ n₂ < wCnt, ∀ q₂ < 4, ∀ ch,
      chunkOf atoms addrs wLo baseOff i₁ n₁ q₁ = some ch →
      chunkOf atoms addrs wLo baseOff i₂ n₂ q₂ = some ch →
      i₁ = i₂ ∧ n₁ = n₂ ∧ q₁ = q₂) := by
  unfold checkChunksClean at hchk
  cases hcol : collectChunks atoms addrs wLo wCnt baseOff maxChunk with
  | none => rw [hcol] at hchk; cases hchk
  | some chs =>
    rw [hcol] at hchk; dsimp only at hchk
    cases htr : Trie4.insertList 6 chs .empty with
    | none => rw [htr] at hchk; cases hchk
    | some tr' =>
      set keys := (List.range addrs.length).flatMap fun i =>
        (List.range wCnt).flatMap fun n =>
          (List.range 4).map fun q => (i, n, q)
      obtain ⟨hlen, hget⟩ := list_mapM_option_some hcol
      have hkeyIdx : ∀ i < addrs.length, ∀ n < wCnt, ∀ q < 4,
          ∃ idx < keys.length, idx = (i * wCnt + n) * 4 + q ∧ keys[idx]? = some (i, n, q) := by
        intro i hi n hn q hq
        have hlen4 : ∀ i' m : Nat, ((List.range 4).map fun q => (i', m, q)).length = 4 := fun _ _ => by simp
        have hlenW : ∀ i' : Nat, ((List.range wCnt).flatMap fun n => (List.range 4).map fun q => (i', n, q)).length = wCnt * 4 := fun i' =>
          flatMap_range_len wCnt 4 _ (fun m _ => hlen4 i' m)
        have hlenK : keys.length = addrs.length * (wCnt * 4) :=
          flatMap_range_len addrs.length (wCnt * 4) _ (fun i' _ => hlenW i')
        have hidxLt : (i * wCnt + n) * 4 + q < keys.length := by rw [hlenK]; nlinarith
        refine ⟨(i * wCnt + n) * 4 + q, hidxLt, rfl, ?_⟩
        have heq1 : (i * wCnt + n) * 4 + q = i * (wCnt * 4) + (n * 4 + q) := by ring
        rw [heq1]
        have hstep1 := flatMap_range_getElem? addrs.length (wCnt * 4)
          (fun i' => (List.range wCnt).flatMap fun n => (List.range 4).map fun q => (i', n, q))
          (fun i' _ => hlenW i') hi (b := n * 4 + q) (by nlinarith)
        rw [hstep1]
        have hstep2 := flatMap_range_getElem? wCnt 4
          (fun n' => (List.range 4).map fun q => (i, n', q)) (fun n' _ => hlen4 i n') hn hq
        rw [hstep2, List.getElem?_map, List.getElem?_range hq]; rfl
      have hbd : ∀ ch ∈ chs, ch < 4 ^ 6 := by
        intro ch hch
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hch
        have hidxK : idx < keys.length := by rw [← hlen]; exact hidx
        have hg := hget idx hidxK
        rcases hki : keys[idx]'hidxK with ⟨i, n, q⟩
        rw [hki] at hg; dsimp only at hg
        cases hc : chunkOf atoms addrs wLo baseOff i n q with
        | none => rw [hc] at hg; cases hg
        | some ch' =>
          rw [hc] at hg; dsimp only at hg; split_ifs at hg with hlt
          simp only [Option.some.injEq] at hg; subst hg; omega
      obtain ⟨hnodup, _, _⟩ := Trie4.insertList_sound hbd htr
      refine ⟨?_, ?_⟩
      · intro i hi n hn q hq
        obtain ⟨idx, hidx, _, hgetk⟩ := hkeyIdx i hi n hn q hq
        have hg := hget idx hidx
        have hkEq : keys[idx]'hidx = (i, n, q) := by rw [List.getElem?_eq_getElem hidx] at hgetk; exact Option.some.inj hgetk
        rw [hkEq] at hg; dsimp only at hg
        cases hc : chunkOf atoms addrs wLo baseOff i n q with
        | none => rw [hc] at hg; cases hg
        | some ch =>
          rw [hc] at hg; dsimp only at hg; split_ifs at hg with hlt
          exact ⟨ch, hlt, rfl⟩
      · intro i₁ hi₁ n₁ hn₁ q₁ hq₁ i₂ hi₂ n₂ hn₂ q₂ hq₂ ch hc₁ hc₂
        obtain ⟨idx₁, hidx₁, heq₁, hgetk₁⟩ := hkeyIdx i₁ hi₁ n₁ hn₁ q₁ hq₁
        obtain ⟨idx₂, hidx₂, heq₂, hgetk₂⟩ := hkeyIdx i₂ hi₂ n₂ hn₂ q₂ hq₂
        have hkEq₁ : keys[idx₁]'hidx₁ = (i₁, n₁, q₁) := by rw [List.getElem?_eq_getElem hidx₁] at hgetk₁; exact Option.some.inj hgetk₁
        have hkEq₂ : keys[idx₂]'hidx₂ = (i₂, n₂, q₂) := by rw [List.getElem?_eq_getElem hidx₂] at hgetk₂; exact Option.some.inj hgetk₂
        have hg₁ := hget idx₁ hidx₁; rw [hkEq₁] at hg₁; dsimp only at hg₁; rw [hc₁] at hg₁; dsimp only at hg₁
        have hg₂ := hget idx₂ hidx₂; rw [hkEq₂] at hg₂; dsimp only at hg₂; rw [hc₂] at hg₂; dsimp only at hg₂
        split_ifs at hg₁
        split_ifs at hg₂
        have hchEq : chs[idx₁]'(by rw [hlen]; exact hidx₁) = chs[idx₂]'(by rw [hlen]; exact hidx₂) := by
          have e1 := Option.some.inj hg₁; have e2 := Option.some.inj hg₂; omega
        have hidxEq : idx₁ = idx₂ := (List.Nodup.getElem_inj_iff hnodup).mp hchEq
        have heqIdx : (i₁ * wCnt + n₁) * 4 + q₁ = (i₂ * wCnt + n₂) * 4 + q₂ := by omega
        have hqEq : q₁ = q₂ := by omega
        have hmnEq : i₁ * wCnt + n₁ = i₂ * wCnt + n₂ := by omega
        have hnEq : n₁ = n₂ := by
          have h1 := Nat.mod_eq_of_lt hn₁; have h2 := Nat.mod_eq_of_lt hn₂
          have := congrArg (· % wCnt) hmnEq
          rw [Nat.add_comm (i₁ * wCnt), Nat.add_mul_mod_self_right, h1,
              Nat.add_comm (i₂ * wCnt), Nat.add_mul_mod_self_right, h2] at this
          exact this
        have hiEq : i₁ = i₂ := by
          have : i₁ * wCnt = i₂ * wCnt := by omega
          exact Nat.eq_of_mul_eq_mul_right (by omega) this
        exact ⟨hiEq, hnEq, hqEq⟩


end FA_3.FlashAttnFwdSm90.«8a3789d9a6».DRF.SoundCore

