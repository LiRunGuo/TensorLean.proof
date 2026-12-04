import FA2.flash_bwd_dot_do_o_kernel.sm90_82bb0af90f.Internal.Structural.Structural
import FA2.flash_bwd_dot_do_o_kernel.sm90_82bb0af90f.Internal.Numerics.Summary
import Reconstruct.FinalValue

/-!
# Standalone, Release-Clean Functional Proof (`FinalValues`) for `flash_bwd_dot_do_o_kernel` (`82bb0af90f`)

Pure `ProofCore`-only (zero `Check`, zero `ErrorBound`, zero SMT, zero `sorryAx`, zero `native_decide`)
functional correctness proof establishing that all 2 global stores of `flash_bwd_dot_do_o_kernel`
(`82bb0af90f`, `Clear_dQaccum = true`) evaluate in exact PTX semantics (`exactVal`) to
`(flash_bwd_dot_do_o_kernel_spec false).f_math` under `Structural.SafeFromIssue3162`:

`dsoftmax_sum[b, h, i] = ∑ d : Fin D, dout[b, i, h, d] * o[b, i, h, d]`.

Reuses `Structural.read_events_land` and `Structural.view_forms` directly via `load_span4_of_readEventLands`
without duplicating address arithmetic.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.Numerics
open PtxSem.Symbolic.Reconstruct.FinalValue
open _ZN5flash25flash_bwd_dot_do_o_kernelILb1E23Flash_bwd_kernel_traitsILi128ELi64ELi128ELi8ELi2ELi4ELi2ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi8ES3_EEEEvNS_16Flash_bwd_paramsE
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template
  (flash_bwd_dot_do_o_kernel_spec flash_bwd_dot_do_o_kernel_In)

namespace FA_2.flash_bwd_dot_do_o_kernel.«82bb0af90f».Functional

open FA_2.flash_bwd_dot_do_o_kernel.«82bb0af90f»

section Helpers
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 1. Pure Integer & `SymTerm` Building Blocks -/

private theorem toSigned_of_lt {w : Width} {x : ℤ} (hx : x < 2 ^ (w.bits - 1)) :
    toSigned w x = x := by
  unfold toSigned
  split_ifs with h
  · omega
  · rfl

private theorem exactVal_of_evalInt_noMath {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {z : ℤ} (hnm : noMathOps x = true) (h : evalInt env M₀ x = some z) :
    exactVal env M₀ x = some (.int z) := by
  rw [exactVal, readExp_of_noMathOps hnm]
  exact evalVal_of_evalInt h

private theorem evalInt_of_exactVal_noMath {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {z : ℤ} (hnm : noMathOps x = true) (h : exactVal env M₀ x = some (.int z)) :
    evalInt env M₀ x = some z := by
  rw [exactVal, readExp_of_noMathOps hnm] at h
  simp [evalInt, h]

private theorem exactVal_app1_int {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {f : Fn1} {a : SymTerm} {xa z : ℤ}
    (hd : f.isData = false)
    (ha : exactVal env M₀ a = some (.int xa))
    (hf : f.eval xa = some z) :
    exactVal env M₀ (.app1 f a) = some (.int z) := by
  unfold exactVal at ha ⊢
  have hrm : readsMath (.app1 f a) = false := by
    cases f with
    | fun1 op _ _ => cases op <;> simp [Fn1.isData] at hd
    | _ => rfl
  rw [readExp_of_readsMath_false hrm]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, Option.bind_some,
    Fn1.evalVal_int hd M₀ xa, hf, Option.map_some]

private theorem exactVal_app2_int {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {f : Fn2} {a b : SymTerm} {xa xb z : ℤ}
    (hp : isPureIntFn2 f = true)
    (ha : exactVal env M₀ a = some (.int xa))
    (hb : exactVal env M₀ b = some (.int xb))
    (hf : f.eval xa xb = some z) :
    exactVal env M₀ (.app2 f a b) = some (.int z) := by
  unfold exactVal at ha hb ⊢
  have hrm : readsMath (.app2 f a b) = false := by
    cases f with
    | fbin op _ _ => cases op <;> simp [isPureIntFn2, Fn2.isData] at hp
    | _ => rfl
  rw [readExp_of_readsMath_false hrm]
  have hd : f.isData = false := by cases f <;> simp [isPureIntFn2, Fn2.isData] at hp ⊢
  have hnc : ∀ s w, f ≠ .cutValue s w := by cases f <;> simp [isPureIntFn2] at hp ⊢
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal_int hd hnc env M₀ xa xb, hf, Option.map_some]

private theorem toSigned_w64_mod64 (x : ℤ) : toSigned .w64 x % 2 ^ 64 = x % 2 ^ 64 := by
  unfold toSigned; split_ifs
  · rw [show x - 2 ^ Width.w64.bits = x + (-1) * 2 ^ 64 by simp [Width.bits]; ring,
      Int.add_mul_emod_self_right]
  · rfl

private def symEq : SymTerm → SymTerm → Bool
  | .const x, .const y => x == y
  | .var x, .var y => x == y
  | .app1 f a, .app1 g b => f == g && symEq a b
  | .app2 f a1 a2, .app2 g b1 b2 => f == g && symEq a1 b1 && symEq a2 b2
  | .app3 f a1 a2 a3, .app3 g b1 b2 b3 => f == g && symEq a1 b1 && symEq a2 b2 && symEq a3 b3
  | .unknown, .unknown => true
  | _, _ => false

private theorem symEq_eq : ∀ {a b : SymTerm}, symEq a b = true → a = b
  | .const x, .const y, h => by simp [symEq] at h; rw [h]
  | .var x, .var y, h => by simp [symEq] at h; rw [h]
  | .app1 f a, .app1 g b, h => by
    simp only [symEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, symEq_eq h.2]
  | .app2 f a1 a2, .app2 g b1 b2, h => by
    simp only [symEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, symEq_eq h.1.2, symEq_eq h.2]
  | .app3 f a1 a2 a3, .app3 g b1 b2 b3, h => by
    simp only [symEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1, symEq_eq h.1.1.2, symEq_eq h.1.2, symEq_eq h.2]
  | .unknown, .unknown, _ => rfl
  | .const _, .var _, h | .const _, .app1 .., h | .const _, .app2 .., h | .const _, .app3 .., h | .const _, .unknown, h
  | .var _, .const _, h | .var _, .app1 .., h | .var _, .app2 .., h | .var _, .app3 .., h | .var _, .unknown, h
  | .app1 .., .const _, h | .app1 .., .var _, h | .app1 .., .app2 .., h | .app1 .., .app3 .., h | .app1 .., .unknown, h
  | .app2 .., .const _, h | .app2 .., .var _, h | .app2 .., .app1 .., h | .app2 .., .app3 .., h | .app2 .., .unknown, h
  | .app3 .., .const _, h | .app3 .., .var _, h | .app3 .., .app1 .., h | .app3 .., .app2 .., h | .app3 .., .unknown, h
  | .unknown, .const _, h | .unknown, .var _, h | .unknown, .app1 .., h | .unknown, .app2 .., h | .unknown, .app3 .., h => by
    simp [symEq] at h

private theorem laneLogic_add_is_int {g : Width} {u v r : Val 𝕜}
    (h : laneLogic .add g u v = some r) : ∃ x : ℤ, r = .int x := by
  cases u <;> cases v <;> simp only [laneLogic, floatMask, reduceCtorEq, false_and, ↓reduceIte] at h
  rcases Option.map_eq_some_iff.mp h with ⟨a, _, rfl⟩
  exact ⟨_, rfl⟩

private theorem ofLanes_all_int {g : Width} :
    ∀ {fuel : Nat} {w : Width} {rs : List (Val 𝕜)} {v : Val 𝕜},
      Val.ofLanes g fuel w rs = some v →
      (∀ r ∈ rs, ∃ x : ℤ, r = .int x) →
      ∃ x : ℤ, v = .int x
  | fuel, w, [r], v, h, hall => by
    simp only [Val.ofLanes] at h
    split_ifs at h
    cases h
    exact hall r (by simp)
  | 0, w, [], v, h, _ => by simp [Val.ofLanes] at h
  | 0, w, _ :: _ :: _, v, h, _ => by simp [Val.ofLanes] at h
  | fuel + 1, w, [], v, h, hall => by
    simp only [Val.ofLanes, Option.bind_eq_bind] at h
    cases hw : w.half? with
    | none => simp [hw] at h
    | some h' =>
      simp only [hw, Option.bind_some, List.length_nil, Nat.zero_div, List.take_nil, List.drop_nil] at h
      cases hl : Val.ofLanes g fuel h' [] with
      | none => rw [hl] at h; simp at h
      | some v1 =>
        obtain ⟨x1, rfl⟩ := ofLanes_all_int hl (fun r hr => by cases hr)
        rw [hl] at h; simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h
        exact ⟨_, h.symm⟩
  | fuel + 1, w, a :: b :: rest, v, h, hall => by
    simp only [Val.ofLanes, Option.bind_eq_bind] at h
    cases hw : w.half? with
    | none => simp [hw] at h
    | some h' =>
      simp only [hw, Option.bind_some] at h
      cases hl : Val.ofLanes g fuel h' ((a :: b :: rest).take ((a :: b :: rest).length / 2)) with
      | none => rw [hl] at h; simp at h
      | some v1 =>
        obtain ⟨x1, rfl⟩ := ofLanes_all_int hl (fun r hr => hall r (List.mem_of_mem_take hr))
        rw [hl] at h; simp only [Option.bind_some] at h
        cases hr_eq : Val.ofLanes g fuel h' ((a :: b :: rest).drop ((a :: b :: rest).length / 2)) with
        | none => rw [hr_eq] at h; simp at h
        | some v2 =>
          obtain ⟨x2, rfl⟩ := ofLanes_all_int hr_eq (fun r hr => hall r (List.mem_of_mem_drop hr))
          rw [hr_eq] at h; simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h
          exact ⟨_, h.symm⟩

private theorem laneBin_add_is_int {w : Width} {u v r : Val 𝕜}
    (h : laneBin .add w u v = some r) : ∃ x : ℤ, r = .int x := by
  simp only [laneBin, Option.bind_eq_bind] at h
  cases hg : laneWidth? u v with
  | none => simp [hg] at h
  | some g =>
    rw [hg] at h; simp only [Option.bind_some] at h
    cases hls : u.lanes g w with
    | none => simp [hls] at h
    | some ls =>
      rw [hls] at h; simp only [Option.bind_some] at h
      cases hms : v.lanes g w with
      | none => simp [hms] at h
      | some ms =>
        rw [hms] at h; simp only [Option.bind_some] at h
        cases hmap : (ls.zip ms).mapM (fun p => laneLogic .add g p.1 p.2) with
        | none => simp [hmap] at h
        | some rs =>
          rw [hmap] at h; simp only [Option.bind_some] at h
          have hall : ∀ y ∈ rs, ∃ x : ℤ, y = .int x := by
            intro y hy
            have hrec : ∀ {ps : List (Val 𝕜 × Val 𝕜)} {qs : List (Val 𝕜)},
                ps.mapM (fun p => laneLogic .add g p.1 p.2) = some qs → ∀ q ∈ qs, ∃ x : ℤ, q = .int x := by
              intro ps
              induction ps with
              | nil => intro qs hq q hmem; simp at hq; subst hq; cases hmem
              | cons p ps ih =>
                intro qs hq q hmem
                simp only [List.mapM_cons, Option.bind_eq_bind] at hq
                cases hp : laneLogic .add g p.1 p.2 with
                | none => simp [hp] at hq
                | some q0 =>
                  rw [hp] at hq; simp only [Option.bind_some] at hq
                  cases hrest : ps.mapM (fun p => laneLogic .add g p.1 p.2) with
                  | none => simp [hrest] at hq
                  | some qs' =>
                    rw [hrest] at hq; simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hq
                    subst hq
                    rcases List.mem_cons.mp hmem with rfl | hmem'
                    · exact laneLogic_add_is_int hp
                    · exact ih hrest q hmem'
            exact hrec hmap y hy
          exact ofLanes_all_int h hall

private theorem evalVal_ibin_add_is_int {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {ty : ITy}
    {a b : SymTerm} {v : Val 𝕜}
    (h : (SymTerm.app2 (.ibin .add ty) a b).evalVal env M₀ = some v) :
    ∃ x : ℤ, v = .int x := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind] at h
  cases ha : a.evalVal env M₀ with
  | none => simp [ha] at h
  | some va =>
    rw [ha] at h; simp only [Option.bind_some] at h
    cases hb : b.evalVal env M₀ with
    | none => simp [hb] at h
    | some vb =>
      rw [hb] at h; simp only [Option.bind_some] at h
      have hsr : ∀ u₁ u₂ : Val 𝕜,
          Scratch.run (.ibin .add ty ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) (.bits ty.width) 0 [u₁, u₂] = some v →
          ∃ x : ℤ, v = .int x := by
        rcases ty with ⟨bas, w⟩
        intro u₁ u₂ hrun
        unfold Scratch.run at hrun
        set th := Scratch.thread [u₁, u₂]
        unfold exec withIntOr withSome at hrun
        simp only [reduceCtorEq, ↓reduceIte] at hrun
        generalize th.eval (Scratch.r 1 : Operand (.bits w)) = v1 at hrun
        generalize th.eval (Scratch.r 2 : Operand (.bits w)) = v2 at hrun
        cases hb1 : Val.bits? w v1 with
        | none =>
          rw [hb1] at hrun; dsimp only at hrun
          cases hlb : laneBin .add w v1 v2 with
          | none => rw [hlb] at hrun; cases v1 <;> cases v2 <;> simp at hrun
          | some r =>
            obtain ⟨x, rfl⟩ := laneBin_add_is_int hlb
            rw [hlb] at hrun
            cases v1 <;> cases v2 <;> cases w <;> simp [Thread.next, Thread.set, RegFile.set, RegFile.get, PtxSem.Semantics.upd] at hrun <;> exact ⟨x, hrun.symm⟩
        | some b1 =>
          rw [hb1] at hrun; dsimp only at hrun
          cases hb2 : Val.bits? w v2 with
          | none =>
            rw [hb2] at hrun; dsimp only at hrun
            cases hlb : laneBin .add w v1 v2 with
            | none => rw [hlb] at hrun; cases v1 <;> cases v2 <;> simp at hrun
            | some r =>
              obtain ⟨x, rfl⟩ := laneBin_add_is_int hlb
              rw [hlb] at hrun
              cases v1 <;> cases v2 <;> cases w <;> simp [Thread.next, Thread.set, RegFile.set, RegFile.get, PtxSem.Semantics.upd] at hrun <;> exact ⟨x, hrun.symm⟩
          | some b2 =>
            rw [hb2] at hrun; dsimp only at hrun
            cases hev : IBin.add.eval { basic := bas, width := w } (ITy.read { basic := bas, width := w } b1) (ITy.read { basic := bas, width := w } b2) with
            | none => rw [hev] at hrun; cases v1 <;> cases v2 <;> simp at hrun
            | some r =>
              rw [hev] at hrun
              cases v1 <;> cases v2 <;> cases w <;> simp [Thread.next, Thread.setInt, Thread.set, RegFile.set, RegFile.get, PtxSem.Semantics.upd] at hrun <;> exact ⟨_, hrun.symm⟩
      cases va with
      | int x =>
        cases vb with
        | int y =>
          rw [Fn2.evalVal_int rfl (fun _ _ hn => by cases hn)] at h
          cases hev : Fn2.eval (.ibin .add ty) x y <;> simp [hev] at h
          exact ⟨_, h.symm⟩
        | num _ _ | pair _ _ => exact hsr _ _ h
      | num _ _ | pair _ _ => exact hsr _ _ h

private theorem evalInt_add_b64_const_inv {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {c z : ℤ} (_hc0 : 0 ≤ c) (_hclt : c < 2 ^ 64)
    (ha_int : ∀ v, a.evalVal env M₀ = some v → ∃ x : ℤ, v = .int x)
    (h : evalInt env M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) a (.const c)) = some z) :
    ∃ x : ℤ, evalInt env M₀ a = some x ∧ (x + c) % 2 ^ 64 = z := by
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some] at h
  cases ha : a.evalVal env M₀ with
  | none => simp [ha] at h
  | some va =>
    obtain ⟨x, rfl⟩ := ha_int va ha
    rw [ha] at h; simp only [Option.bind_some] at h
    rw [Fn2.evalVal_int rfl (fun _ _ hn => by cases hn)] at h
    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte,
      Option.map_some, Option.some.injEq] at h
    exact ⟨x, by simp [evalInt, ha], h⟩

private theorem exactVal_add_w64_val {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic}
    {a b : SymTerm} {x c : ℤ}
    (ha : exactVal env M₀ a = some (.int x)) (hb : exactVal env M₀ b = some (.int c))
    (_hc0 : 0 ≤ c) (_hclt : c < 2 ^ 63) :
    exactVal env M₀ (.app2 (.ibin .add { basic := bas, width := .w64 }) a b) =
      some (.int ((x + c) % 2 ^ 64)) := by
  refine exactVal_app2_int rfl ha hb ?_
  cases bas <;> simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  rw [Int.add_emod, toSigned_w64_mod64, toSigned_w64_mod64, ← Int.add_emod]

private theorem exactVal_shl32_lit {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic}
    {a : SymTerm} {x : ℤ} (k : Nat) (hk : k ≤ 32)
    (ha : exactVal env M₀ a = some (.int x)) (hx0 : 0 ≤ x * 2 ^ k) (hx1 : x * 2 ^ k < 2 ^ 32) :
    exactVal env M₀ (.app2 (.shl { basic := bas, width := .w32 }) a (.const (k : ℤ))) =
      some (.int (x * 2 ^ k)) := by
  refine exactVal_app2_int rfl ha (exactVal_const _ _ _) ?_
  simp only [Fn2.eval, Width.bits, Int.toNat_natCast, Nat.min_eq_left hk, Option.some.injEq]
  exact Int.emod_eq_of_lt hx0 hx1

private theorem exactVal_add32_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic}
    {a b : SymTerm} {x y : ℤ}
    (ha : exactVal env M₀ a = some (.int x)) (hb : exactVal env M₀ b = some (.int y))
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31) (hsum : x + y < 2 ^ 32) :
    exactVal env M₀ (.app2 (.ibin .add { basic := bas, width := .w32 }) a b) = some (.int (x + y)) := by
  refine exactVal_app2_int rfl ha hb ?_
  cases bas <;> simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  · exact Int.emod_eq_of_lt (by omega) hsum
  · rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega),
      toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
    exact Int.emod_eq_of_lt (by omega) hsum
  · exact Int.emod_eq_of_lt (by omega) hsum
  · exact Int.emod_eq_of_lt (by omega) hsum

private theorem exactVal_sub32_mod {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : exactVal env M₀ a = some (.int x)) (hb : exactVal env M₀ b = some (.int y))
    (_hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (_hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31) :
    exactVal env M₀ (.app2 (.ibin .sub { basic := .s, width := .w32 }) a b) = some (.int ((x - y) % 2 ^ 32)) := by
  refine exactVal_app2_int rfl ha hb ?_
  simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega),
    toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]

private theorem exactVal_mulWide_s32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : exactVal env M₀ a = some (.int x)) (hb : exactVal env M₀ b = some (.int y))
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31) :
    exactVal env M₀ (.app2 (.mulWide { basic := .s, width := .w32 }) a b) = some (.int (x * y)) := by
  refine exactVal_app2_int rfl ha hb ?_
  simp only [Fn2.eval, ITy.read, Width.dbl, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega),
    toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
  exact Int.emod_eq_of_lt (mul_nonneg hx0 hy0) (by nlinarith)

private theorem exactVal_add64_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic}
    {a b : SymTerm} {x y : ℤ}
    (ha : exactVal env M₀ a = some (.int x)) (hb : exactVal env M₀ b = some (.int y))
    (hx0 : 0 ≤ x) (_hx1 : x < 2 ^ 64) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 63) (hsum : x + y < 2 ^ 64) :
    exactVal env M₀ (.app2 (.ibin .add { basic := bas, width := .w64 }) a b) = some (.int (x + y)) := by
  have h := exactVal_add_w64_val (bas := bas) ha hb hy0 hy1
  rwa [Int.emod_eq_of_lt (by omega) hsum] at h

private theorem exactVal_mulLo64_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic}
    {a b : SymTerm} {x y : ℤ}
    (ha : exactVal env M₀ a = some (.int x)) (hb : exactVal env M₀ b = some (.int y))
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 63) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 63) (hprod : x * y < 2 ^ 64) :
    exactVal env M₀ (.app2 (.ibin .mulLo { basic := bas, width := .w64 }) a b) = some (.int (x * y)) := by
  refine exactVal_app2_int rfl ha hb ?_
  cases bas <;> simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  · exact Int.emod_eq_of_lt (mul_nonneg hx0 hy0) hprod
  · rw [toSigned_of_lt (w := .w64) (by simp [Width.bits]; omega),
      toSigned_of_lt (w := .w64) (by simp [Width.bits]; omega)]
    exact Int.emod_eq_of_lt (mul_nonneg hx0 hy0) hprod
  · exact Int.emod_eq_of_lt (mul_nonneg hx0 hy0) hprod
  · exact Int.emod_eq_of_lt (mul_nonneg hx0 hy0) hprod

private theorem exactVal_setp_s32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {c : Cmp}
    {a b : SymTerm} {x y : ℤ}
    (ha : exactVal env M₀ a = some (.int x)) (hb : exactVal env M₀ b = some (.int y))
    (_hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (_hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31) :
    exactVal env M₀ (.app2 (.setp c { basic := .s, width := .w32 }) a b) =
      some (.int (if c.eval x y then 1 else 0)) := by
  refine exactVal_app2_int rfl ha hb ?_
  simp only [Fn2.eval, ITy.read, Width.bits, ↓reduceIte, Option.some.injEq]
  rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega),
    toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]

private theorem exactVal_setp_s64_zero {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ}
    (ha : exactVal env M₀ a = some (.int x)) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 64) :
    exactVal env M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) a (.const 0)) =
      some (.int (if x = 0 then 1 else 0)) := by
  refine exactVal_app2_int rfl ha (exactVal_const _ _ _) ?_
  simp only [Fn2.eval, Cmp.eval, ITy.read, Width.bits, ↓reduceIte, Option.some.injEq]
  have hts0 : toSigned .w64 0 = 0 := by decide
  have hts : toSigned .w64 x = 0 ↔ x = 0 := by
    unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
  by_cases h : x = 0 <;> simp [hts0, hts, h]

/-! ## 2. Minimal Launch Precondition Facts (`CoreFacts`) -/

private structure CoreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  h_clear   : sz.clear = true
  hgy       : L.nctaid.y = sz.B
  hgz       : L.nctaid.z = sz.H
  hB_lt     : sz.B < 65536
  hH_lt     : sz.H < 65536
  hcx_lim   : L.nctaid.x < 2 ^ 31
  hgx       : (L.nctaid.x : ℤ) = (paramInt L 180 .w32 + 63) / 64
  hload_224 : MemRead.load L.param 224 .w64 = some (.int (paramInt L 224 .w64))
  hload_180 : MemRead.load L.param 180 .w32 = some (.int (paramInt L 180 .w32))
  hload_192 : MemRead.load L.param 192 .w32 = some (.int (paramInt L 192 .w32))
  hload_464 : MemRead.load L.param 464 .w8  = some (.int (paramInt L 464 .w8))
  hD        : paramInt L 192 .w32 = (sz.D : ℤ)
  hD_bounds : 96 < sz.D ∧ sz.D ≤ 128 ∧ sz.D % 8 = 0
  h_unpad   : paramInt L 464 .w8 = if paramInt L 224 .w64 = 0 then 0 else 1
  hlq       : 0 < paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31
  hp224_b   : 0 ≤ paramInt L 224 .w64 ∧ paramInt L 224 .w64 < 2 ^ 64
  h_seqq    : ∀ b : Fin sz.B,
    (paramInt L 224 .w64 = 0 → (sz.seqlen_q b : ℤ) = paramInt L 180 .w32) ∧
    (paramInt L 224 .w64 ≠ 0 → ∃ cu0 cu1 : ℤ,
      MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int cu0) ∧
      MemRead.load M₀ (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some (.int cu1) ∧
      0 ≤ cu0 ∧ cu0 ≤ cu1 ∧ cu1 < 2 ^ 31 ∧
      cu1 - cu0 = (sz.seqlen_q b : ℤ) ∧
      (sz.seqlen_q b : ℤ) ≤ paramInt L 180 .w32 ∧
      paramInt L 224 .w64 + ((b : ℤ) + 1) * 4 < 2 ^ 64)
  hp_drop   : ∃ vp : Val 𝕜, MemRead.load L.param 372 .w32 = some vp ∧
      FP.ofVal .fp32 vp = some ((1 : 𝕜) : ExtReal 𝕜)

set_option maxHeartbeats 2000000 in
private theorem extract_coreFacts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hM : MemIntFits M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hcx_pos : 0 < L.nctaid.x) :
    CoreFacts L M₀ sz := by
  have p224 := hL.intParam_facts (off := 224) (w := .w64) (by decide) (by decide)
  have p180 := hL.intParam_facts (off := 180) (w := .w32) (by decide) (by decide)
  have p192 := hL.intParam_facts (off := 192) (w := .w32) (by decide) (by decide)
  have p464 := hL.intParam_facts (off := 464) (w := .w8)  (by decide) (by decide)
  have p176 := hL.intParam_facts (off := 176) (w := .w32) (by decide) (by decide)
  have p96  := hL.intParam_facts (off := 96)  (w := .w32) (by decide) (by decide)
  rcases hL with ⟨_, _, hcx_lim, hcy_lim, hcz_lim, _⟩
  have hcl : sz.clear = true := by
    cases h : sz.clear
    · dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_dot_do_o_kernel_spec, Spec.Lowering.lower] at hpre
      rw [h] at hpre; rcases hpre with ⟨_, hLow⟩; simp only [List.forall_mem_cons] at hLow
      have hc := hLow.2.2.2.2.1 ()
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hc
    · rfl
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_dot_do_o_kernel_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre
  rw [hcl] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, h_seqq, _, _, h_b, h_h, h_d, h_cu_ok, _, _, h_unpad, _, h_cu_mem,
    _, _, _, _, h_pdrop, h_grid, _, h_kt2, _, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    p224.2.1, p180.2.1, p192.2.1, p464.2.1, p176.2.1, p96.2.1] at h_b h_h h_d h_unpad h_grid h_kt2
  have p224_b := p224.2.2; have p180_b := p180.2.2; have p192_b := p192.2.2
  have p464_b := p464.2.2; have p176_b := p176.2.2; have p96_b := p96.2.2
  simp only [Width.bits, Int.reducePow] at p224_b p180_b p192_b p464_b p176_b p96_b
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at h_b h_h h_d h_unpad h_grid h_kt2
  have h_b_eq : paramInt L 176 .w32 = (sz.B : ℤ) := by omega
  have h_h_eq : paramInt L 96 .w32 = (sz.H : ℤ) := by omega
  have h_d_eq : paramInt L 192 .w32 = (sz.D : ℤ) := by omega
  have hD_lt31 : (sz.D : ℤ) < 2147483648 := by omega
  have hD_b : 96 < sz.D ∧ sz.D ≤ 128 ∧ sz.D % 8 = 0 := by
    rw [h_d_eq] at h_kt2
    simp only [hD_lt31, ↓reduceIte, Int.tmod_eq_emod_of_nonneg (Nat.cast_nonneg sz.D)] at h_kt2
    omega
  have hlq_pos : 0 < signedBits .w32 (paramInt L 180 .w32) := by
    by_contra hle
    have h1 : (signedBits .w32 (paramInt L 180 .w32) + 64 - 1).tdiv 64 ≤ 0 := by
      cases hx : signedBits .w32 (paramInt L 180 .w32) + 64 - 1 with
      | ofNat n =>
        have hn : n < 64 := by rw [Int.ofNat_eq_natCast] at hx; omega
        simp only [Int.tdiv, Int.ofNat_eq_natCast]; omega
      | negSucc n => simp only [Int.tdiv, Int.ofNat_eq_natCast]; omega
    simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at h1
    omega
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at hlq_pos
  have hlq_b : 0 < paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31 := by omega
  have hgx_eq : (L.nctaid.x : ℤ) = (paramInt L 180 .w32 + 63) / 64 := by
    have h180_lt : paramInt L 180 .w32 < 2147483648 := hlq_b.2
    simp only [h180_lt, ↓reduceIte,
      Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ paramInt L 180 .w32 + 64 - 1)] at h_grid
    omega
  have hgy_eq : L.nctaid.y = sz.B := by omega
  have hgz_eq : L.nctaid.z = sz.H := by omega
  have h_unpad_eq : paramInt L 464 .w8 = if paramInt L 224 .w64 = 0 then 0 else 1 := by
    by_cases hcu : paramInt L 224 .w64 = 0 <;> simp_all
  have hs176 : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by
    rw [h_b_eq]; exact signedBits_w32_of_lt (by omega)
  have hs180 : signedBits .w32 (paramInt L 180 .w32) = paramInt L 180 .w32 :=
    signedBits_w32_of_lt hlq_b.2
  have h_seq_all : ∀ b : Fin sz.B,
      (paramInt L 224 .w64 = 0 → (sz.seqlen_q b : ℤ) = paramInt L 180 .w32) ∧
      (paramInt L 224 .w64 ≠ 0 → ∃ cu0 cu1 : ℤ,
        MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int cu0) ∧
        MemRead.load M₀ (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some (.int cu1) ∧
        0 ≤ cu0 ∧ cu0 ≤ cu1 ∧ cu1 < 2 ^ 31 ∧
        cu1 - cu0 = (sz.seqlen_q b : ℤ) ∧
        (sz.seqlen_q b : ℤ) ≤ paramInt L 180 .w32 ∧
        paramInt L 224 .w64 + ((b : ℤ) + 1) * 4 < 2 ^ 64) := by
    intro b
    constructor
    · intro hcu
      have hsb := h_seqq ⟨b, ()⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        p224.2.1, p180.2.1, hcu, hs180] at hsb
      omega
    · intro hcu
      have hcu_bound : paramInt L 224 .w64 + 4 * ((sz.B : ℤ) + 1) ≤ 2 ^ 64 := by
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          p224.2.1, p176.2.1, hcu, hs176] at h_cu_mem
        linarith
      have hsb := h_seqq ⟨b, ()⟩
      have hok := h_cu_ok ⟨b, ()⟩
      have hp0 : ¬ (paramInt L 224 .w64 + (b : ℤ) * 4 < 0) := by omega
      have hp1 : ¬ (paramInt L 224 .w64 + ↑((b : ℕ) + 1) * 4 < 0) := by push_cast; omega
      have heq1 : (paramInt L 224 .w64 + ↑((b : ℕ) + 1) * 4).toNat =
          (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat := by push_cast; rfl
      rcases hcb0 : MemRead.intAt? M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 with _ | cu0
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          p224.2.1, p180.2.1, hcu, hp0, hp1, heq1, hcb0] at hsb
        rcases hcb1 : MemRead.intAt? M₀ (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 with _ | cu1 <;>
          simp [hcb1] at hsb
      · rcases hcb1 : MemRead.intAt? M₀ (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 with _ | cu1
        · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
            p224.2.1, p180.2.1, hcu, hp0, hp1, heq1, hcb0, hcb1] at hsb
        · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
            p224.2.1, p180.2.1, hcu, hp0, hp1, heq1, hcb0, hcb1] at hsb
          have hload0 : MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int cu0) := by
            unfold MemRead.intAt? at hcb0
            cases hl : MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 <;> simp [hl] at hcb0
            rename_i v; cases v <;> simp at hcb0; subst hcb0; rfl
          have hload1 : MemRead.load M₀ (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 = some (.int cu1) := by
            unfold MemRead.intAt? at hcb1
            cases hl : MemRead.load M₀ (paramInt L 224 .w64 + ((b : ℤ) + 1) * 4).toNat .w32 <;> simp [hl] at hcb1
            rename_i v; cases v <;> simp at hcb1; subst hcb1; rfl
          have hf0 := hM _ .w32 _ hload0; have hf1 := hM _ .w32 _ hload1
          simp only [Width.bits, Int.reducePow] at hf0 hf1
          have hok_cond : 0 ≤ signedBits .w32 cu0 ∧ signedBits .w32 cu0 ≤ signedBits .w32 cu1 ∧
              signedBits .w32 cu1 - signedBits .w32 cu0 ≤ signedBits .w32 (paramInt L 180 .w32) := by
            rcases h212 : MemRead.intAt? L.param 212 .w32 with _ | tq_raw
            · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
                p224.2.1, p180.2.1, hcu, hp0, hp1, heq1, hcb0, hcb1, h212] at hok
              rcases hok with hok | ⟨_, hok, _⟩ <;> split_ifs at hok <;> simp_all
            · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
                p224.2.1, p180.2.1, hcu, hp0, hp1, heq1, hcb0, hcb1, h212] at hok
              rcases hok with hok | ⟨_, hok, _⟩ <;> split_ifs at hok <;> simp_all
          simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at hsb hok_cond
          have hcu0_lt : cu0 < 2147483648 := by omega
          have hcu1_lt : cu1 < 2147483648 := by omega
          have hb_lt : (b : ℤ) < (sz.B : ℤ) := by exact_mod_cast b.isLt
          exact ⟨cu0, cu1, hload0, hload1, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hpdrop : ∃ vp : Val 𝕜, MemRead.load L.param 372 .w32 = some vp ∧
      FP.ofVal .fp32 vp = some ((1 : 𝕜) : ExtReal 𝕜) := by
    have hpd_raw := h_pdrop ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.Lowering.read, SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?,
      Spec.Numerics.FloatFormat.fp32, Shape.at, HasSpecEntryType.specEntryType] at hpd_raw
    cases hl372 : MemRead.load L.param 372 .w32 with
    | none => simp [hl372, SrcValue.Same] at hpd_raw
    | some vp =>
      simp only [hl372] at hpd_raw
      injection hpd_raw with hvp
      exact ⟨vp, rfl, by rw [hvp]; rfl⟩
  exact ⟨hcl, hgy_eq, hgz_eq, by omega, by omega, hcx_lim, hgx_eq,
    p224.1, p180.1, p192.1, p464.1, h_d_eq, hD_b, h_unpad_eq, hlq_b, p224_b, h_seq_all, hpdrop⟩

/-! ## 3. Exact `t_0`, `t_30`, `t_32`, Write Guard, & Write Index Evaluation -/

private theorem eval_t0_t30_t32 {cuts : CutVal} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (cf : CoreFacts L M₀ sz)
    (hbase : ∀ v : Var, v ≠ .iter 0 → isCallTableVar v = false → isThreadLocalSreg v = false →
      env v = cutIterEnv cuts L cid t none 0 v)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) :
    let b : Fin sz.B := ⟨cid.y, hcy⟩
    exactVal env M₀ Numerics.t_0 = some (.int ((64 * cid.x : Nat) : ℤ)) ∧
    exactVal env M₀ Numerics.t_30 = some (.int (sz.seqlen_q b : ℤ)) ∧
    exactVal env M₀ Numerics.t_33 = some (.int (((sz.seqlen_q b : ℤ) - (64 * cid.x : ℤ)) % 2 ^ 32)) ∧
    exactVal env M₀ Numerics.t_5 = some (.int (if paramInt L 224 .w64 = 0 then 1 else 0)) ∧
    exactVal env M₀ Numerics.t_8 = some (.int (if paramInt L 224 .w64 = 0 then 1 else 0)) ∧
    exactVal env M₀ Numerics.t_247 = some (.int (((sz.seqlen_q b : ℤ) - (64 * cid.x : ℤ)) % 2 ^ 32)) := by
  intro b
  have hB_lt := cf.hB_lt
  have hcx_le : (64 * cid.x : ℤ) < 2 ^ 31 := by have := cf.hgx; have := cf.hlq; omega
  have hcy_v : exactVal env M₀ (.var (.sreg .ctaidY)) = some (.int cid.y) := by
    rw [exactVal_var, hbase _ (by decide) rfl rfl]; simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcx_v : exactVal env M₀ (.var (.sreg .ctaidX)) = some (.int cid.x) := by
    rw [exactVal_var, hbase _ (by decide) rfl rfl]; simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hp224_v : exactVal env M₀ (.var (.param 224 .w64)) = some (.int (paramInt L 224 .w64)) := by
    rw [exactVal_var, hbase _ (by decide) rfl rfl]; simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_224]
  have hp180_v : exactVal env M₀ (.var (.param 180 .w32)) = some (.int (paramInt L 180 .w32)) := by
    rw [exactVal_var, hbase _ (by decide) rfl rfl]; simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_180]
  have ht0 : exactVal env M₀ Numerics.t_0 = some (.int ((64 * cid.x : Nat) : ℤ)) := by
    unfold Numerics.t_0
    have h := exactVal_shl32_lit (bas := .b) 6 (by decide) hcx_v (by positivity) (by omega)
    simpa only [Nat.cast_ofNat, show (cid.x : ℤ) * 2 ^ 6 = ((64 * cid.x : Nat) : ℤ) by push_cast; ring] using h
  have ht5 : exactVal env M₀ Numerics.t_5 = some (.int (if paramInt L 224 .w64 = 0 then 1 else 0)) := by
    unfold Numerics.t_5
    exact exactVal_setp_s64_zero hp224_v cf.hp224_b.1 cf.hp224_b.2
  have ht30_t8 : exactVal env M₀ Numerics.t_30 = some (.int (sz.seqlen_q b : ℤ)) ∧
      exactVal env M₀ Numerics.t_8 = some (.int (if paramInt L 224 .w64 = 0 then 1 else 0)) ∧
      exactVal env M₀ (.app3 .selp Numerics.t_5 (.var (.param 180 .w32))
        (.app2 (.ibin .sub { basic := .s, width := .w32 }) Numerics.t_29 Numerics.t_7)) =
        some (.int (sz.seqlen_q b : ℤ)) := by
    by_cases hcu : paramInt L 224 .w64 = 0
    · simp only [hcu, ↓reduceIte] at ht5 ⊢
      have ht30 : exactVal env M₀ Numerics.t_30 = some (.int (sz.seqlen_q b : ℤ)) := by
        unfold Numerics.t_30
        rw [exactVal_selp_true ht5, hp180_v, (cf.h_seqq b).1 hcu]
      have ht30' : exactVal env M₀ (.app3 .selp Numerics.t_5 (.var (.param 180 .w32))
          (.app2 (.ibin .sub { basic := .s, width := .w32 }) Numerics.t_29 Numerics.t_7)) =
          some (.int (sz.seqlen_q b : ℤ)) := by
        rw [exactVal_selp_true ht5, hp180_v, (cf.h_seqq b).1 hcu]
      have ht7 : exactVal env M₀ Numerics.t_7 = some (.int 4294967295) := by
        unfold Numerics.t_7; rw [exactVal_selp_true ht5]; rfl
      have ht8 : exactVal env M₀ Numerics.t_8 = some (.int 1) := by
        unfold Numerics.t_8
        exact exactVal_app2_int rfl ht7 (exactVal_const _ _ _) (by decide)
      exact ⟨ht30, ht8, ht30'⟩
    · simp only [hcu, ↓reduceIte] at ht5 ⊢
      obtain ⟨cu0, cu1, hl0, hl1, hcu0_0, hcu01, hcu1_lt, hdiff, _, hbound⟩ := (cf.h_seqq b).2 hcu
      have hb_eq : (b : ℤ) = (cid.y : ℤ) := rfl
      rw [hb_eq] at hl0 hl1 hbound
      have hp224_0 := cf.hp224_b.1
      have hmw0 := exactVal_mulWide_s32 hcy_v (exactVal_const env M₀ 4) (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
      have hcy1 := exactVal_add32_exact (bas := .s) hcy_v (exactVal_const env M₀ 1) (Nat.cast_nonneg _) (by omega) (by decide) (by decide) (by omega)
      have hmw1 := exactVal_mulWide_s32 hcy1 (exactVal_const env M₀ 4) (by omega) (by omega) (by decide) (by decide)
      have hadd0 := exactVal_add64_exact (bas := .s) hp224_v hmw0 cf.hp224_b.1 cf.hp224_b.2 (by omega) (by omega) (by omega)
      have hadd1 := exactVal_add64_exact (bas := .s) hp224_v hmw1 cf.hp224_b.1 cf.hp224_b.2 (by omega) (by omega) (by omega)
      have ht6 : exactVal env M₀ Numerics.t_6 = some (.int cu0) := by
        unfold Numerics.t_6; rw [exactVal_initCell hadd0 (by omega)]; exact hl0
      have ht29 : exactVal env M₀ Numerics.t_29 = some (.int cu1) := by
        unfold Numerics.t_29; rw [exactVal_initCell hadd1 (by omega)]; exact hl1
      have ht30 : exactVal env M₀ Numerics.t_30 = some (.int (sz.seqlen_q b : ℤ)) := by
        unfold Numerics.t_30
        rw [exactVal_selp_false ht5 (by decide)]
        have hsub := exactVal_sub32_mod ht29 ht6 (by omega) hcu1_lt hcu0_0 (by omega)
        rwa [hdiff, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at hsub
      have ht7 : exactVal env M₀ Numerics.t_7 = some (.int cu0) := by
        unfold Numerics.t_7; rw [exactVal_selp_false ht5 (by decide)]; exact ht6
      have ht30' : exactVal env M₀ (.app3 .selp Numerics.t_5 (.var (.param 180 .w32))
          (.app2 (.ibin .sub { basic := .s, width := .w32 }) Numerics.t_29 Numerics.t_7)) =
          some (.int (sz.seqlen_q b : ℤ)) := by
        rw [exactVal_selp_false ht5 (by decide)]
        have hsub := exactVal_sub32_mod ht29 ht7 (by omega) hcu1_lt hcu0_0 (by omega)
        rwa [hdiff, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at hsub
      have ht8 : exactVal env M₀ Numerics.t_8 = some (.int 0) := by
        unfold Numerics.t_8
        refine exactVal_app2_int rfl ht7 (exactVal_const _ _ _) ?_
        simp only [Fn2.eval, Cmp.eval, ITy.read, Width.bits, ↓reduceIte, Option.some.injEq]
        rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
        have hm1 : toSigned .w32 4294967295 = -1 := by decide
        rw [hm1]; simp only [show ¬ cu0 = -1 by omega, ↓reduceIte]; rfl
      exact ⟨ht30, ht8, ht30'⟩
  have hseq_lt : (sz.seqlen_q b : ℤ) < 2 ^ 31 := by
    by_cases hcu : paramInt L 224 .w64 = 0
    · rw [(cf.h_seqq b).1 hcu]; exact cf.hlq.2
    · obtain ⟨_, _, _, _, _, _, _, hle, _⟩ := (cf.h_seqq b).2 hcu; omega
  have ht32 : exactVal env M₀ Numerics.t_33 = some (.int (((sz.seqlen_q b : ℤ) - (64 * cid.x : ℤ)) % 2 ^ 32)) := by
    unfold Numerics.t_33
    have h := exactVal_sub32_mod ht30_t8.1 ht0 (Nat.cast_nonneg _) hseq_lt (Nat.cast_nonneg _) (by omega)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have ht246 : exactVal env M₀ Numerics.t_247 = some (.int (((sz.seqlen_q b : ℤ) - (64 * cid.x : ℤ)) % 2 ^ 32)) := by
    unfold Numerics.t_247
    have h := exactVal_sub32_mod ht30_t8.2.2 ht0 (Nat.cast_nonneg _) hseq_lt (Nat.cast_nonneg _) (by omega)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  exact ⟨ht0, ht30_t8.1, ht32, ht5, ht30_t8.2.1, ht246⟩

private theorem write_guard_facts {cuts : CutVal} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {cid : Dim3} {t : Nat}
    (cf : CoreFacts L M₀ sz)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (ht : t < 256)
    (hguard : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ Numerics.t_32) :
    64 * cid.x < sz.seqlen_q ⟨cid.y, hcy⟩ ∧ t % 8 = 0 := by
  set envW := cutIterEnv cuts L cid t none 0
  have hguard_ex : exactVal envW M₀ Numerics.t_32 = some (.int 1) := by
    rw [exactVal, readExp_of_noMathOps rfl]; exact hguard
  obtain ⟨h1, h2⟩ := exactVal_pbin_and_eq_one hguard_ex
  obtain ⟨ht0, ht30, _, _, _⟩ := eval_t0_t30_t32 cf (fun _ _ _ _ => rfl) hcx hcy
  have hcx_lt31 : (64 * cid.x : ℤ) < 2 ^ 31 := by have := cf.hgx; have := cf.hlq; omega
  have hseq_lt31 : (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) < 2 ^ 31 := by
    by_cases hcu : paramInt L 224 .w64 = 0
    · rw [(cf.h_seqq ⟨cid.y, hcy⟩).1 hcu]; exact cf.hlq.2
    · obtain ⟨_, _, _, _, _, _, _, hle, _⟩ := (cf.h_seqq ⟨cid.y, hcy⟩).2 hcu; omega
  have hle_eval := exactVal_setp_s32 (c := .le) ht30 ht0 (Nat.cast_nonneg _) hseq_lt31 (Nat.cast_nonneg _) (by omega)
  have hpn1 := exactVal_app1_int (f := .pnot) rfl hle_eval rfl
  dsimp only [Numerics.t_31] at h1; rw [hpn1, Option.some.injEq, Val.int.injEq] at h1
  have hrow_lt : 64 * cid.x < sz.seqlen_q ⟨cid.y, hcy⟩ := by
    simp only [Cmp.eval, decide_eq_true_eq] at h1
    split_ifs at h1 with hle <;> omega
  have htid_env : envW .tid = some (.int t) := by
    simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hmod_chk : ((List.range 256).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none)
        (.app2 (.setp .ne { basic := .s, width := .w32 })
          (.app2 (.ibin .and { basic := .b, width := .w32 }) (.var .tid) (.const 7)) (.const 0)) ==
        some (if t0 % 8 ≠ 0 then 1 else 0)) = true := by decide
  have hv_tid : ∀ v z, (if v == .tid then some (t : ℤ) else none) = some z → envW v = some (.int z) := by
    intro v z h; split_ifs at h with hv; cases h; rw [beq_iff_eq.mp hv]; exact htid_env
  have hmod_ev := exactVal_of_evalPureIntOver (M₀ := M₀) hv_tid (fun _ _ h => by cases h)
    (beq_iff_eq.mp (List.all_eq_true.mp hmod_chk t (List.mem_range.mpr ht)))
  have hpn2 := exactVal_app1_int (f := .pnot) rfl hmod_ev rfl
  rw [hpn2, Option.some.injEq, Val.int.injEq] at h2
  have hmod0 : t % 8 = 0 := by
    split_ifs at h2 with hne <;> omega
  exact ⟨hrow_lt, hmod0⟩

private theorem write_indices_at {cuts : CutVal} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {cid : Dim3} {t j : Nat}
    (cf : CoreFacts L M₀ sz)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256) (hj : j < 2) :
    (Structural.summary.writes[j]'(by simp [Structural.summary]; omega)).elem.indicesAt
      (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (cid.z : ℤ), ((64 * cid.x + 32 * j + t / 8 : Nat) : ℤ)] := by
  set envW := cutIterEnv cuts L cid t none 0
  have hcx_lt31 : cid.x < 2 ^ 31 := lt_trans hcx cf.hcx_lim
  have hcx64_lt31 : (64 * cid.x : ℤ) < 2 ^ 31 := by have := cf.hgx; have := cf.hlq; omega
  have htid_env : envW .tid = some (.int t) := by
    simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcy_env : envW (.sreg .ctaidY) = some (.int cid.y) := by
    simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcz_env : envW (.sreg .ctaidZ) = some (.int cid.z) := by
    simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcx_env : envW (.sreg .ctaidX) = some (.int cid.x) := by
    simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hp464_env : envW (.param 464 .w8) = some (.int (paramInt L 464 .w8)) := by
    simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_464]
  obtain ⟨_, _, _, ht5, ht8, _⟩ := eval_t0_t30_t32 cf (fun _ _ _ _ => rfl) hcx hcy
  have hcvt : ∀ (r' : SReg) (v' : Nat), envW (.sreg r') = some (.int v') → v' < 2 ^ 31 →
      exactVal envW M₀ (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg r'))) = some (.int v') := by
    intro r' v' hr' hv'
    refine exactVal_app1_int rfl (by rw [exactVal_var, hr']) ?_
    dsimp only [Fn1.eval]
    have h32 : (v' : ℤ) % 2 ^ Width.w32.bits = (v' : ℤ) := by simp [Width.bits]; omega
    have h64 : (v' : ℤ) % 2 ^ Width.w64.bits = (v' : ℤ) := by simp [Width.bits]; omega
    have hts : toSigned .w32 (v' : ℤ) = (v' : ℤ) := toSigned_of_lt (by simp [Width.bits]; omega)
    simp only [↓reduceIte, h32, hts, h64, ne_eq, not_true_eq_false, and_false, Bool.false_eq_true, false_and]
  have ht15 := hcvt .ctaidY cid.y hcy_env (by have := cf.hB_lt; omega)
  have ht20 := hcvt .ctaidZ cid.z hcz_env (by have := cf.hH_lt; omega)
  have hcx_cvt := hcvt .ctaidX cid.x hcx_env hcx_lt31
  have ht18 : exactVal envW M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
      (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64)) =
      some (.int ((64 * cid.x : Nat) : ℤ)) := by
    have h := exactVal_mulLo64_exact (bas := .s) hcx_cvt (exactVal_const envW M₀ 64)
      (Nat.cast_nonneg _) (by omega) (by decide) (by decide) (by omega)
    simpa only [show (cid.x : ℤ) * 64 = ((64 * cid.x : Nat) : ℤ) by push_cast; ring] using h
  have ht10_chk : ((List.range 256).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none)
        (.app1 (.cvt false .w32 false .w64 .w64)
          (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 3))) ==
        some ((t0 / 8 : Nat) : ℤ)) = true := by decide
  have hv_tid : ∀ v z, (if v == .tid then some (t : ℤ) else none) = some z → envW v = some (.int z) := by
    intro v z h; split_ifs at h with hv; cases h; rw [beq_iff_eq.mp hv]; exact htid_env
  have ht10 := exactVal_of_evalPureIntOver (M₀ := M₀) hv_tid (fun _ _ h => by cases h)
    (beq_iff_eq.mp (List.all_eq_true.mp ht10_chk t (List.mem_range.mpr ht)))
  have ht19 : exactVal envW M₀ (.app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64))
      (.app1 (.cvt false .w32 false .w64 .w64)
        (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 3)))) =
      some (.int ((64 * cid.x + t / 8 : Nat) : ℤ)) := by
    have h := exactVal_add64_exact (bas := .s) ht18 ht10 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega) (by omega)
    simpa only [show ((64 * cid.x : Nat) : ℤ) + ((t / 8 : Nat) : ℤ) = ((64 * cid.x + t / 8 : Nat) : ℤ) by push_cast; ring] using h
  have ht41 : exactVal envW M₀ (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const 32)
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64))) =
      some (.int ((64 * cid.x + 32 : Nat) : ℤ)) := by
    have h := exactVal_add64_exact (bas := .s) (exactVal_const envW M₀ 32) ht18 (by decide) (by decide) (Nat.cast_nonneg _) (by omega) (by omega)
    simpa only [show (32 : ℤ) + ((64 * cid.x : Nat) : ℤ) = ((64 * cid.x + 32 : Nat) : ℤ) by push_cast; ring] using h
  have ht42 : exactVal envW M₀ (.app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const 32)
        (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
          (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64)))
      (.app1 (.cvt false .w32 false .w64 .w64)
        (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 3)))) =
      some (.int ((64 * cid.x + 32 + t / 8 : Nat) : ℤ)) := by
    have h := exactVal_add64_exact (bas := .s) ht41 ht10 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega) (by omega)
    simpa only [show ((64 * cid.x + 32 : Nat) : ℤ) + ((t / 8 : Nat) : ℤ) = ((64 * cid.x + 32 + t / 8 : Nat) : ℤ) by push_cast; ring] using h
  have ht14 : exactVal envW M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0)) =
      some (.int (if paramInt L 224 .w64 = 0 then 1 else 0)) := by
    have hp464_ex : exactVal envW M₀ (.var (.param 464 .w8)) = some (.int (paramInt L 464 .w8)) := by
      rw [exactVal_var, hp464_env]
    have h := exactVal_setp_s64_zero hp464_ex
      (by rw [cf.h_unpad]; split_ifs <;> decide) (by rw [cf.h_unpad]; split_ifs <;> decide)
    rw [cf.h_unpad] at h
    by_cases hcu : paramInt L 224 .w64 = 0 <;> simp_all
  have hsel : ∀ {a b : SymTerm} {va : ℤ},
      noMathOps a = true →
      exactVal envW M₀ a = some (.int va) →
      evalInt envW M₀ (.app3 .selp (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0))
        a (.app3 .selp (.app2 (.pbin .and) (.app2 (.pbin .and) (.app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0))) Numerics.t_8) Numerics.t_5) b a)) =
        some va := by
    intro a b va hna ha
    have ha_ev : a.evalVal envW M₀ = some (.int va) := by rwa [exactVal, readExp_of_noMathOps hna] at ha
    have ht14_ev : (SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0)).evalVal envW M₀ =
        some (.int (if paramInt L 224 .w64 = 0 then 1 else 0)) := by
      rwa [exactVal, readExp_of_noMathOps rfl] at ht14
    by_cases hcu : paramInt L 224 .w64 = 0
    · simp only [hcu, ↓reduceIte] at ht14_ev
      unfold evalInt
      rw [show (SymTerm.app3 .selp _ a _).evalVal envW M₀ =
        ((SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0)).evalVal envW M₀).bind
          (fun vc => if vc = .int 1 then a.evalVal envW M₀ else _) from rfl]
      rw [ht14_ev]
      simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte, ha_ev]
    · simp only [hcu, ↓reduceIte] at ht14 ht5 ht8 ht14_ev
      have hnt14 : exactVal envW M₀ (.app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0))) = some (.int 1) :=
        exactVal_app1_int rfl ht14 rfl
      have ha1 : exactVal envW M₀ (.app2 (.pbin .and) (.app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0))) Numerics.t_8) = some (.int 0) :=
        exactVal_app2_int rfl hnt14 ht8 rfl
      have ha2 : exactVal envW M₀ (.app2 (.pbin .and) (.app2 (.pbin .and) (.app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0))) Numerics.t_8) Numerics.t_5) = some (.int 0) :=
        exactVal_app2_int rfl ha1 ht5 rfl
      have ha2_ev : (SymTerm.app2 (.pbin .and) (.app2 (.pbin .and) (.app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0))) Numerics.t_8) Numerics.t_5).evalVal envW M₀ = some (.int 0) := by
        rwa [exactVal, readExp_of_noMathOps (by decide)] at ha2
      unfold evalInt
      rw [show (SymTerm.app3 .selp _ a _).evalVal envW M₀ =
        ((SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0)).evalVal envW M₀).bind
          (fun vc => if vc = .int 1 then a.evalVal envW M₀ else
            ((SymTerm.app2 (.pbin .and) (.app2 (.pbin .and) (.app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0))) Numerics.t_8) Numerics.t_5).evalVal envW M₀).bind
              (fun vc2 => if vc2 = .int 1 then b.evalVal envW M₀ else a.evalVal envW M₀)) from rfl]
      rw [ht14_ev]
      simp only [Option.bind_eq_bind, Option.bind_some, Val.int.injEq, show ((0 : ℤ) = 1) = False by decide, ↓reduceIte]
      rw [ha2_ev]
      simp only [Option.bind_eq_bind, Option.bind_some, Val.int.injEq, show ((0 : ℤ) = 1) = False by decide, ↓reduceIte, ha_ev]
  rcases j with _ | _ | j
  · have e1 := evalInt_of_exactVal_noMath rfl ht20
    change List.mapM (evalInt envW M₀)
        [.app3 .selp (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0))
          (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidY)))
          (.app3 .selp (.app2 (.pbin .and) (.app2 (.pbin .and) (.app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0))) Numerics.t_8) Numerics.t_5)
            (.app2 (.ibin .add { basic := .u, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidY)))
              (.app2 (.ibin .div { basic := .u, width := .w64 })
                (.app2 (.ibin .add { basic := .s, width := .w64 })
                  (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64))
                  (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 3))))
                (.const 128)))
            (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidY)))),
         .app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidZ)),
         .app3 .selp (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0))
          (.app2 (.ibin .add { basic := .s, width := .w64 })
            (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64))
            (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 3))))
          (.app3 .selp (.app2 (.pbin .and) (.app2 (.pbin .and) (.app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0))) Numerics.t_8) Numerics.t_5)
            (.app2 (.ibin .rem { basic := .u, width := .w64 })
              (.app2 (.ibin .add { basic := .s, width := .w64 })
                (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64))
                (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 3))))
              (.const 128))
            (.app2 (.ibin .add { basic := .s, width := .w64 })
              (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64))
              (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 3)))))] = _
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.pure_def,
      hsel rfl ht15, e1, hsel rfl ht19, Option.bind_some, Nat.mul_zero, Nat.add_zero]
  · have e1 := evalInt_of_exactVal_noMath rfl ht20
    change List.mapM (evalInt envW M₀)
        [.app3 .selp (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0))
          (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidY)))
          (.app3 .selp (.app2 (.pbin .and) (.app2 (.pbin .and) (.app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0))) Numerics.t_8) Numerics.t_5)
            (.app2 (.ibin .add { basic := .u, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidY)))
              (.app2 (.ibin .div { basic := .u, width := .w64 })
                (.app2 (.ibin .add { basic := .s, width := .w64 })
                  (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const 32)
                    (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64)))
                  (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 3))))
                (.const 128)))
            (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidY)))),
         .app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidZ)),
         .app3 .selp (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0))
          (.app2 (.ibin .add { basic := .s, width := .w64 })
            (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const 32)
              (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64)))
            (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 3))))
          (.app3 .selp (.app2 (.pbin .and) (.app2 (.pbin .and) (.app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0))) Numerics.t_8) Numerics.t_5)
            (.app2 (.ibin .rem { basic := .u, width := .w64 })
              (.app2 (.ibin .add { basic := .s, width := .w64 })
                (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const 32)
                  (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64)))
                (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 3))))
              (.const 128))
            (.app2 (.ibin .add { basic := .s, width := .w64 })
              (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const 32)
                (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64)))
              (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 3)))))] = _
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.pure_def,
      hsel rfl ht15, e1, hsel rfl ht42, Option.bind_some, Nat.mul_one]
  · omega

/-! ## 4. Unified `familyReadOf` Extraction via `Structural.read_events_land` (`span = 4`) -/

private def fdSpec (fdIdx : Nat) : Nat × Nat × Nat × Nat × Bool :=
  match fdIdx with
  | 0 => (149, 4,  1, 0,  true)   -- dout, row0,  col64
  | 1 => (208, 12, 0, 0,  true)   -- o,    row0,  col64
  | 2 => (142, 2,  1, 0,  false)  -- dout, row0,  col0
  | 3 => (201, 10, 0, 0,  false)  -- o,    row0,  col0
  | 4 => (176, 8,  1, 32, true)   -- dout, row32, col64
  | 5 => (232, 16, 0, 32, true)   -- o,    row32, col64
  | 6 => (170, 6,  1, 32, false)  -- dout, row32, col0
  | _ => (226, 14, 0, 32, false)  -- o,    row32, col0

private def fdBaseAddr (fdIdx : Nat) : SymTerm :=
  match fdIdx with
  | 0 | 2 => Numerics.t_15
  | 1 | 3 => Numerics.t_18
  | 4 | 6 => Numerics.t_23
  | _     => Numerics.t_25

private def hasNoPartIndex : SymTerm → Bool
  | .const _ | .unknown => true
  | .var (.partIndex _ _) => false
  | .var (.iter _) => false
  | .var _ => true
  | .app1 _ a => hasNoPartIndex a
  | .app2 _ a b => hasNoPartIndex a && hasNoPartIndex b
  | .app3 _ a b c => hasNoPartIndex a && hasNoPartIndex b && hasNoPartIndex c

private theorem fn2_evalVal_eq_noPart {env1 env2 : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (h : ∀ v : Var, isCallTableVar v = false → isThreadLocalSreg v = false →
      (∀ s idx, v ≠ .partIndex s idx) → (∀ d, v ≠ .iter d) → env1 v = env2 v)
    {f : Fn2} (hf : isCallFn2 f = false) (u v : Val 𝕜) :
    f.evalVal env1 M₀ u v = f.evalVal env2 M₀ u v := by
  match f with
  | .readOf .. | .readIn .. | .carried .. => simp [isCallFn2] at hf
  | .initElem t w =>
    cases u <;> cases v <;> try rfl
    cases t with
    | tmap a => simp only [Fn2.evalVal, TensorRef.cell, h (.tmapBase a) rfl rfl (fun _ _ hn => by cases hn) (fun _ hn => by cases hn),
        h (.tmapStride a 1) rfl rfl (fun _ _ hn => by cases hn) (fun _ hn => by cases hn)]
    | ptr p ss =>
      match ss with
      | [] => simp only [Fn2.evalVal, TensorRef.cell, h (.param p .w64) rfl rfl (fun _ _ hn => by cases hn) (fun _ hn => by cases hn)]
      | [s₁, s₂] => simp only [Fn2.evalVal, TensorRef.cell, h (.param p .w64) rfl rfl (fun _ _ hn => by cases hn) (fun _ hn => by cases hn),
          h (.param s₁ .w32) rfl rfl (fun _ _ hn => by cases hn) (fun _ hn => by cases hn),
          h (.param s₂ .w32) rfl rfl (fun _ _ hn => by cases hn) (fun _ hn => by cases hn)]
      | [_] | _ :: _ :: _ :: _ => rfl
  | .cutValue s w =>
    cases u <;> cases v <;> try rfl
    exact h (.cutAt s _ _) rfl rfl (fun _ _ hn => by cases hn) (fun _ hn => by cases hn)
  | .ibin .. | .shl .. | .shr .. | .mulWide .. | .setp .. | .pbin .. | .pack ..
  | .addx2 .. | .fbin .. | .fsetp .. | .cvtPack .. | .cvtToF8x2 .. | .mmaAcc | .mmaSum
  | .real .. | .realCmp .. | .idxCons | .zbin .. | .zcmp .. | .tripsOf .. =>
    cases u <;> cases v <;> rfl

private theorem evalVal_eq_of_envAgree_noPart {env1 env2 : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (h : ∀ v : Var, isCallTableVar v = false → isThreadLocalSreg v = false →
      (∀ s idx, v ≠ .partIndex s idx) → (∀ d, v ≠ .iter d) → env1 v = env2 v) :
    ∀ {x : SymTerm}, hasCallTerm x = false → hasNoPartIndex x = true →
      x.evalVal env1 M₀ = x.evalVal env2 M₀
  | .const _, _, _ | .unknown, _, _ => rfl
  | .var v, hc, hp => by
    simp only [hasCallTerm, Bool.or_eq_false_iff] at hc
    cases v with
    | partIndex _ _ => simp [hasNoPartIndex] at hp
    | iter _ => simp [hasNoPartIndex] at hp
    | _ => exact h _ hc.1 hc.2 (fun _ _ hne => by cases hne) (fun _ hne => by cases hne)
  | .app1 f a, hc, hp => by
    simp only [hasCallTerm, hasNoPartIndex] at hc hp
    simp only [SymTerm.evalVal, evalVal_eq_of_envAgree_noPart h hc hp]
  | .app2 f a b, hc, hp => by
    simp only [hasCallTerm, hasNoPartIndex, Bool.or_eq_false_iff, Bool.and_eq_true] at hc hp
    simp only [SymTerm.evalVal, evalVal_eq_of_envAgree_noPart h hc.1.2 hp.1,
      evalVal_eq_of_envAgree_noPart h hc.2 hp.2]
    cases a.evalVal env2 M₀ <;> simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some]
    cases b.evalVal env2 M₀ <;> simp only [Option.bind_none, Option.bind_some]
    exact fn2_evalVal_eq_noPart h hc.1.1 _ _
  | .app3 f a b c, hc, hp => by
    match f with
    | .familyReadOf .. | .wgElemOf .. => simp [hasCallTerm] at hc
    | .reduce op k =>
      simp only [hasCallTerm, hasNoPartIndex, Bool.or_eq_false_iff, Bool.and_eq_true] at hc hp
      have ha := evalVal_eq_of_envAgree_noPart (M₀ := M₀) h hc.1.1 hp.1.1
      have hb := evalVal_eq_of_envAgree_noPart (M₀ := M₀) h hc.1.2 hp.1.2
      have hc' := evalVal_eq_of_envAgree_noPart (M₀ := M₀) h hc.2 hp.2
      have hbody : ∀ z : ℤ,
          c.evalVal (fun v => if v == Var.bound k then some (.int z) else env1 v) M₀ =
          c.evalVal (fun v => if v == Var.bound k then some (.int z) else env2 v) M₀ := fun z =>
        evalVal_eq_of_envAgree_noPart (M₀ := M₀) (fun v hv hs hnp hni => by
          by_cases hvb : (v == Var.bound k) = true
          · simp [hvb]
          · simp [hvb, h v hv hs hnp hni]) hc.2 hp.2
      have hmma : ∀ u v : Val 𝕜, Fn2.mmaSum.evalVal env1 M₀ u v = Fn2.mmaSum.evalVal env2 M₀ u v :=
        fun u v => fn2_evalVal_eq_noPart h rfl u v
      cases op <;> simp only [SymTerm.evalVal, ha, hb, hc', hbody, hmma]
    | .selp | .bfe _ | .madLo _ | .madWide _ | .prmt | .ffma _ _ | .ffmaMix _ _ _ | .substHoles _ _ =>
      simp only [hasCallTerm, hasNoPartIndex, Bool.or_eq_false_iff, Bool.and_eq_true] at hc hp
      simp only [SymTerm.evalVal, evalVal_eq_of_envAgree_noPart h hc.1.1 hp.1.1,
        evalVal_eq_of_envAgree_noPart h hc.1.2 hp.1.2, evalVal_eq_of_envAgree_noPart h hc.2 hp.2]

private theorem fd_meta_check :
    ((List.range 8).all fun fdIdx =>
      let (site, rIdx, vw, rowOff, isCol64) := fdSpec fdIdx
      let base := fdBaseAddr fdIdx
      let colOff : Nat := if isCol64 then 64 else 0
      hasCallTerm base == false &&
      noMathOps base == true &&
      hasNoPartIndex base == true &&
      match Numerics.summary.familyDefs[fdIdx]? with
      | some fd =>
        fd.group == 0 && fd.site == site && fd.part == 0 && fd.depth == 0 &&
        fd.indices == [Var.partIndex site 0] &&
        symEq fd.body (.app1 (.initCell .w64)
          (if isCol64 then
            .app2 (.ibin .add { basic := .b, width := .w64 }) base
              (.app2 (.ibin .add { basic := .u, width := .w64 }) (.const 128)
                (.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (.var (.partIndex site 0)) (.const 8)))
           else
            .app2 (.ibin .add { basic := .s, width := .w64 }) base
              (.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (.var (.partIndex site 0)) (.const 8)))) &&
        ([0, 1]).all fun p =>
          match Structural.summary.reads[rIdx + p]? with
          | some r =>
            r.loop == none && r.bytes == 8 &&
            symEq r.addr (if isCol64 then
              if p == 0 then .app2 (.ibin .add { basic := .b, width := .w64 }) base (.const 128)
              else .app2 (.ibin .add { basic := .b, width := .w64 }) (.app2 (.ibin .add { basic := .b, width := .w64 }) base (.const 128)) (.const 8)
            else
              if p == 0 then base
              else .app2 (.ibin .add { basic := .b, width := .w64 }) base (.const 8)) &&
            (match r.guard with
            | .app2 (.pbin .and) (.app2 (.pbin .and) (.app1 .pnot (.app2 (.setp .le { basic := .s, width := .w32 }) g30 g0))
                (.app1 .pnot (.app2 (.setp .ge { basic := .s, width := .w32 }) rLhs g32)))
                (.app1 .pnot (.app2 (.setp .ge { basic := .s, width := .w32 }) cLhs (.var (.param 192 .w32)))) =>
              symEq g30 Numerics.t_30 && symEq g0 Numerics.t_0 && symEq g32 Numerics.t_33 &&
              noMathOps r.guard &&
              (List.range 256).all fun t0 =>
                evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) rLhs == some ((t0 / 8 + rowOff : Nat) : ℤ) &&
                evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) cLhs == some ((colOff + 8 * (t0 % 8) : Nat) : ℤ)
            | _ => false) &&
            (match r.lift with
            | .elems el 4 =>
              el.view == vw &&
              (match el.indices with
              | [i0, i1, i2, i3] =>
                symEq i0 (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidY))) &&
                symEq i2 (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidZ))) &&
                symEq i1 (if rowOff == 0 then
                  .app2 (.ibin .add { basic := .s, width := .w64 })
                    (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64))
                    (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 3)))
                else
                  .app2 (.ibin .add { basic := .s, width := .w64 })
                    (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const 32)
                      (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64)))
                    (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 3)))) &&
                noMathOps i3 &&
                (List.range 256).all fun t0 =>
                  evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) i3 ==
                    some ((colOff + 8 * (t0 % 8) + 4 * p : Nat) : ℤ)
              | _ => false)
            | _ => false)
          | none => false
      | none => false) = true := by decide

set_option maxHeartbeats 4000000 in
private theorem eval_family_read_quad
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t t' : Nat}
    {fdIdx p : Nat} {tidTerm : SymTerm}
    (cf : CoreFacts L M₀ sz)
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hM : MemIntFits M₀)
    (hcells : MemRead.CellsDisjoint M₀)
    (hspec : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hcuts : Structural.summary.CutValSatisfies L M₀ cuts)
    (hgrid : InGrid L Structural.summary.ntid cid t)
    (ht' : t' < 256)
    (hfd : fdIdx < 8) (hp : p < 2)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀)
    (htid : exactVal env M₀ tidTerm = some (.int t'))
    (hrow_lt : 64 * cid.x + (fdSpec fdIdx).2.2.2.1 + t' / 8 < sz.seqlen_q ⟨cid.y, by rw [← cf.hgy]; exact hgrid.2.1⟩)
    (hcol_lt : (if (fdSpec fdIdx).2.2.2.2 then 64 else 0) + 8 * (t' % 8) < sz.D) :
    let sp := fdSpec fdIdx
    let b : Fin sz.B := ⟨cid.y, by rw [← cf.hgy]; exact hgrid.2.1⟩
    let h : Fin sz.H := ⟨cid.z, by rw [← cf.hgz]; exact hgrid.2.2.1⟩
    let row : Fin (sz.seqlen_q b) := ⟨64 * cid.x + sp.2.2.2.1 + t' / 8, hrow_lt⟩
    let col0 : Nat := (if sp.2.2.2.2 then 64 else 0) + 8 * (t' % 8) + 4 * p
    have hc0 : col0 + 0 < sz.D := by
      dsimp only [col0, sp]; have := cf.hD_bounds
      cases h64 : (fdSpec fdIdx).2.2.2.2 <;> simp only [h64, Bool.false_eq_true, ↓reduceIte] at hcol_lt ⊢ <;> omega
    have hc1 : col0 + 1 < sz.D := by
      dsimp only [col0, sp]; have := cf.hD_bounds
      cases h64 : (fdSpec fdIdx).2.2.2.2 <;> simp only [h64, Bool.false_eq_true, ↓reduceIte] at hcol_lt ⊢ <;> omega
    have hc2 : col0 + 2 < sz.D := by
      dsimp only [col0, sp]; have := cf.hD_bounds
      cases h64 : (fdSpec fdIdx).2.2.2.2 <;> simp only [h64, Bool.false_eq_true, ↓reduceIte] at hcol_lt ⊢ <;> omega
    have hc3 : col0 + 3 < sz.D := by
      dsimp only [col0, sp]; have := cf.hD_bounds
      cases h64 : (fdSpec fdIdx).2.2.2.2 <;> simp only [h64, Bool.false_eq_true, ↓reduceIte] at hcol_lt ⊢ <;> omega
    let getT (k : Nat) (hk : col0 + k < sz.D) : 𝕜 :=
      if sp.2.2.1 = 1 then i.dout b row h ⟨col0 + k, hk⟩ else i.o b row h ⟨col0 + k, hk⟩
    exactVal env M₀ (.app3 (.familyReadOf 0 sp.1 0) tidTerm (.var (.iter 0)) (.app2 .idxCons (.const p) (.const 0))) =
      some (.pair
        (.pair (.num .bf16 (getT 0 hc0 : ExtReal 𝕜)) (.num .bf16 (getT 1 hc1 : ExtReal 𝕜)))
        (.pair (.num .bf16 (getT 2 hc2 : ExtReal 𝕜)) (.num .bf16 (getT 3 hc3 : ExtReal 𝕜)))) := by
  intro sp b h row col0 hc0 hc1 hc2 hc3 getT
  have hcx_lt : cid.x < L.nctaid.x := hgrid.1
  have hcy_lt : cid.y < sz.B := by rw [← cf.hgy]; exact hgrid.2.1
  have hcz_lt : cid.z < sz.H := by rw [← cf.hgz]; exact hgrid.2.2.1
  have hgrid' : InGrid L Structural.summary.ntid cid t' :=
    ⟨hgrid.1, hgrid.2.1, hgrid.2.2.1, by simpa [show Structural.summary.ntid = 256 from rfl] using ht'⟩
  -- Unpack metadata from `fd_meta_check`:
  have hmeta := List.all_eq_true.mp fd_meta_check fdIdx (List.mem_range.mpr hfd)
  dsimp only at hmeta
  set site := (fdSpec fdIdx).1
  set rIdx := (fdSpec fdIdx).2.1
  set vw := (fdSpec fdIdx).2.2.1
  set rowOff := (fdSpec fdIdx).2.2.2.1
  set isCol64 := (fdSpec fdIdx).2.2.2.2
  set base := fdBaseAddr fdIdx
  set colOff : Nat := if isCol64 then 64 else 0
  simp only [Bool.and_eq_true, beq_iff_eq] at hmeta
  obtain ⟨⟨⟨hcall_base, hnm_base⟩, hnp_base⟩, hfd_m⟩ := hmeta
  cases hfd_get : Numerics.summary.familyDefs[fdIdx]? with
  | none => simp [hfd_get] at hfd_m
  | some fd =>
    rw [hfd_get] at hfd_m
    simp only [Bool.and_eq_true, beq_iff_eq] at hfd_m
    obtain ⟨⟨⟨⟨⟨⟨hfd_g, hfd_s⟩, hfd_p⟩, hfd_d⟩, hfd_idx⟩, hfd_body_b⟩, hreads_m⟩ := hfd_m
    have hfd_body := symEq_eq hfd_body_b
    have hpmem : p ∈ ([0, 1] : List Nat) := by simp; omega
    have hrm := List.all_eq_true.mp hreads_m p hpmem
    cases hr_get : Structural.summary.reads[rIdx + p]? with
    | none => simp [hr_get] at hrm
    | some r =>
      rw [hr_get] at hrm
      simp only [Bool.and_eq_true, beq_iff_eq] at hrm
      obtain ⟨⟨⟨⟨hr_loop, hr_bytes⟩, hr_addr_b⟩, hr_guard⟩, hr_lift⟩ := hrm
      have hr_loop_eq : r.loop = none := by cases h : r.loop <;> simp [h] at hr_loop; rfl
      have hr_addr := symEq_eq hr_addr_b
      -- Extract `r.guard` match & prove `HoldsIn envR M₀ r.guard`:
      set envR := cutIterEnv cuts L cid t' none 0
      have hguard_holds : HoldsIn envR M₀ r.guard := by
        split at hr_guard
        · next g30 g0 rLhs g32 cLhs hrg =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hr_guard
          obtain ⟨⟨⟨⟨hg30_b, hg0_b⟩, hg32_b⟩, hnm_g⟩, hall_t⟩ := hr_guard
          have hg30 := symEq_eq hg30_b
          have hg0 := symEq_eq hg0_b
          have hg32 := symEq_eq hg32_b
          subst hg30 hg0 hg32
          rw [hrg] at hnm_g ⊢
          have ht_ev := List.all_eq_true.mp hall_t t' (List.mem_range.mpr ht')
          simp only [Bool.and_eq_true] at ht_ev
          have htid_r : envR .tid = some (.int t') := by
            simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
          have hv_r : ∀ v z, (if v = .tid then some (t' : ℤ) else none) = some z → envR v = some (.int z) := by
            intro v z hv'; split_ifs at hv' with hv; cases hv'; subst hv; exact htid_r
          have hrLhs_ex := exactVal_of_evalPureIntOver (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp ht_ev.1)
          have hcLhs_ex := exactVal_of_evalPureIntOver (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp ht_ev.2)
          obtain ⟨ht0_r, ht30_r, ht32_r, _, _⟩ := eval_t0_t30_t32 (cuts := cuts) (t := t') (env := envR) cf (fun _ _ _ _ => rfl) hcx_lt hcy_lt
          have hp192_r : exactVal envR M₀ (.var (.param 192 .w32)) = some (.int (sz.D : ℤ)) := by
            rw [exactVal_var]; simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_192, cf.hD]
          have hrow_lt' : 64 * cid.x + rowOff + t' / 8 < sz.seqlen_q ⟨cid.y, hcy_lt⟩ := hrow_lt
          have hcol_lt' : colOff + 8 * (t' % 8) < sz.D := hcol_lt
          have hseq_lt31 : (sz.seqlen_q ⟨cid.y, hcy_lt⟩ : ℤ) < 2 ^ 31 := by
            by_cases hcu : paramInt L 224 .w64 = 0
            · rw [(cf.h_seqq ⟨cid.y, hcy_lt⟩).1 hcu]; exact cf.hlq.2
            · obtain ⟨_, _, _, _, _, _, _, hle, _⟩ := (cf.h_seqq ⟨cid.y, hcy_lt⟩).2 hcu; omega
          have hcx64_lt31 : (64 * cid.x : ℤ) < 2 ^ 31 := by have := cf.hgx; have := cf.hlq; omega
          have hle0 : exactVal envR M₀ (.app2 (.setp .le { basic := .s, width := .w32 }) Numerics.t_30 Numerics.t_0) = some (.int 0) := by
            have h := exactVal_setp_s32 (c := .le) ht30_r ht0_r (Nat.cast_nonneg _) hseq_lt31 (Nat.cast_nonneg _) (by omega)
            simp only [Cmp.eval, decide_eq_true_eq, show ¬ ((sz.seqlen_q ⟨cid.y, hcy_lt⟩ : ℤ) ≤ ((64 * cid.x : Nat) : ℤ)) by omega, ↓reduceIte] at h
            exact h
          have hge1 : exactVal envR M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) rLhs Numerics.t_33) = some (.int 0) := by
            have hdiff_nn : 0 ≤ (sz.seqlen_q ⟨cid.y, hcy_lt⟩ : ℤ) - 64 * cid.x := by omega
            have hdiff_lt : (sz.seqlen_q ⟨cid.y, hcy_lt⟩ : ℤ) - 64 * cid.x < 2 ^ 31 := by omega
            rw [Int.emod_eq_of_lt hdiff_nn (by omega)] at ht32_r
            have h := exactVal_setp_s32 (c := .ge) hrLhs_ex ht32_r (Nat.cast_nonneg _) (by omega) hdiff_nn hdiff_lt
            simp only [Cmp.eval, decide_eq_true_eq, show ¬ ((sz.seqlen_q ⟨cid.y, hcy_lt⟩ : ℤ) - 64 * cid.x ≤ ((t' / 8 + rowOff : Nat) : ℤ)) by omega, ↓reduceIte] at h
            exact h
          have hge2 : exactVal envR M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) cLhs (.var (.param 192 .w32))) = some (.int 0) := by
            have := cf.hD_bounds
            have h := exactVal_setp_s32 (c := .ge) hcLhs_ex hp192_r (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega)
            simp only [Cmp.eval, decide_eq_true_eq, show ¬ ((sz.D : ℤ) ≤ ((colOff + 8 * (t' % 8) : Nat) : ℤ)) by omega, ↓reduceIte] at h
            exact h
          have hg_ex : exactVal envR M₀
              (.app2 (.pbin .and)
                (.app2 (.pbin .and) (.app1 .pnot (.app2 (.setp .le { basic := .s, width := .w32 }) Numerics.t_30 Numerics.t_0))
                  (.app1 .pnot (.app2 (.setp .ge { basic := .s, width := .w32 }) rLhs Numerics.t_33)))
                (.app1 .pnot (.app2 (.setp .ge { basic := .s, width := .w32 }) cLhs (.var (.param 192 .w32))))) = some (.int 1) :=
            exactVal_app2_int rfl
              (exactVal_app2_int rfl (exactVal_app1_int rfl hle0 rfl) (exactVal_app1_int rfl hge1 rfl) rfl)
              (exactVal_app1_int rfl hge2 rfl) rfl
          rw [exactVal, readExp_of_noMathOps hnm_g] at hg_ex
          exact hg_ex
        · simp at hr_guard
      -- Extract `r.lift = .elems el 4` & call `load_span4_of_readEventLands`:
      have hlift4 : ∃ el, r.lift = .elems el 4 := by
        cases hrl : r.lift with
        | elems el spn =>
          rw [hrl] at hr_lift
          cases spn with
          | zero => simp at hr_lift
          | succ n1 => cases n1 with
            | zero => simp at hr_lift
            | succ n2 => cases n2 with
              | zero => simp at hr_lift
              | succ n3 => cases n3 with
                | zero => simp at hr_lift
                | succ n4 => cases n4 with
                  | succ _ => simp at hr_lift
                  | zero => exact ⟨el, rfl⟩
        | _ => simp [hrl] at hr_lift
      obtain ⟨el, hrl⟩ := hlift4
      rw [hrl] at hr_lift
      simp only [Bool.and_eq_true, beq_iff_eq] at hr_lift
      obtain ⟨hel_vw, hel_idx⟩ := hr_lift
      cases hi_l : el.indices with
      | nil => simp [hi_l] at hel_idx
      | cons i0 rest1 => cases rest1 with
        | nil => simp [hi_l] at hel_idx
        | cons i1 rest2 => cases rest2 with
          | nil => simp [hi_l] at hel_idx
          | cons i2 rest3 => cases rest3 with
            | nil => simp [hi_l] at hel_idx
            | cons i3 rest4 => cases rest4 with
              | cons _ _ => simp [hi_l] at hel_idx
              | nil =>
                rw [hi_l] at hel_idx
                simp only [Bool.and_eq_true, beq_iff_eq] at hel_idx
                obtain ⟨⟨⟨⟨hi0_b, hi2_b⟩, hi1_b⟩, hnm_i3⟩, hi3_all⟩ := hel_idx
                have hi0_eq := symEq_eq hi0_b
                have hi2_eq := symEq_eq hi2_b
                have hi1_eq := symEq_eq hi1_b
                have hread_land := Structural.read_events_land L M₀ sz s i cuts hL hM hspec.2.2.1 hpre hcuts r (List.mem_of_getElem? hr_get)
                obtain ⟨layout, hlay⟩ : ∃ lay, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some lay := by
                  dsimp only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec]; rw [cf.h_clear]; exact ⟨_, rfl⟩
                have hlay_orig := hlay
                have hmem_sz : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ := (hspec.2.2.2.2.2 sz s i hpre).1
                obtain ⟨view, hview, f_layout, hfl, idx, hidx, a, ha_ev, ha0, halt, hquad⟩ :=
                  load_span4_of_readEventLands (r := r) (elem := el) (iter := 0) hrl hr_bytes Structural.view_forms hcells hmem_sz
                    hpre hread_land hgrid' (by rw [hr_loop_eq]; rfl) (by rw [hr_loop_eq]; exact hguard_holds) hlay_orig
                -- Evaluate `el.indicesAt envR M₀ = some [b, row, h, col0]`:
                have hidx_eval : el.indicesAt envR M₀ = some [(cid.y : ℤ), ((64 * cid.x + rowOff + t' / 8 : Nat) : ℤ), (cid.z : ℤ), (col0 : ℤ)] := by
                  have hcx_lt31 : cid.x < 2 ^ 31 := lt_trans hcx_lt cf.hcx_lim
                  have hcx64_lt31 : (64 * cid.x : ℤ) < 2 ^ 31 := by have := cf.hgx; have := cf.hlq; omega
                  have htid_r : envR .tid = some (.int t') := by
                    simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
                  have hv_r_eq : ∀ v z, (if v = .tid then some (t' : ℤ) else none) = some z → envR v = some (.int z) := by
                    intro v z hv'; split_ifs at hv' with hv; cases hv'; subst hv; exact htid_r
                  have hv_r : ∀ v z, (if v == .tid then some (t' : ℤ) else none) = some z → envR v = some (.int z) := by
                    intro v z hv'; split_ifs at hv' with hv; cases hv'; rw [beq_iff_eq.mp hv]; exact htid_r
                  have hcvt_r : ∀ (r' : SReg) (v' : Nat), envR (.sreg r') = some (.int v') → v' < 2 ^ 31 →
                      exactVal envR M₀ (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg r'))) = some (.int v') := by
                    intro r' v' hr' hv'
                    refine exactVal_app1_int rfl (by rw [exactVal_var, hr']) ?_
                    dsimp only [Fn1.eval]
                    have h32 : (v' : ℤ) % 2 ^ Width.w32.bits = (v' : ℤ) := by simp [Width.bits]; omega
                    have h64 : (v' : ℤ) % 2 ^ Width.w64.bits = (v' : ℤ) := by simp [Width.bits]; omega
                    have hts : toSigned .w32 (v' : ℤ) = (v' : ℤ) := toSigned_of_lt (by simp [Width.bits]; omega)
                    simp only [↓reduceIte, h32, hts, h64, ne_eq, not_true_eq_false, and_false, Bool.false_eq_true, false_and]
                  have e0 : evalInt envR M₀ i0 = some (cid.y : ℤ) := by
                    rw [hi0_eq]
                    exact evalInt_of_exactVal_noMath rfl (hcvt_r .ctaidY cid.y
                      (by simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv])
                      (by have := cf.hB_lt; omega))
                  have e2 : evalInt envR M₀ i2 = some (cid.z : ℤ) := by
                    rw [hi2_eq]
                    exact evalInt_of_exactVal_noMath rfl (hcvt_r .ctaidZ cid.z
                      (by simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv])
                      (by have := cf.hH_lt; omega))
                  have e3 : evalInt envR M₀ i3 = some (col0 : ℤ) :=
                    evalInt_of_exactVal_noMath hnm_i3 (exactVal_of_evalPureIntOver (M₀ := M₀) hv_r_eq (fun _ _ h => by cases h)
                      (beq_iff_eq.mp (List.all_eq_true.mp hi3_all t' (List.mem_range.mpr ht'))))
                  have ht60_chk : ((List.range 256).all fun t0 =>
                      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none)
                        (.app1 (.cvt true .w32 false .w64 .w64)
                          (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 3))) ==
                        some ((t0 / 8 : Nat) : ℤ)) = true := by decide
                  have ht60 := exactVal_of_evalPureIntOver (M₀ := M₀) hv_r (fun _ _ h => by cases h)
                    (beq_iff_eq.mp (List.all_eq_true.mp ht60_chk t' (List.mem_range.mpr ht')))
                  have hcx_ex := hcvt_r .ctaidX cid.x
                    (by simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]) hcx_lt31
                  have ht18 : exactVal envR M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                      (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64)) =
                      some (.int ((64 * cid.x : Nat) : ℤ)) := by
                    have h := exactVal_mulLo64_exact (bas := .s) hcx_ex (exactVal_const envR M₀ 64)
                      (Nat.cast_nonneg _) (by omega) (by decide) (by decide) (by omega)
                    simpa only [show (cid.x : ℤ) * 64 = ((64 * cid.x : Nat) : ℤ) by push_cast; ring] using h
                  have e1 : evalInt envR M₀ i1 = some ((64 * cid.x + rowOff + t' / 8 : Nat) : ℤ) := by
                    rw [hi1_eq]
                    split_ifs with hr0
                    · have hadd : exactVal envR M₀ (.app2 (.ibin .add { basic := .s, width := .w64 })
                          (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                            (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64))
                          (.app1 (.cvt true .w32 false .w64 .w64)
                            (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 3)))) =
                          some (.int ((64 * cid.x + t' / 8 : Nat) : ℤ)) := by
                        have h := exactVal_add64_exact (bas := .s) ht18 ht60 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega) (by omega)
                        simpa only [show ((64 * cid.x : Nat) : ℤ) + ((t' / 8 : Nat) : ℤ) = ((64 * cid.x + t' / 8 : Nat) : ℤ) by push_cast; ring] using h
                      have hr0_eq : rowOff = 0 := by simpa using hr0
                      rw [hr0_eq, Nat.add_zero]
                      exact evalInt_of_exactVal_noMath rfl hadd
                    · have hr32_eq : rowOff = 32 := by
                        revert hr0; dsimp only [rowOff, fdSpec]; rcases fdIdx with _ | _ | _ | _ | _ | _ | _ | _ | fdIdx <;> simp_all
                      have h41 : exactVal envR M₀ (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const 32)
                          (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                            (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64))) =
                          some (.int ((64 * cid.x + 32 : Nat) : ℤ)) := by
                        have h := exactVal_add64_exact (bas := .s) (exactVal_const envR M₀ 32) ht18 (by decide) (by decide) (Nat.cast_nonneg _) (by omega) (by omega)
                        simpa only [show (32 : ℤ) + ((64 * cid.x : Nat) : ℤ) = ((64 * cid.x + 32 : Nat) : ℤ) by push_cast; ring] using h
                      have hadd : exactVal envR M₀ (.app2 (.ibin .add { basic := .s, width := .w64 })
                          (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const 32)
                            (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                              (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64)))
                          (.app1 (.cvt true .w32 false .w64 .w64)
                            (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 3)))) =
                          some (.int ((64 * cid.x + 32 + t' / 8 : Nat) : ℤ)) := by
                        have h := exactVal_add64_exact (bas := .s) h41 ht60 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega) (by omega)
                        simpa only [show ((64 * cid.x + 32 : Nat) : ℤ) + ((t' / 8 : Nat) : ℤ) = ((64 * cid.x + 32 + t' / 8 : Nat) : ℤ) by push_cast; ring] using h
                      rw [hr32_eq]
                      exact evalInt_of_exactVal_noMath rfl hadd
                  simp [ViewElem.indicesAt, hi_l, e0, e1, e2, e3]
                rw [hr_loop_eq] at hidx ha_ev
                rw [hidx_eval] at hidx; cases hidx
                -- Unpack `view` (`view = 0` → `input.o`, `view = 1` → `input.dout`) and obtain `M₀.load a.toNat .w64`:
                dsimp only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec, Spec.TensorLayout.withAllocation] at hlay
                rw [cf.h_clear] at hlay
                injection hlay with hlay_eq; subst hlay_eq
                rw [hel_vw] at hview
                have hload_a : MemRead.load M₀ a.toNat .w64 =
                    some (.pair
                      (.pair (.num .bf16 (getT 0 hc0 : ExtReal 𝕜)) (.num .bf16 (getT 1 hc1 : ExtReal 𝕜)))
                      (.pair (.num .bf16 (getT 2 hc2 : ExtReal 𝕜)) (.num .bf16 (getT 3 hc3 : ExtReal 𝕜)))) := by
                  have hvw_cases : vw = 0 ∨ vw = 1 := by
                    dsimp only [vw, fdSpec]; rcases fdIdx with _ | _ | _ | _ | _ | _ | _ | _ | fdIdx <;> simp_all
                  rcases hvw_cases with hvw0 | hvw1
                  · rw [hvw0] at hview
                    dsimp only [List.getElem?_cons_zero] at hview
                    injection hview with hv_eq; subst hv_eq
                    let mkE (k : Nat) (hk : col0 + k < sz.D) :
                        (Shape.dim sz.B fun b => Shape.dim (sz.seqlen_q b) fun _ => Shape.dim sz.H fun _ => Shape.dim sz.D fun _ => Shape.scalar).Index :=
                      ⟨b, row, h, ⟨col0 + k, hk⟩, ()⟩
                    have hmkE : ∀ k (hk : col0 + k < sz.D),
                        (mkE k hk).toInts = bumpLast [(cid.y : ℤ), ((64 * cid.x + rowOff + t' / 8 : Nat) : ℤ), (cid.z : ℤ), (col0 : ℤ)] k := by
                      intro k hk
                      simp [mkE, bumpLast, Shape.Index.toInts, b, row, h, rowOff, sp, Nat.cast_add]
                    obtain ⟨f0, f1, f2, f3, x0, x1, x2, x3, hx0, hx1, hx2, hx3, hld⟩ :=
                      hquad (mkE 0 hc0) (mkE 1 hc1) (mkE 2 hc2) (mkE 3 hc3)
                        (hmkE 0 hc0) (hmkE 1 hc1) (hmkE 2 hc2) (hmkE 3 hc3)
                    dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
                      Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at,
                      GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, mkE] at hx0 hx1 hx2 hx3
                    rw [Spec.Lowering.srcValue_real] at hx0 hx1 hx2 hx3
                    simp only [Option.some.injEq, SrcValue.real.injEq] at hx0 hx1 hx2 hx3
                    have hf_all : f0 = .bf16 ∧ f1 = .bf16 ∧ f2 = .bf16 ∧ f3 = .bf16 := by
                      have htarget_bf16 : ∀ (offExpr : Layout.Expr) (p_a : ℤ) (target : SrcType),
                          eval binding params L M₀ (Layout.Expr.var "params.o_ptr" + offExpr) = some (.pointer p_a target) →
                          target = .float .bf16 := by
                        intro offExpr p_a target hev
                        dsimp only [Spec.Lowering.eval] at hev
                        cases h1 : srcVar binding params L "params.o_ptr" with
                        | none => simp [h1] at hev
                        | some v1 =>
                          rw [h1] at hev
                          cases h2 : eval binding params L M₀ offExpr with
                          | none => simp [h2] at hev
                          | some v2 =>
                            rw [h2] at hev
                            have hv1 : ∃ p0, v1 = .pointer p0 (.float .bf16) := by
                              lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at h1
                              cases hm : MemRead.intAt? L.param 112 .w64 with
                              | none => simp [hm] at h1
                              | some z => simp [hm] at h1; exact ⟨z, h1.symm⟩
                            obtain ⟨p0, rfl⟩ := hv1
                            cases v2 with
                            | int off => simp [SrcValue.add, SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.bf16] at hev; exact hev.2.symm
                            | _ => simp [SrcValue.add] at hev
                      unfold StructuralSummary.ReadEventLands at hread_land
                      rw [hrl] at hread_land
                      obtain ⟨view', hview', f_l', hf_l', idx', hidx', start', hstart', -, hrun'⟩ :=
                        (hread_land cid t' hgrid').2 0 (by rw [hr_loop_eq]; rfl) (by rw [hr_loop_eq]; exact hguard_holds) _ hlay_orig
                      have hvin' := List.mem_of_getElem? hview'
                      rw [hel_vw, hvw0] at hview'
                      dsimp only [List.getElem?_cons_zero] at hview'
                      injection hview' with hv'; subst hv'
                      rw [hr_loop_eq, hidx_eval] at hidx'; cases hidx'
                      rw [hr_loop_eq, ha_ev] at hstart'; cases hstart'
                      have hfm : ∀ k (hk : k < 4) (hck : col0 + k < sz.D),
                          ∃ p_k : ℤ, MemRead.load M₀ (a.toNat + 2 * k) .w16 = some (.num .bf16 (i.o b row h ⟨col0 + k, hck⟩ : ExtReal 𝕜)) := by
                        intro k hk hck
                        obtain ⟨pk, tk, wk, hevk, hwk, hbk, hsk, halk⟩ := (hrun' k hk).2 (mkE k hck) (hmkE k hck)
                        dsimp (config := { instances := true }) only [MemSpec.of, memSpec, Spec.TensorLayout.withBuffer,
                          Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
                          Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at,
                          GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα] at hevk
                        have htk := htarget_bf16 _ pk tk hevk
                        subst htk
                        have hwk_eq : wk = .w16 := by simp [SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.bf16] at hwk; exact hwk.symm
                        subst hwk_eq
                        have hsame := srcValue_same_of_loweredPre Structural.view_forms hpre hlay_orig hvin' hf_l' hevk (by
                          dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
                            Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at,
                            GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, mkE]
                          rw [Spec.Lowering.srcValue_real]; simp)
                        dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
                          Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at,
                          GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, mkE] at hsame
                        rw [Spec.Lowering.srcValue_real] at hsame
                        simp only [cast_eq] at hsame
                        have hldk := (load_of_same_float hwk hsame).2
                        have hinm := (hmem_sz _ hlay_orig).1 _ hvin' f_l' hf_l' (mkE k hck) pk (.float .bf16) .w16 hevk hwk
                        simp only [Width.bytes] at hinm hsk
                        have hpk_eq : pk.toNat = a.toNat + 2 * k := by
                          rcases halk with h | ⟨hal_r, _⟩; · omega
                          have hal8 : a % 8 = 0 := by
                            obtain ⟨p0', _, w0', hev0', hw0', hb0', hs0', hal0'⟩ := (hrun' 0 (by decide)).2 (mkE 0 hc0) (hmkE 0 hc0)
                            rcases hal0' with h | ⟨hal0, _⟩; · omega
                            have h0m := (hmem_sz _ hlay_orig).1 _ hvin' f_l' hf_l' (mkE 0 hc0) p0' _ w0' hev0' hw0'
                            simp only [Nat.cast_zero, zero_mul, sub_zero] at hs0'
                            have hw0p := w0'.bytes_pos
                            have : a = p0' := by rw [hs0', Int.emod_eq_of_lt h0m.1 (by omega)]
                            rw [this]; simpa [hr_bytes] using hal0
                          omega
                        rw [hpk_eq] at hldk
                        exact ⟨pk, hldk⟩
                      obtain ⟨_, hld0⟩ := hfm 0 (by decide) hc0
                      obtain ⟨_, hld1⟩ := hfm 1 (by decide) hc1
                      obtain ⟨_, hld2⟩ := hfm 2 (by decide) hc2
                      obtain ⟨_, hld3⟩ := hfm 3 (by decide) hc3
                      have hal8_nat : a.toNat % 8 = 0 := by
                        obtain ⟨p0', _, w0', hev0', hw0', _, hs0', hal0'⟩ := (hrun' 0 (by decide)).2 (mkE 0 hc0) (hmkE 0 hc0)
                        rcases hal0' with h | ⟨hal0, _⟩; · omega
                        have h0m := (hmem_sz _ hlay_orig).1 _ hvin' f_l' hf_l' (mkE 0 hc0) p0' _ w0' hev0' hw0'
                        simp only [Nat.cast_zero, zero_mul, sub_zero] at hs0'
                        have hw0p := w0'.bytes_pos
                        have : a = p0' := by rw [hs0', Int.emod_eq_of_lt h0m.1 (by omega)]
                        have hal8 : a % 8 = 0 := by rw [this]; simpa [hr_bytes] using hal0
                        omega
                      have hq_bf16 := load_quad_of_nums hcells hal8_nat (by simpa using hld0) hld1 hld2 hld3
                      rw [hld] at hq_bf16
                      simp only [Option.some.injEq, Val.pair.injEq, Val.num.injEq] at hq_bf16
                      exact ⟨hq_bf16.1.1.1, hq_bf16.1.2.1, hq_bf16.2.1.1, hq_bf16.2.2.1⟩
                    have hvw_ne : (sp.2.2.1 = 1) = false := by rw [show sp.2.2.1 = vw from rfl, hvw0]; decide
                    rcases hf_all with ⟨rfl, rfl, rfl, rfl⟩
                    simp only [getT, hvw_ne, Bool.false_eq_true, ↓reduceIte]
                    simp only [cast_eq] at hx0 hx1 hx2 hx3
                    rw [hx0, hx1, hx2, hx3]
                    exact hld
                  · rw [hvw1] at hview
                    dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
                    injection hview with hv_eq; subst hv_eq
                    let mkE (k : Nat) (hk : col0 + k < sz.D) :
                        (Shape.dim sz.B fun b => Shape.dim (sz.seqlen_q b) fun _ => Shape.dim sz.H fun _ => Shape.dim sz.D fun _ => Shape.scalar).Index :=
                      ⟨b, row, h, ⟨col0 + k, hk⟩, ()⟩
                    have hmkE : ∀ k (hk : col0 + k < sz.D),
                        (mkE k hk).toInts = bumpLast [(cid.y : ℤ), ((64 * cid.x + rowOff + t' / 8 : Nat) : ℤ), (cid.z : ℤ), (col0 : ℤ)] k := by
                      intro k hk
                      simp [mkE, bumpLast, Shape.Index.toInts, b, row, h, rowOff, sp, Nat.cast_add]
                    obtain ⟨f0, f1, f2, f3, x0, x1, x2, x3, hx0, hx1, hx2, hx3, hld⟩ :=
                      hquad (mkE 0 hc0) (mkE 1 hc1) (mkE 2 hc2) (mkE 3 hc3)
                        (hmkE 0 hc0) (hmkE 1 hc1) (hmkE 2 hc2) (hmkE 3 hc3)
                    dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
                      Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at,
                      GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, mkE] at hx0 hx1 hx2 hx3
                    rw [Spec.Lowering.srcValue_real] at hx0 hx1 hx2 hx3
                    simp only [Option.some.injEq, SrcValue.real.injEq] at hx0 hx1 hx2 hx3
                    have hf_all : f0 = .bf16 ∧ f1 = .bf16 ∧ f2 = .bf16 ∧ f3 = .bf16 := by
                      have htarget_bf16 : ∀ (offExpr : Layout.Expr) (p_a : ℤ) (target : SrcType),
                          eval binding params L M₀ (Layout.Expr.var "params.do_ptr" + offExpr) = some (.pointer p_a target) →
                          target = .float .bf16 := by
                        intro offExpr p_a target hev
                        dsimp only [Spec.Lowering.eval] at hev
                        cases h1 : srcVar binding params L "params.do_ptr" with
                        | none => simp [h1] at hev
                        | some v1 =>
                          rw [h1] at hev
                          cases h2 : eval binding params L M₀ offExpr with
                          | none => simp [h2] at hev
                          | some v2 =>
                            rw [h2] at hev
                            have hv1 : ∃ p0, v1 = .pointer p0 (.float .bf16) := by
                              lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at h1
                              cases hm : MemRead.intAt? L.param 472 .w64 with
                              | none => simp [hm] at h1
                              | some z => simp [hm] at h1; exact ⟨z, h1.symm⟩
                            obtain ⟨p0, rfl⟩ := hv1
                            cases v2 with
                            | int off => simp [SrcValue.add, SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.bf16] at hev; exact hev.2.symm
                            | _ => simp [SrcValue.add] at hev
                      unfold StructuralSummary.ReadEventLands at hread_land
                      rw [hrl] at hread_land
                      obtain ⟨view', hview', f_l', hf_l', idx', hidx', start', hstart', -, hrun'⟩ :=
                        (hread_land cid t' hgrid').2 0 (by rw [hr_loop_eq]; rfl) (by rw [hr_loop_eq]; exact hguard_holds) _ hlay_orig
                      have hvin' := List.mem_of_getElem? hview'
                      rw [hel_vw, hvw1] at hview'
                      dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview'
                      injection hview' with hv'; subst hv'
                      rw [hr_loop_eq, hidx_eval] at hidx'; cases hidx'
                      rw [hr_loop_eq, ha_ev] at hstart'; cases hstart'
                      have hfm : ∀ k (hk : k < 4) (hck : col0 + k < sz.D),
                          ∃ p_k : ℤ, MemRead.load M₀ (a.toNat + 2 * k) .w16 = some (.num .bf16 (i.dout b row h ⟨col0 + k, hck⟩ : ExtReal 𝕜)) := by
                        intro k hk hck
                        obtain ⟨pk, tk, wk, hevk, hwk, hbk, hsk, halk⟩ := (hrun' k hk).2 (mkE k hck) (hmkE k hck)
                        dsimp (config := { instances := true }) only [MemSpec.of, memSpec, Spec.TensorLayout.withBuffer,
                          Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
                          Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at,
                          GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα] at hevk
                        have htk := htarget_bf16 _ pk tk hevk
                        subst htk
                        have hwk_eq : wk = .w16 := by simp [SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.bf16] at hwk; exact hwk.symm
                        subst hwk_eq
                        have hsame := srcValue_same_of_loweredPre Structural.view_forms hpre hlay_orig hvin' hf_l' hevk (by
                          dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
                            Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at,
                            GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, mkE]
                          rw [Spec.Lowering.srcValue_real]; simp)
                        dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance,
                          Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at,
                          GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, mkE] at hsame
                        rw [Spec.Lowering.srcValue_real] at hsame
                        simp only [cast_eq] at hsame
                        have hldk := (load_of_same_float hwk hsame).2
                        have hinm := (hmem_sz _ hlay_orig).1 _ hvin' f_l' hf_l' (mkE k hck) pk (.float .bf16) .w16 hevk hwk
                        simp only [Width.bytes] at hinm hsk
                        have hpk_eq : pk.toNat = a.toNat + 2 * k := by
                          rcases halk with h | ⟨hal_r, _⟩; · omega
                          have hal8 : a % 8 = 0 := by
                            obtain ⟨p0', _, w0', hev0', hw0', hb0', hs0', hal0'⟩ := (hrun' 0 (by decide)).2 (mkE 0 hc0) (hmkE 0 hc0)
                            rcases hal0' with h | ⟨hal0, _⟩; · omega
                            have h0m := (hmem_sz _ hlay_orig).1 _ hvin' f_l' hf_l' (mkE 0 hc0) p0' _ w0' hev0' hw0'
                            simp only [Nat.cast_zero, zero_mul, sub_zero] at hs0'
                            have hw0p := w0'.bytes_pos
                            have : a = p0' := by rw [hs0', Int.emod_eq_of_lt h0m.1 (by omega)]
                            rw [this]; simpa [hr_bytes] using hal0
                          omega
                        rw [hpk_eq] at hldk
                        exact ⟨pk, hldk⟩
                      obtain ⟨_, hld0⟩ := hfm 0 (by decide) hc0
                      obtain ⟨_, hld1⟩ := hfm 1 (by decide) hc1
                      obtain ⟨_, hld2⟩ := hfm 2 (by decide) hc2
                      obtain ⟨_, hld3⟩ := hfm 3 (by decide) hc3
                      have hal8_nat : a.toNat % 8 = 0 := by
                        obtain ⟨p0', _, w0', hev0', hw0', _, hs0', hal0'⟩ := (hrun' 0 (by decide)).2 (mkE 0 hc0) (hmkE 0 hc0)
                        rcases hal0' with h | ⟨hal0, _⟩; · omega
                        have h0m := (hmem_sz _ hlay_orig).1 _ hvin' f_l' hf_l' (mkE 0 hc0) p0' _ w0' hev0' hw0'
                        simp only [Nat.cast_zero, zero_mul, sub_zero] at hs0'
                        have hw0p := w0'.bytes_pos
                        have : a = p0' := by rw [hs0', Int.emod_eq_of_lt h0m.1 (by omega)]
                        have hal8 : a % 8 = 0 := by rw [this]; simpa [hr_bytes] using hal0
                        omega
                      have hq_bf16 := load_quad_of_nums hcells hal8_nat (by simpa using hld0) hld1 hld2 hld3
                      rw [hld] at hq_bf16
                      simp only [Option.some.injEq, Val.pair.injEq, Val.num.injEq] at hq_bf16
                      exact ⟨hq_bf16.1.1.1, hq_bf16.1.2.1, hq_bf16.2.1.1, hq_bf16.2.2.1⟩
                    have hvw_eq : (sp.2.2.1 = 1) = true := by rw [show sp.2.2.1 = vw from rfl, hvw1]; decide
                    rcases hf_all with ⟨rfl, rfl, rfl, rfl⟩
                    simp only [getT, hvw_eq, ↓reduceIte]
                    simp only [cast_eq] at hx0 hx1 hx2 hx3
                    rw [hx0, hx1, hx2, hx3]
                    exact hld
                -- Connect `familyReadOf` to `M₀.load a.toNat .w64`!
                have hiter0 : exactVal env M₀ (.var (.iter 0)) = some (.int 0) := by
                  rw [exactVal_var, hbase _ rfl]; simp [writeBaseEnv, PtxSem.Symbolic.Reconstruct.Numerics.envAt]
                have hfam := exactVal_familyReadOf (env0 := env) (env := env) (d := fd) (tv := t') (kv := 0) (is := [(p : ℤ)])
                  hruns (EnvGlobalAgree.refl env) (List.mem_of_getElem? hfd_get) htid hiter0
                  (indexInts_singleton_const env (p : ℤ)) (by rw [hfd_idx]; rfl)
                rw [hfd_g, hfd_s, hfd_p, hfd_d, hfd_idx, hfd_body] at hfam
                rw [hfam]
                set envF := PtxSem.Symbolic.Reconstruct.Numerics.envAtIndices env 0 (t' : ℤ) 0 [Var.partIndex site 0] [(p : ℤ)]
                have hagree_base : base.evalVal envF M₀ = base.evalVal envR M₀ := by
                  refine evalVal_eq_of_envAgree_noPart (fun v hv hs hnp hni => ?_) hcall_base hnp_base
                  have hnot : (([Var.partIndex site 0]).zip [(p : ℤ)]).lookup v = none := by
                    simp only [List.zip, List.zipWith, List.lookup]
                    have hne : (v == Var.partIndex site 0) = false := beq_false_of_ne (hnp site 0)
                    simp [hne]
                  simp only [envF, PtxSem.Symbolic.Reconstruct.Numerics.envAtIndices, hnot, PtxSem.Symbolic.Reconstruct.Numerics.envAt, envR, cutIterEnv,
                    LoopSummary.envAt, cutThreadEnv, withCutVal]
                  by_cases h1 : v = .tid
                  · subst h1; simp [threadEnv]
                  · simp only [h1, ↓reduceIte]
                    have h2 : v ≠ .iter 0 := hni 0
                    simp only [h2, ↓reduceIte]
                    rw [hbase v hv]
                    simp only [writeBaseEnv, PtxSem.Symbolic.Reconstruct.Numerics.envAt, h1, h2, ↓reduceIte, cutThreadEnv, withCutVal]
                    cases v with
                    | tid => exact absurd rfl h1
                    | sreg sr => cases sr <;> simp [isThreadLocalSreg] at hs <;> simp [threadEnv, Launch.sreg]
                    | _ => rfl
                have hpv : exactVal envF M₀ (.var (.partIndex site 0)) = some (.int (p : ℤ)) := by
                  rw [exactVal_var]; simp [envF, PtxSem.Symbolic.Reconstruct.Numerics.envAtIndices, List.zip, List.zipWith, List.lookup]
                have hmul8 : exactVal envF M₀ (.app2 (.ibin .mulLo { basic := .u, width := .w64 })
                    (.var (.partIndex site 0)) (.const 8)) = some (.int ((8 * p : Nat) : ℤ)) := by
                  refine exactVal_app2_int rfl hpv (exactVal_const _ _ _) ?_
                  dsimp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map]
                  simp only [reduceCtorEq, ↓reduceIte]
                  congr 1; push_cast; omega
                have hbase_int : ∀ v, base.evalVal envR M₀ = some v → ∃ x : ℤ, v = .int x := by
                  intro v hv
                  dsimp only [base, fdBaseAddr] at hv
                  rcases fdIdx with _ | _ | _ | _ | _ | _ | _ | _ | fdIdx
                  · exact evalVal_ibin_add_is_int (a := .var (.param 472 .w64)) hv
                  · exact evalVal_ibin_add_is_int (a := .var (.param 112 .w64)) hv
                  · exact evalVal_ibin_add_is_int (a := .var (.param 472 .w64)) hv
                  · exact evalVal_ibin_add_is_int (a := .var (.param 112 .w64)) hv
                  · exact evalVal_ibin_add_is_int (a := .var (.param 472 .w64)) hv
                  · exact evalVal_ibin_add_is_int (a := .var (.param 112 .w64)) hv
                  · exact evalVal_ibin_add_is_int (a := .var (.param 472 .w64)) hv
                  · exact evalVal_ibin_add_is_int (a := .var (.param 112 .w64)) hv
                  · omega
                have haddr_F : exactVal envF M₀
                    (if isCol64 then
                      .app2 (.ibin .add { basic := .b, width := .w64 }) base
                        (.app2 (.ibin .add { basic := .u, width := .w64 }) (.const 128)
                          (.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (.var (.partIndex site 0)) (.const 8)))
                     else
                      .app2 (.ibin .add { basic := .s, width := .w64 }) base
                        (.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (.var (.partIndex site 0)) (.const 8))) =
                    some (.int a) := by
                  rw [hr_addr] at ha_ev
                  cases his : isCol64 with
                  | false =>
                    simp only [his, Bool.false_eq_true, ↓reduceIte] at ha_ev ⊢
                    rcases p with _ | _ | p
                    · simp only [beq_self_eq_true, ↓reduceIte] at ha_ev
                      have hbF : exactVal envF M₀ base = some (.int a) := by
                        rw [exactVal, readExp_of_noMathOps hnm_base, hagree_base]
                        exact evalVal_of_evalInt ha_ev
                      have hadd := exactVal_add_w64_val (bas := .s) hbF hmul8 (by omega) (by omega)
                      rwa [show (a + ((8 * 0 : Nat) : ℤ)) % 2 ^ 64 = a by
                        simp only [Nat.mul_zero, Nat.cast_zero, add_zero]; exact Int.emod_eq_of_lt ha0 halt] at hadd
                    · simp only [beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ha_ev
                      obtain ⟨x, hx, hxa⟩ := evalInt_add_b64_const_inv (by decide) (by decide) hbase_int ha_ev
                      have hbF : exactVal envF M₀ base = some (.int x) := by
                        rw [exactVal, readExp_of_noMathOps hnm_base, hagree_base]
                        exact evalVal_of_evalInt hx
                      have hadd := exactVal_add_w64_val (bas := .s) hbF hmul8 (by omega) (by omega)
                      rwa [show (x + ((8 * 1 : Nat) : ℤ)) % 2 ^ 64 = a by simpa using hxa] at hadd
                    · omega
                  | true =>
                    simp only [his, ↓reduceIte] at ha_ev ⊢
                    have h128p : exactVal envF M₀ (.app2 (.ibin .add { basic := .u, width := .w64 }) (.const 128)
                        (.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (.var (.partIndex site 0)) (.const 8))) =
                        some (.int ((128 + 8 * p : Nat) : ℤ)) := by
                      have h := exactVal_add_w64_val (bas := .u) (exactVal_const envF M₀ 128) hmul8 (by omega) (by omega)
                      rwa [show (128 + ((8 * p : Nat) : ℤ)) % 2 ^ 64 = ((128 + 8 * p : Nat) : ℤ) by
                        rw [Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; ring] at h
                    rcases p with _ | _ | p
                    · simp only [beq_self_eq_true, ↓reduceIte] at ha_ev
                      obtain ⟨x, hx, hxa⟩ := evalInt_add_b64_const_inv (by decide) (by decide) hbase_int ha_ev
                      have hbF : exactVal envF M₀ base = some (.int x) := by
                        rw [exactVal, readExp_of_noMathOps hnm_base, hagree_base]
                        exact evalVal_of_evalInt hx
                      have hadd := exactVal_add_w64_val (bas := .b) hbF h128p (by omega) (by omega)
                      rwa [show (x + ((128 + 8 * 0 : Nat) : ℤ)) % 2 ^ 64 = a by simpa using hxa] at hadd
                    · simp only [beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ha_ev
                      obtain ⟨y, hy, hya⟩ := evalInt_add_b64_const_inv (by decide) (by decide) (fun _ h => evalVal_ibin_add_is_int h) ha_ev
                      obtain ⟨x, hx, hxy⟩ := evalInt_add_b64_const_inv (by decide) (by decide) hbase_int hy
                      have hbF : exactVal envF M₀ base = some (.int x) := by
                        rw [exactVal, readExp_of_noMathOps hnm_base, hagree_base]
                        exact evalVal_of_evalInt hx
                      have hadd := exactVal_add_w64_val (bas := .b) hbF h128p (by omega) (by omega)
                      have hmod : (x + ((128 + 8 * 1 : Nat) : ℤ)) % 2 ^ 64 = a := by
                        rw [← hya, ← hxy, Int.add_emod ((x + 128) % 2 ^ 64), Int.emod_emod, ← Int.add_emod]
                        congr 1; push_cast; ring
                      rwa [hmod] at hadd
                    · omega
                rw [exactVal_initCell haddr_F ha0, hload_a]

/-! ## 5. Unified 16-Product Leaf Block Builder & Evaluator -/

private def rowColVal {sz : Sizes} (b : Fin sz.B) (h : Fin sz.H)
    (T : (b : Fin sz.B) → Tensor 𝕜 [sz.seqlen_q b, sz.H, sz.D]) (row col : Nat) : 𝕜 :=
  if hr : row < sz.seqlen_q b then if hc : col < sz.D then T b ⟨row, hr⟩ h ⟨col, hc⟩ else 0 else 0

private def mkWiden (lane : Bool) (x : SymTerm) : SymTerm :=
  if lane then .app2 (.ibin .and { basic := .b, width := .w32 }) x (.const 4294901760)
  else .app2 (.shl { basic := .b, width := .w32 }) x (.const 16)

private def mkHalf (half : Bool) (x : SymTerm) : SymTerm :=
  if half then .app1 (.hi .b64) x else .app1 (.lo .b64) x

private def mkFactorA (site : Nat) (tidExpr rg cg : SymTerm) (p : Nat) (half lane : Bool) : SymTerm :=
  let fr := SymTerm.app3 (.familyReadOf 0 site 0) tidExpr (.var (.iter 0)) (.app2 .idxCons (.const p) (.const 0))
  mkWiden lane (.app3 .selp rg (.const 0) (.app3 .selp cg (.const 0) (mkHalf half fr)))

private def mkFactorB (site : Nat) (tidExpr rg cg : SymTerm) (p : Nat) (half lane : Bool) : SymTerm :=
  let fr := SymTerm.app3 (.familyReadOf 0 site 0) tidExpr (.var (.iter 0)) (.app2 .idxCons (.const p) (.const 0))
  mkWiden lane (mkHalf half (.app3 .selp rg (.const 0) (.app3 .selp cg (.const 0) fr)))

private def fmaMod : FMods := { rnd := none, ftz := true, sat := false, approx := false, full := false }

private def mkDot16Term (sDoLo sOLo sDoHi sOHi : Nat) (tidExpr rgDo rgO cgLo cgHi : SymTerm) : SymTerm :=
  let pA (p : Nat) (h l : Bool) :=
    (mkFactorA sDoHi tidExpr rgDo cgHi p h l, mkFactorA sOHi tidExpr rgO cgHi p h l)
  let pB (p : Nat) (h l : Bool) :=
    (mkFactorB sDoLo tidExpr rgDo cgLo p h l, mkFactorB sOLo tidExpr rgO cgLo p h l)
  let pairs : List (SymTerm × SymTerm) :=
    [pA 1 true true, pA 1 true false, pA 1 false true, pA 1 false false,
     pA 0 true true, pA 0 true false, pA 0 false true, pA 0 false false,
     pB 1 true true, pB 1 true false, pB 1 false true, pB 1 false false,
     pB 0 true true, pB 0 true false, pB 0 false false]
  let base := pB 0 false true
  pairs.foldr (fun (a, b) acc => .app3 (.ffma fmaMod .f32) a b acc)
    (.app2 (.fbin .mul fmaMod .f32) base.1 base.2)

private theorem eval_factorA_or_B
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t mask : Nat}
    {fdIdx p : Nat} {tidExpr rg cg : SymTerm} {half lane : Bool}
    (cf : CoreFacts L M₀ sz)
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hM : MemIntFits M₀)
    (hcells : MemRead.CellsDisjoint M₀)
    (hspec : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hcuts : Structural.summary.CutValSatisfies L M₀ cuts)
    (hgrid : InGrid L Structural.summary.ntid cid t)
    (ht_mod : t % 8 = 0) (hmask : mask < 8)
    (hfd : fdIdx < 8) (hp : p < 2)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀)
    (htid : exactVal env M₀ tidExpr = some (.int ((t + mask : Nat) : ℤ)))
    (hrg : exactVal env M₀ rg = some (.int (if 64 * cid.x + (fdSpec fdIdx).2.2.2.1 + t / 8 ≥ sz.seqlen_q ⟨cid.y, by rw [← cf.hgy]; exact hgrid.2.1⟩ then 1 else 0)))
    (hcg : exactVal env M₀ cg = some (.int (if (if (fdSpec fdIdx).2.2.2.2 then 64 else 0) + 8 * mask ≥ sz.D then 1 else 0))) :
    let sp := fdSpec fdIdx
    let b : Fin sz.B := ⟨cid.y, by rw [← cf.hgy]; exact hgrid.2.1⟩
    let h : Fin sz.H := ⟨cid.z, by rw [← cf.hgz]; exact hgrid.2.2.1⟩
    let row : Nat := 64 * cid.x + sp.2.2.2.1 + t / 8
    let col : Nat := (if sp.2.2.2.2 then 64 else 0) + 8 * mask + 4 * p + (if half then 2 else 0) + (if lane then 1 else 0)
    let expected : 𝕜 := if sp.2.2.1 = 1 then rowColVal b h i.dout row col else rowColVal b h i.o row col
    (∃ r : Val 𝕜, exactVal env M₀ (mkFactorA sp.1 tidExpr rg cg p half lane) = some r ∧
      FP.ofVal .fp32 r = some (expected : ExtReal 𝕜)) ∧
    (∃ r : Val 𝕜, exactVal env M₀ (mkFactorB sp.1 tidExpr rg cg p half lane) = some r ∧
      FP.ofVal .fp32 r = some (expected : ExtReal 𝕜)) := by
  intro sp b h row col expected
  have ht_lt : t < 256 := by simpa [show Structural.summary.ntid = 256 from rfl] using hgrid.2.2.2
  have ht'_lt : t + mask < 256 := by omega
  have ht'_div : (t + mask) / 8 = t / 8 := by omega
  have ht'_mod : (t + mask) % 8 = mask := by omega
  have hwid_zero : ∀ {u : SymTerm}, exactVal env M₀ u = some (.int 0) →
      ∃ r : Val 𝕜, exactVal env M₀ (mkWiden lane u) = some r ∧ FP.ofVal .fp32 r = some ((0 : 𝕜) : ExtReal 𝕜) := by
    intro u hu
    cases lane
    · exact exactVal_bf16x2_shl_lo hu (Or.inr ⟨rfl, rfl⟩)
    · exact exactVal_bf16x2_and_hi hu (Or.inr ⟨rfl, rfl⟩)
  by_cases hrow : row < sz.seqlen_q b
  · have hrow_fd : 64 * cid.x + (fdSpec fdIdx).2.2.2.1 + t / 8 < sz.seqlen_q b := hrow
    have hrg0 : exactVal env M₀ rg = some (.int 0) := by
      rw [hrg]; simp only [show ¬ (64 * cid.x + (fdSpec fdIdx).2.2.2.1 + t / 8 ≥ sz.seqlen_q ⟨cid.y, by rw [← cf.hgy]; exact hgrid.2.1⟩) by exact fun hge => hrow_fd.not_ge hge, ↓reduceIte]
    by_cases hcol : (if sp.2.2.2.2 then 64 else 0) + 8 * mask < sz.D
    · have hcol_fd : (if (fdSpec fdIdx).2.2.2.2 then 64 else 0) + 8 * mask < sz.D := hcol
      have hcg0 : exactVal env M₀ cg = some (.int 0) := by
        rw [hcg]; simp only [show ¬ ((if (fdSpec fdIdx).2.2.2.2 then 64 else 0) + 8 * mask ≥ sz.D) by omega, ↓reduceIte]
      have hfq := eval_family_read_quad (t' := t + mask) (fdIdx := fdIdx) (p := p)
        cf hL hM hcells hspec hpre hcuts hgrid ht'_lt hfd hp hbase hruns htid
        (by rwa [ht'_div]) (by rwa [ht'_mod])
      simp only [ht'_div, ht'_mod] at hfq
      have hcol_lt : col < sz.D := by
        dsimp only [col, sp]; have := cf.hD_bounds
        cases h64 : (fdSpec fdIdx).2.2.2.2 <;> cases half <;> cases lane <;>
          simp only [h64, Bool.false_eq_true, ↓reduceIte] at hcol_fd ⊢ <;> omega
      have hhalf_eq : ∀ {fr_val : SymTerm},
          exactVal env M₀ fr_val = exactVal env M₀ (.app3 (.familyReadOf 0 sp.1 0) tidExpr (.var (.iter 0)) (.app2 .idxCons (.const p) (.const 0))) →
          ∃ r : Val 𝕜, exactVal env M₀ (mkWiden lane (mkHalf half fr_val)) = some r ∧
            FP.ofVal .fp32 r = some (expected : ExtReal 𝕜) := by
        intro fr_val hfr_eq
        rw [hfq] at hfr_eq
        cases half
        · have hlo := exactVal_lo_b64 hfr_eq
          cases lane
          · obtain ⟨r, hr, hfp⟩ := exactVal_bf16x2_shl_lo hlo (Or.inl ⟨_, rfl⟩)
            refine ⟨r, hr, ?_⟩
            rw [hfp]; congr 1
            simp only [expected, rowColVal, hrow, hcol_lt, ↓reduceDIte]
            split_ifs <;> simp only [WithTop.coe_eq_coe, WithBot.coe_eq_coe] <;> congr 1 <;> (ext; dsimp only [col, sp]; simp_all)
          · obtain ⟨r, hr, hfp⟩ := exactVal_bf16x2_and_hi hlo (Or.inl ⟨_, rfl⟩)
            refine ⟨r, hr, ?_⟩
            rw [hfp]; congr 1
            simp only [expected, rowColVal, hrow, hcol_lt, ↓reduceDIte]
            split_ifs <;> simp only [WithTop.coe_eq_coe, WithBot.coe_eq_coe] <;> congr 1 <;> (ext; dsimp only [col, sp]; simp_all)
        · have hhi := exactVal_hi_b64 hfr_eq
          cases lane
          · obtain ⟨r, hr, hfp⟩ := exactVal_bf16x2_shl_lo hhi (Or.inl ⟨_, rfl⟩)
            refine ⟨r, hr, ?_⟩
            rw [hfp]; congr 1
            simp only [expected, rowColVal, hrow, hcol_lt, ↓reduceDIte]
            split_ifs <;> simp only [WithTop.coe_eq_coe, WithBot.coe_eq_coe] <;> congr 1 <;> (ext; dsimp only [col, sp]; simp_all)
          · obtain ⟨r, hr, hfp⟩ := exactVal_bf16x2_and_hi hhi (Or.inl ⟨_, rfl⟩)
            refine ⟨r, hr, ?_⟩
            rw [hfp]; congr 1
            simp only [expected, rowColVal, hrow, hcol_lt, ↓reduceDIte]
            split_ifs <;> simp only [WithTop.coe_eq_coe, WithBot.coe_eq_coe] <;> congr 1 <;> (ext; dsimp only [col, sp]; simp_all)
      constructor
      · unfold mkFactorA
        have hsel_eq : exactVal env M₀ (.app3 .selp rg (.const 0) (.app3 .selp cg (.const 0)
            (mkHalf half (.app3 (.familyReadOf 0 sp.1 0) tidExpr (.var (.iter 0)) (.app2 .idxCons (.const p) (.const 0)))))) =
            exactVal env M₀ (mkHalf half (.app3 (.familyReadOf 0 sp.1 0) tidExpr (.var (.iter 0)) (.app2 .idxCons (.const p) (.const 0)))) := by
          rw [exactVal_selp_false hrg0 (by decide), exactVal_selp_false hcg0 (by decide)]
        have hwid_congr : ∀ {u1 u2 : SymTerm}, exactVal env M₀ u1 = exactVal env M₀ u2 →
            exactVal env M₀ (mkWiden lane u1) = exactVal env M₀ (mkWiden lane u2) := by
          intro u1 u2 hu
          cases lane
          · simp only [mkWiden, Bool.false_eq_true, ↓reduceIte, exactVal]
            rw [readExp_of_readsMath_false rfl, readExp_of_readsMath_false rfl]
            simp only [readExpChildren, SymTerm.evalVal]
            rw [show u1.readExp.evalVal env M₀ = u2.readExp.evalVal env M₀ from hu]
          · simp only [mkWiden, ↓reduceIte, exactVal]
            rw [readExp_of_readsMath_false rfl, readExp_of_readsMath_false rfl]
            simp only [readExpChildren, SymTerm.evalVal]
            rw [show u1.readExp.evalVal env M₀ = u2.readExp.evalVal env M₀ from hu]
        rw [hwid_congr hsel_eq]
        exact hhalf_eq rfl
      · unfold mkFactorB
        exact hhalf_eq (by rw [exactVal_selp_false hrg0 (by decide), exactVal_selp_false hcg0 (by decide)])
    · have hcol_nfd : ¬ ((if (fdSpec fdIdx).2.2.2.2 then 64 else 0) + 8 * mask < sz.D) := hcol
      have hcg1 : exactVal env M₀ cg = some (.int 1) := by
        rw [hcg]; simp only [show (if (fdSpec fdIdx).2.2.2.2 then 64 else 0) + 8 * mask ≥ sz.D by omega, ↓reduceIte]
      have hexp0 : expected = 0 := by
        have hcol_ge : ¬ col < sz.D := by cases half <;> cases lane <;> dsimp [col] <;> omega
        simp [expected, rowColVal, hcol_ge]
      rw [hexp0]
      constructor
      · unfold mkFactorA
        exact hwid_zero (by rw [exactVal_selp_false hrg0 (by decide), exactVal_selp_true hcg1]; rfl)
      · unfold mkFactorB
        have hz : exactVal env M₀ (mkHalf half (.app3 .selp rg (.const 0) (.app3 .selp cg (.const 0)
            (.app3 (.familyReadOf 0 sp.1 0) tidExpr (.var (.iter 0)) (.app2 .idxCons (.const p) (.const 0)))))) = some (.int 0) := by
          have hs0 : exactVal env M₀ (.app3 .selp rg (.const 0) (.app3 .selp cg (.const 0)
              (.app3 (.familyReadOf 0 sp.1 0) tidExpr (.var (.iter 0)) (.app2 .idxCons (.const p) (.const 0))))) = some (.int 0) := by
            rw [exactVal_selp_false hrg0 (by decide), exactVal_selp_true hcg1]; rfl
          cases half
          · exact exactVal_lo_b64_int_zero hs0
          · exact exactVal_hi_b64_int_zero hs0
        exact hwid_zero hz
  · have hrow_nfd : ¬ (64 * cid.x + (fdSpec fdIdx).2.2.2.1 + t / 8 < sz.seqlen_q b) := hrow
    have hrg1 : exactVal env M₀ rg = some (.int 1) := by
      rw [hrg]; simp only [show 64 * cid.x + (fdSpec fdIdx).2.2.2.1 + t / 8 ≥ sz.seqlen_q ⟨cid.y, by rw [← cf.hgy]; exact hgrid.2.1⟩ by exact Nat.le_of_not_lt hrow_nfd, ↓reduceIte]
    have hexp0 : expected = 0 := by simp [expected, rowColVal, hrow]
    rw [hexp0]
    constructor
    · unfold mkFactorA
      exact hwid_zero (by rw [exactVal_selp_true hrg1]; rfl)
    · unfold mkFactorB
      have hz : exactVal env M₀ (mkHalf half (.app3 .selp rg (.const 0) (.app3 .selp cg (.const 0)
          (.app3 (.familyReadOf 0 sp.1 0) tidExpr (.var (.iter 0)) (.app2 .idxCons (.const p) (.const 0)))))) = some (.int 0) := by
        have hs0 : exactVal env M₀ (.app3 .selp rg (.const 0) (.app3 .selp cg (.const 0)
            (.app3 (.familyReadOf 0 sp.1 0) tidExpr (.var (.iter 0)) (.app2 .idxCons (.const p) (.const 0))))) = some (.int 0) := by
          rw [exactVal_selp_true hrg1]; rfl
        cases half
        · exact exactVal_lo_b64_int_zero hs0
        · exact exactVal_hi_b64_int_zero hs0
      exact hwid_zero hz

private theorem eval_dot16_block
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t mask : Nat}
    {fdDoLo fdOLo fdDoHi fdOHi rowOff : Nat} {tidExpr rgDo rgO cgLo cgHi : SymTerm}
    (cf : CoreFacts L M₀ sz)
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hM : MemIntFits M₀)
    (hcells : MemRead.CellsDisjoint M₀)
    (hspec : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hcuts : Structural.summary.CutValSatisfies L M₀ cuts)
    (hgrid : InGrid L Structural.summary.ntid cid t)
    (ht_mod : t % 8 = 0) (hmask : mask < 8)
    (hfd0 : fdDoLo < 8) (hfd1 : fdOLo < 8) (hfd2 : fdDoHi < 8) (hfd3 : fdOHi < 8)
    (hsp0 : (fdSpec fdDoLo).2.2 = (1, rowOff, false))
    (hsp1 : (fdSpec fdOLo).2.2  = (0, rowOff, false))
    (hsp2 : (fdSpec fdDoHi).2.2 = (1, rowOff, true))
    (hsp3 : (fdSpec fdOHi).2.2  = (0, rowOff, true))
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀)
    (htid : exactVal env M₀ tidExpr = some (.int ((t + mask : Nat) : ℤ)))
    (hrgDo : exactVal env M₀ rgDo = some (.int (if 64 * cid.x + rowOff + t / 8 ≥ sz.seqlen_q ⟨cid.y, by rw [← cf.hgy]; exact hgrid.2.1⟩ then 1 else 0)))
    (hrgO : exactVal env M₀ rgO = some (.int (if 64 * cid.x + rowOff + t / 8 ≥ sz.seqlen_q ⟨cid.y, by rw [← cf.hgy]; exact hgrid.2.1⟩ then 1 else 0)))
    (hcgLo : exactVal env M₀ cgLo = some (.int (if 8 * mask ≥ sz.D then 1 else 0)))
    (hcgHi : exactVal env M₀ cgHi = some (.int (if 64 + 8 * mask ≥ sz.D then 1 else 0))) :
    let b : Fin sz.B := ⟨cid.y, by rw [← cf.hgy]; exact hgrid.2.1⟩
    let h : Fin sz.H := ⟨cid.z, by rw [← cf.hgz]; exact hgrid.2.2.1⟩
    let row : Nat := 64 * cid.x + rowOff + t / 8
    let prod (c : Nat) : 𝕜 := rowColVal b h i.dout row c * rowColVal b h i.o row c
    exactVal env M₀ (mkDot16Term (fdSpec fdDoLo).1 (fdSpec fdOLo).1 (fdSpec fdDoHi).1 (fdSpec fdOHi).1 tidExpr rgDo rgO cgLo cgHi) =
      some (.num .fp32 (((∑ c ∈ Finset.range 8, (prod (8 * mask + c) + prod (64 + 8 * mask + c)) : 𝕜) : ExtReal 𝕜))) := by
  intro b h row prod
  have hDoLo : ∀ (p : Nat) (hp : p < 2) (hl ln : Bool),
      ∃ r, exactVal env M₀ (mkFactorB (fdSpec fdDoLo).1 tidExpr rgDo cgLo p hl ln) = some r ∧
        FP.ofVal .fp32 r = some ((rowColVal b h i.dout row (8 * mask + 4 * p + (if hl then 2 else 0) + (if ln then 1 else 0)) : 𝕜) : ExtReal 𝕜) := by
    intro p hp hl ln
    have hq := (eval_factorA_or_B (fdIdx := fdDoLo) (p := p) (half := hl) (lane := ln)
      cf hL hM hcells hspec hpre hcuts hgrid ht_mod hmask hfd0 hp hbase hruns htid
      (by simpa [hsp0] using hrgDo) (by simpa [hsp0] using hcgLo)).2
    simpa [hsp0] using hq
  have hOLo : ∀ (p : Nat) (hp : p < 2) (hl ln : Bool),
      ∃ r, exactVal env M₀ (mkFactorB (fdSpec fdOLo).1 tidExpr rgO cgLo p hl ln) = some r ∧
        FP.ofVal .fp32 r = some ((rowColVal b h i.o row (8 * mask + 4 * p + (if hl then 2 else 0) + (if ln then 1 else 0)) : 𝕜) : ExtReal 𝕜) := by
    intro p hp hl ln
    have hq := (eval_factorA_or_B (fdIdx := fdOLo) (p := p) (half := hl) (lane := ln)
      cf hL hM hcells hspec hpre hcuts hgrid ht_mod hmask hfd1 hp hbase hruns htid
      (by simpa [hsp1] using hrgO) (by simpa [hsp1] using hcgLo)).2
    simpa [hsp1] using hq
  have hDoHi : ∀ (p : Nat) (hp : p < 2) (hl ln : Bool),
      ∃ r, exactVal env M₀ (mkFactorA (fdSpec fdDoHi).1 tidExpr rgDo cgHi p hl ln) = some r ∧
        FP.ofVal .fp32 r = some ((rowColVal b h i.dout row (64 + 8 * mask + 4 * p + (if hl then 2 else 0) + (if ln then 1 else 0)) : 𝕜) : ExtReal 𝕜) := by
    intro p hp hl ln
    have hq := (eval_factorA_or_B (fdIdx := fdDoHi) (p := p) (half := hl) (lane := ln)
      cf hL hM hcells hspec hpre hcuts hgrid ht_mod hmask hfd2 hp hbase hruns htid
      (by simpa [hsp2] using hrgDo) (by simpa [hsp2] using hcgHi)).1
    simpa [hsp2] using hq
  have hOHi : ∀ (p : Nat) (hp : p < 2) (hl ln : Bool),
      ∃ r, exactVal env M₀ (mkFactorA (fdSpec fdOHi).1 tidExpr rgO cgHi p hl ln) = some r ∧
        FP.ofVal .fp32 r = some ((rowColVal b h i.o row (64 + 8 * mask + 4 * p + (if hl then 2 else 0) + (if ln then 1 else 0)) : 𝕜) : ExtReal 𝕜) := by
    intro p hp hl ln
    have hq := (eval_factorA_or_B (fdIdx := fdOHi) (p := p) (half := hl) (lane := ln)
      cf hL hM hcells hspec hpre hcuts hgrid ht_mod hmask hfd3 hp hbase hruns htid
      (by simpa [hsp3] using hrgO) (by simpa [hsp3] using hcgHi)).1
    simpa [hsp3] using hq
  have hmul : ∀ {a b_t : SymTerm} {va vb : Val 𝕜} {xa xb : 𝕜},
      readsMath (.app2 (.fbin .mul fmaMod .f32) a b_t) = false →
      exactVal env M₀ a = some va → exactVal env M₀ b_t = some vb →
      FP.ofVal .fp32 va = some (xa : ExtReal 𝕜) → FP.ofVal .fp32 vb = some (xb : ExtReal 𝕜) →
      exactVal env M₀ (.app2 (.fbin .mul fmaMod .f32) a b_t) = some (.num .fp32 ((xa * xb : 𝕜) : ExtReal 𝕜)) :=
    fun hrm ha hb hxa hxb => exactVal_fbin_mul_f32 hrm rfl ha hb hxa hxb
  have hfma : ∀ {a b_t c : SymTerm} {va vb : Val 𝕜} {xa xb xc : 𝕜},
      readsMath (.app3 (.ffma fmaMod .f32) a b_t c) = false →
      exactVal env M₀ a = some va → exactVal env M₀ b_t = some vb →
      exactVal env M₀ c = some (.num .fp32 (xc : ExtReal 𝕜)) →
      FP.ofVal .fp32 va = some (xa : ExtReal 𝕜) → FP.ofVal .fp32 vb = some (xb : ExtReal 𝕜) →
      exactVal env M₀ (.app3 (.ffma fmaMod .f32) a b_t c) = some (.num .fp32 ((xa * xb + xc : 𝕜) : ExtReal 𝕜)) :=
    fun hrm ha hb hc hxa hxb => exactVal_ffma_f32 hrm rfl ha hb hc hxa hxb rfl
  obtain ⟨_, ha0, hfa0⟩ := hDoLo 0 (by decide) false true
  obtain ⟨_, hb0, hfb0⟩ := hOLo  0 (by decide) false true
  obtain ⟨_, ha1, hfa1⟩ := hDoLo 0 (by decide) false false
  obtain ⟨_, hb1, hfb1⟩ := hOLo  0 (by decide) false false
  obtain ⟨_, ha2, hfa2⟩ := hDoLo 0 (by decide) true  false
  obtain ⟨_, hb2, hfb2⟩ := hOLo  0 (by decide) true  false
  obtain ⟨_, ha3, hfa3⟩ := hDoLo 0 (by decide) true  true
  obtain ⟨_, hb3, hfb3⟩ := hOLo  0 (by decide) true  true
  obtain ⟨_, ha4, hfa4⟩ := hDoLo 1 (by decide) false false
  obtain ⟨_, hb4, hfb4⟩ := hOLo  1 (by decide) false false
  obtain ⟨_, ha5, hfa5⟩ := hDoLo 1 (by decide) false true
  obtain ⟨_, hb5, hfb5⟩ := hOLo  1 (by decide) false true
  obtain ⟨_, ha6, hfa6⟩ := hDoLo 1 (by decide) true  false
  obtain ⟨_, hb6, hfb6⟩ := hOLo  1 (by decide) true  false
  obtain ⟨_, ha7, hfa7⟩ := hDoLo 1 (by decide) true  true
  obtain ⟨_, hb7, hfb7⟩ := hOLo  1 (by decide) true  true
  obtain ⟨_, ha8, hfa8⟩ := hDoHi 0 (by decide) false false
  obtain ⟨_, hb8, hfb8⟩ := hOHi  0 (by decide) false false
  obtain ⟨_, ha9, hfa9⟩ := hDoHi 0 (by decide) false true
  obtain ⟨_, hb9, hfb9⟩ := hOHi  0 (by decide) false true
  obtain ⟨_, ha10, hfa10⟩ := hDoHi 0 (by decide) true  false
  obtain ⟨_, hb10, hfb10⟩ := hOHi  0 (by decide) true  false
  obtain ⟨_, ha11, hfa11⟩ := hDoHi 0 (by decide) true  true
  obtain ⟨_, hb11, hfb11⟩ := hOHi  0 (by decide) true  true
  obtain ⟨_, ha12, hfa12⟩ := hDoHi 1 (by decide) false false
  obtain ⟨_, hb12, hfb12⟩ := hOHi  1 (by decide) false false
  obtain ⟨_, ha13, hfa13⟩ := hDoHi 1 (by decide) false true
  obtain ⟨_, hb13, hfb13⟩ := hOHi  1 (by decide) false true
  obtain ⟨_, ha14, hfa14⟩ := hDoHi 1 (by decide) true  false
  obtain ⟨_, hb14, hfb14⟩ := hOHi  1 (by decide) true  false
  obtain ⟨_, ha15, hfa15⟩ := hDoHi 1 (by decide) true  true
  obtain ⟨_, hb15, hfb15⟩ := hOHi  1 (by decide) true  true
  have s0  := hmul rfl ha0 hb0 hfa0 hfb0
  have s1  := hfma rfl ha1 hb1 s0 hfa1 hfb1
  have s2  := hfma rfl ha2 hb2 s1 hfa2 hfb2
  have s3  := hfma rfl ha3 hb3 s2 hfa3 hfb3
  have s4  := hfma rfl ha4 hb4 s3 hfa4 hfb4
  have s5  := hfma rfl ha5 hb5 s4 hfa5 hfb5
  have s6  := hfma rfl ha6 hb6 s5 hfa6 hfb6
  have s7  := hfma rfl ha7 hb7 s6 hfa7 hfb7
  have s8  := hfma rfl ha8 hb8 s7 hfa8 hfb8
  have s9  := hfma rfl ha9 hb9 s8 hfa9 hfb9
  have s10 := hfma rfl ha10 hb10 s9 hfa10 hfb10
  have s11 := hfma rfl ha11 hb11 s10 hfa11 hfb11
  have s12 := hfma rfl ha12 hb12 s11 hfa12 hfb12
  have s13 := hfma rfl ha13 hb13 s12 hfa13 hfb13
  have s14 := hfma rfl ha14 hb14 s13 hfa14 hfb14
  have s15 := hfma rfl ha15 hb15 s14 hfa15 hfb15
  change exactVal env M₀ _ = _
  dsimp only [mkDot16Term, List.foldr]
  rw [s15]
  simp only [Option.some.injEq, Val.num.injEq, true_and, WithTop.coe_eq_coe, WithBot.coe_eq_coe,
    Finset.sum_range_succ, Finset.sum_range_zero, prod, Bool.false_eq_true, ↓reduceIte,
    Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul]
  ring

/-! ## 6. Reflective Guard/Tid Checks, 8-Leaf Reduction, & Final `AllFinalValuesUnder` Theorem -/

private def checkRowGuard (rowOff : Nat) (rg : SymTerm) : Bool :=
  match rg with
  | .app2 (.setp .ge { basic := .s, width := .w32 }) lhs rhs =>
    (symEq rhs Numerics.t_33 || symEq rhs Numerics.t_247) &&
    (List.range 32).all fun w =>
      evalPureIntOver (fun v => if v == .tid then some ((8 * w : Nat) : ℤ) else none) (fun _ => none) lhs ==
        some ((w + rowOff : Nat) : ℤ)
  | _ => false

private def checkColGuard (colVal : Nat) (cg : SymTerm) : Bool :=
  match cg with
  | .app2 (.setp .ge { basic := .s, width := .w32 }) lhs rhs =>
    symEq rhs (.var (.param 192 .w32)) &&
    (List.range 32).all fun w =>
      evalPureIntOver (fun v => if v == .tid then some ((8 * w : Nat) : ℤ) else none) (fun _ => none) lhs ==
        some (colVal : ℤ)
  | _ => false

private def checkTidMask (mask : Nat) (tidE : SymTerm) : Bool :=
  (List.range 32).all fun w =>
    evalPureIntOver (fun v => if v == .tid then some ((8 * w : Nat) : ℤ) else none) (fun _ => none) tidE ==
      some ((8 * w + mask : Nat) : ℤ)

private theorem eval_of_checkRowGuard {cuts : CutVal} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {cid : Dim3} {t rowOff : Nat} {env : Var → Option (Val 𝕜)} {rg : SymTerm}
    (cf : CoreFacts L M₀ sz)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (ht : t < 256) (ht_mod : t % 8 = 0)
    (hrow_ge : 64 * cid.x < sz.seqlen_q ⟨cid.y, hcy⟩) (hroff : rowOff ≤ 32)
    (hchk : checkRowGuard rowOff rg = true) :
    exactVal env M₀ rg = some (.int (if 64 * cid.x + rowOff + t / 8 ≥ sz.seqlen_q ⟨cid.y, hcy⟩ then 1 else 0)) := by
  unfold checkRowGuard at hchk
  cases hrg : rg with
  | app2 f2 lhs rhs =>
    rw [hrg] at hchk
    cases f2 with
    | setp cmp ty =>
      cases cmp with
      | ge =>
        cases ty with
        | mk bas w =>
          cases bas with
          | s =>
            cases w with
            | w32 =>
              dsimp only at hchk
              simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
              obtain ⟨hrhs_or, hall⟩ := hchk
              have hw_lt : t / 8 < 32 := by omega
              have hw_ev := beq_iff_eq.mp (List.all_eq_true.mp hall (t / 8) (List.mem_range.mpr hw_lt))
              have h8w : 8 * (t / 8) = t := by omega
              rw [h8w] at hw_ev
              have htid_env : env .tid = some (.int t) := by
                rw [hbase _ rfl]; simp [writeBaseEnv, PtxSem.Symbolic.Reconstruct.Numerics.envAt]
              have hv_tid : ∀ v z, (if v == .tid then some (t : ℤ) else none) = some z → env v = some (.int z) := by
                intro v z h; split_ifs at h with hv; cases h; rw [beq_iff_eq.mp hv]; exact htid_env
              have hlhs := exactVal_of_evalPureIntOver (M₀ := M₀) hv_tid (fun _ _ h => by cases h) hw_ev
              have hcta : ∀ v : Var, v ≠ .iter 0 → isCallTableVar v = false → isThreadLocalSreg v = false →
                  env v = cutIterEnv cuts L cid t none 0 v := by
                intro v hne hv hs; rw [hbase v hv]; simp only [writeBaseEnv, PtxSem.Symbolic.Reconstruct.Numerics.envAt, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal]
                by_cases h1 : v = .tid
                · subst h1; simp [threadEnv]
                · simp [h1, hne]
              have ht_all := eval_t0_t30_t32 cf hcta hcx hcy
              have hrhs_val : exactVal env M₀ rhs = some (.int (((sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) - (64 * cid.x : ℤ)) % 2 ^ 32)) := by
                rcases hrhs_or with hr32 | hr246
                · rw [symEq_eq hr32]; exact ht_all.2.2.1
                · rw [symEq_eq hr246]; exact ht_all.2.2.2.2.2
              have hseq_lt31 : (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) < 2 ^ 31 := by
                by_cases hcu : paramInt L 224 .w64 = 0
                · rw [(cf.h_seqq ⟨cid.y, hcy⟩).1 hcu]; exact cf.hlq.2
                · obtain ⟨_, _, _, _, _, _, _, hle, _⟩ := (cf.h_seqq ⟨cid.y, hcy⟩).2 hcu; omega
              have hdiff_nn : 0 ≤ (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) - 64 * cid.x := by omega
              have hdiff_lt : (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) - 64 * cid.x < 2 ^ 31 := by omega
              rw [Int.emod_eq_of_lt hdiff_nn (by omega)] at hrhs_val
              have h := exactVal_setp_s32 (c := .ge) hlhs hrhs_val (Nat.cast_nonneg _) (by omega) hdiff_nn hdiff_lt
              have hiff : ((sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) - 64 * cid.x ≤ ((t / 8 + rowOff : Nat) : ℤ)) ↔
                  (64 * cid.x + rowOff + t / 8 ≥ sz.seqlen_q ⟨cid.y, hcy⟩) := by omega
              simp only [Cmp.eval, decide_eq_true_eq, hiff] at h
              exact h
            | _ => simp at hchk
          | _ => simp at hchk
      | _ => simp at hchk
    | _ => simp at hchk
  | _ => simp [hrg] at hchk

private theorem eval_of_checkColGuard {cuts : CutVal} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {cid : Dim3} {t colVal : Nat} {env : Var → Option (Val 𝕜)} {cg : SymTerm}
    (cf : CoreFacts L M₀ sz)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (ht : t < 256) (ht_mod : t % 8 = 0) (hcol_lt : colVal < 256)
    (hchk : checkColGuard colVal cg = true) :
    exactVal env M₀ cg = some (.int (if colVal ≥ sz.D then 1 else 0)) := by
  unfold checkColGuard at hchk
  cases hcg : cg with
  | app2 f2 lhs rhs =>
    rw [hcg] at hchk
    cases f2 with
    | setp cmp ty =>
      cases cmp with
      | ge =>
        cases ty with
        | mk bas w =>
          cases bas with
          | s =>
            cases w with
            | w32 =>
              dsimp only at hchk
              simp only [Bool.and_eq_true] at hchk
              obtain ⟨hrhs_b, hall⟩ := hchk
              have hrhs := symEq_eq hrhs_b; subst hrhs
              have hw_ev := beq_iff_eq.mp (List.all_eq_true.mp hall (t / 8) (List.mem_range.mpr (by omega)))
              rw [show 8 * (t / 8) = t by omega] at hw_ev
              have htid_env : env .tid = some (.int t) := by
                rw [hbase _ rfl]; simp [writeBaseEnv, PtxSem.Symbolic.Reconstruct.Numerics.envAt]
              have hv_tid : ∀ v z, (if v == .tid then some (t : ℤ) else none) = some z → env v = some (.int z) := by
                intro v z h; split_ifs at h with hv; cases h; rw [beq_iff_eq.mp hv]; exact htid_env
              have hlhs := exactVal_of_evalPureIntOver (M₀ := M₀) hv_tid (fun _ _ h => by cases h) hw_ev
              have hp192 : exactVal env M₀ (.var (.param 192 .w32)) = some (.int (sz.D : ℤ)) := by
                rw [exactVal_var, hbase _ rfl]; simp [writeBaseEnv, PtxSem.Symbolic.Reconstruct.Numerics.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_192, cf.hD]
              have := cf.hD_bounds
              have h := exactVal_setp_s32 (c := .ge) hlhs hp192 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega)
              have hiff : ((sz.D : ℤ) ≤ (colVal : ℤ)) ↔ (colVal ≥ sz.D) := by omega
              simpa [Cmp.eval, hiff] using h
            | _ => simp at hchk
          | _ => simp at hchk
      | _ => simp at hchk
    | _ => simp at hchk
  | _ => simp [hcg] at hchk

private theorem eval_of_checkTidMask {cuts : CutVal} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {cid : Dim3} {t mask : Nat} {env : Var → Option (Val 𝕜)} {tidE : SymTerm}
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (ht : t < 256) (ht_mod : t % 8 = 0)
    (hchk : checkTidMask mask tidE = true) :
    exactVal env M₀ tidE = some (.int ((t + mask : Nat) : ℤ)) := by
  have hw_ev := beq_iff_eq.mp (List.all_eq_true.mp hchk (t / 8) (List.mem_range.mpr (by omega)))
  rw [show 8 * (t / 8) = t by omega] at hw_ev
  have htid_env : env .tid = some (.int t) := by
    rw [hbase _ rfl]; simp [writeBaseEnv, PtxSem.Symbolic.Reconstruct.Numerics.envAt]
  have hv_tid : ∀ v z, (if v == .tid then some (t : ℤ) else none) = some z → env v = some (.int z) := by
    intro v z h; split_ifs at h with hv; cases h; rw [beq_iff_eq.mp hv]; exact htid_env
  exact exactVal_of_evalPureIntOver (M₀ := M₀) hv_tid (fun _ _ h => by cases h) hw_ev

private theorem leaf_w0_0 : Numerics.t_136 = mkDot16Term 142 201 149 208 (.var .tid) Numerics.t_34 Numerics.t_43 Numerics.t_84 Numerics.t_35 := rfl
private theorem leaf_w0_1 : Numerics.t_242 = mkDot16Term 142 201 149 208 Numerics.t_138 Numerics.t_141 Numerics.t_150 Numerics.t_190 Numerics.t_143 := rfl
private theorem leaf_w0_2 : Numerics.t_349 = mkDot16Term 142 201 149 208 Numerics.t_244 Numerics.t_248 Numerics.t_257 Numerics.t_297 Numerics.t_250 := rfl
private theorem leaf_w0_3 : Numerics.t_454 = mkDot16Term 142 201 149 208 Numerics.t_350 Numerics.t_353 Numerics.t_362 Numerics.t_402 Numerics.t_355 := rfl
private theorem leaf_w0_4 : Numerics.t_561 = mkDot16Term 142 201 149 208 Numerics.t_457 Numerics.t_460 Numerics.t_469 Numerics.t_509 Numerics.t_462 := rfl
private theorem leaf_w0_5 : Numerics.t_667 = mkDot16Term 142 201 149 208 Numerics.t_563 Numerics.t_566 Numerics.t_575 Numerics.t_615 Numerics.t_568 := rfl
private theorem leaf_w0_6 : Numerics.t_773 = mkDot16Term 142 201 149 208 Numerics.t_669 Numerics.t_672 Numerics.t_681 Numerics.t_721 Numerics.t_674 := rfl
private theorem leaf_w0_7 : Numerics.t_878 = mkDot16Term 142 201 149 208 Numerics.t_774 Numerics.t_777 Numerics.t_786 Numerics.t_826 Numerics.t_779 := rfl

private theorem leaf_w1_0 : Numerics.t_979  = mkDot16Term 170 226 176 232 (.var .tid) Numerics.t_883 Numerics.t_883 Numerics.t_84 Numerics.t_35 := rfl
private theorem leaf_w1_1 : Numerics.t_1076 = mkDot16Term 170 226 176 232 Numerics.t_138 Numerics.t_980 Numerics.t_980 Numerics.t_190 Numerics.t_143 := rfl
private theorem leaf_w1_2 : Numerics.t_1174 = mkDot16Term 170 226 176 232 Numerics.t_244 Numerics.t_1078 Numerics.t_1078 Numerics.t_297 Numerics.t_250 := rfl
private theorem leaf_w1_3 : Numerics.t_1271 = mkDot16Term 170 226 176 232 Numerics.t_350 Numerics.t_1175 Numerics.t_1175 Numerics.t_402 Numerics.t_355 := rfl
private theorem leaf_w1_4 : Numerics.t_1370 = mkDot16Term 170 226 176 232 Numerics.t_457 Numerics.t_1274 Numerics.t_1274 Numerics.t_509 Numerics.t_462 := rfl
private theorem leaf_w1_5 : Numerics.t_1467 = mkDot16Term 170 226 176 232 Numerics.t_563 Numerics.t_1371 Numerics.t_1371 Numerics.t_615 Numerics.t_568 := rfl
private theorem leaf_w1_6 : Numerics.t_1565 = mkDot16Term 170 226 176 232 Numerics.t_669 Numerics.t_1469 Numerics.t_1469 Numerics.t_721 Numerics.t_674 := rfl
private theorem leaf_w1_7 : Numerics.t_1662 = mkDot16Term 170 226 176 232 Numerics.t_774 Numerics.t_1566 Numerics.t_1566 Numerics.t_826 Numerics.t_779 := rfl

private theorem all_tids_ok :
    (checkTidMask 0 (.var .tid) && checkTidMask 4 Numerics.t_138 &&
     checkTidMask 2 Numerics.t_244 && checkTidMask 6 Numerics.t_350 &&
     checkTidMask 1 Numerics.t_457 && checkTidMask 5 Numerics.t_563 &&
     checkTidMask 3 Numerics.t_669 && checkTidMask 7 Numerics.t_774) = true := by decide

private theorem all_cgs_ok :
    (checkColGuard 0 Numerics.t_84  && checkColGuard 64  Numerics.t_35 &&
     checkColGuard 32 Numerics.t_190 && checkColGuard 96  Numerics.t_143 &&
     checkColGuard 16 Numerics.t_297 && checkColGuard 80  Numerics.t_250 &&
     checkColGuard 48 Numerics.t_402 && checkColGuard 112 Numerics.t_355 &&
     checkColGuard 8 Numerics.t_509 && checkColGuard 72  Numerics.t_462 &&
     checkColGuard 40 Numerics.t_615 && checkColGuard 104 Numerics.t_568 &&
     checkColGuard 24 Numerics.t_721 && checkColGuard 88  Numerics.t_674 &&
     checkColGuard 56 Numerics.t_826 && checkColGuard 120 Numerics.t_779) = true := by decide

private theorem all_rgs_w0_ok :
    (checkRowGuard 0 Numerics.t_34  && checkRowGuard 0 Numerics.t_43 &&
     checkRowGuard 0 Numerics.t_141 && checkRowGuard 0 Numerics.t_150 &&
     checkRowGuard 0 Numerics.t_248 && checkRowGuard 0 Numerics.t_257 &&
     checkRowGuard 0 Numerics.t_353 && checkRowGuard 0 Numerics.t_362 &&
     checkRowGuard 0 Numerics.t_460 && checkRowGuard 0 Numerics.t_469 &&
     checkRowGuard 0 Numerics.t_566 && checkRowGuard 0 Numerics.t_575 &&
     checkRowGuard 0 Numerics.t_672 && checkRowGuard 0 Numerics.t_681 &&
     checkRowGuard 0 Numerics.t_777 && checkRowGuard 0 Numerics.t_786) = true := by decide

private theorem all_rgs_w1_ok :
    (checkRowGuard 32 Numerics.t_883  && checkRowGuard 32 Numerics.t_980 &&
     checkRowGuard 32 Numerics.t_1078 && checkRowGuard 32 Numerics.t_1175 &&
     checkRowGuard 32 Numerics.t_1274 && checkRowGuard 32 Numerics.t_1371 &&
     checkRowGuard 32 Numerics.t_1469 && checkRowGuard 32 Numerics.t_1566) = true := by decide

private theorem sum_range_8x8 (f : Nat → 𝕜) :
    ∑ m ∈ Finset.range 8, ∑ c ∈ Finset.range 8, f (8 * m + c) = ∑ k ∈ Finset.range 64, f k := by
  have hgo : ∀ n : Nat, ∑ m ∈ Finset.range n, ∑ c ∈ Finset.range 8, f (8 * m + c) = ∑ k ∈ Finset.range (8 * n), f k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show 8 * (n + 1) = 8 * n + 8 by omega, Finset.sum_range_add]
  exact hgo 8

private theorem sum_8_blocks_eq_128 (f : Nat → 𝕜) :
    let B (m : Nat) : 𝕜 := ∑ c ∈ Finset.range 8, (f (8 * m + c) + f (64 + 8 * m + c))
    ((B 0 + B 4) + (B 2 + B 6)) + ((B 1 + B 5) + (B 3 + B 7)) = ∑ col ∈ Finset.range 128, f col := by
  intro B
  have h1 : ((B 0 + B 4) + (B 2 + B 6)) + ((B 1 + B 5) + (B 3 + B 7)) = ∑ m ∈ Finset.range 8, B m := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  rw [h1]
  have h2 : ∑ m ∈ Finset.range 8, B m =
      (∑ m ∈ Finset.range 8, ∑ c ∈ Finset.range 8, f (8 * m + c)) +
      (∑ m ∈ Finset.range 8, ∑ c ∈ Finset.range 8, f (64 + (8 * m + c))) := by
    simp only [B, Finset.sum_add_distrib, Nat.add_assoc]
  rw [h2, sum_range_8x8 f, sum_range_8x8 (fun k => f (64 + k)), ← Finset.sum_range_add]

private theorem eval_write_val
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t j : Nat}
    (cf : CoreFacts L M₀ sz)
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hM : MemIntFits M₀)
    (hcells : MemRead.CellsDisjoint M₀)
    (hspec : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hcuts : Structural.summary.CutValSatisfies L M₀ cuts)
    (hgrid : InGrid L Structural.summary.ntid cid t)
    (hrow_ge : 64 * cid.x < sz.seqlen_q ⟨cid.y, by rw [← cf.hgy]; exact hgrid.2.1⟩)
    (ht_mod : t % 8 = 0) (hj : j < 2)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀) :
    let b : Fin sz.B := ⟨cid.y, by rw [← cf.hgy]; exact hgrid.2.1⟩
    let h : Fin sz.H := ⟨cid.z, by rw [← cf.hgz]; exact hgrid.2.2.1⟩
    let row : Nat := 64 * cid.x + 32 * j + t / 8
    exactVal env M₀ (Numerics.summary.writes[j]'(by simp [Numerics.summary]; omega)).ptxValue =
      some (.num .fp32 (((∑ col ∈ Finset.range 128, rowColVal b h i.dout row col * rowColVal b h i.o row col : 𝕜) : ExtReal 𝕜))) := by
  intro b h row
  have hcx : cid.x < L.nctaid.x := hgrid.1
  have hcy : cid.y < sz.B := by rw [← cf.hgy]; exact hgrid.2.1
  have ht : t < 256 := by simpa [show Structural.summary.ntid = 256 from rfl] using hgrid.2.2.2
  have hts := all_tids_ok
  have hcs := all_cgs_ok
  simp only [Bool.and_eq_true] at hts hcs
  have ht0 := eval_of_checkTidMask (M₀ := M₀) hbase ht ht_mod hts.1.1.1.1.1.1.1
  have ht4 := eval_of_checkTidMask (M₀ := M₀) hbase ht ht_mod hts.1.1.1.1.1.1.2
  have ht2 := eval_of_checkTidMask (M₀ := M₀) hbase ht ht_mod hts.1.1.1.1.1.2
  have ht6 := eval_of_checkTidMask (M₀ := M₀) hbase ht ht_mod hts.1.1.1.1.2
  have ht1 := eval_of_checkTidMask (M₀ := M₀) hbase ht ht_mod hts.1.1.1.2
  have ht5 := eval_of_checkTidMask (M₀ := M₀) hbase ht ht_mod hts.1.1.2
  have ht3 := eval_of_checkTidMask (M₀ := M₀) hbase ht ht_mod hts.1.2
  have ht7 := eval_of_checkTidMask (M₀ := M₀) hbase ht ht_mod hts.2
  have hc0l := eval_of_checkColGuard cf hbase ht ht_mod (by decide) hcs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hc0h := eval_of_checkColGuard cf hbase ht ht_mod (by decide) hcs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hc4l := eval_of_checkColGuard cf hbase ht ht_mod (by decide) hcs.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hc4h := eval_of_checkColGuard cf hbase ht ht_mod (by decide) hcs.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hc2l := eval_of_checkColGuard cf hbase ht ht_mod (by decide) hcs.1.1.1.1.1.1.1.1.1.1.1.2
  have hc2h := eval_of_checkColGuard cf hbase ht ht_mod (by decide) hcs.1.1.1.1.1.1.1.1.1.1.2
  have hc6l := eval_of_checkColGuard cf hbase ht ht_mod (by decide) hcs.1.1.1.1.1.1.1.1.1.2
  have hc6h := eval_of_checkColGuard cf hbase ht ht_mod (by decide) hcs.1.1.1.1.1.1.1.1.2
  have hc1l := eval_of_checkColGuard cf hbase ht ht_mod (by decide) hcs.1.1.1.1.1.1.1.2
  have hc1h := eval_of_checkColGuard cf hbase ht ht_mod (by decide) hcs.1.1.1.1.1.1.2
  have hc5l := eval_of_checkColGuard cf hbase ht ht_mod (by decide) hcs.1.1.1.1.1.2
  have hc5h := eval_of_checkColGuard cf hbase ht ht_mod (by decide) hcs.1.1.1.1.2
  have hc3l := eval_of_checkColGuard cf hbase ht ht_mod (by decide) hcs.1.1.1.2
  have hc3h := eval_of_checkColGuard cf hbase ht ht_mod (by decide) hcs.1.1.2
  have hc7l := eval_of_checkColGuard cf hbase ht ht_mod (by decide) hcs.1.2
  have hc7h := eval_of_checkColGuard cf hbase ht ht_mod (by decide) hcs.2
  obtain ⟨vp, hvp_ld, hvp_fp⟩ := cf.hp_drop
  have hp372 : exactVal env M₀ (.var (.param 372 .w32)) = some vp := by
    rw [exactVal_var, hbase _ rfl]; simp [writeBaseEnv, PtxSem.Symbolic.Reconstruct.Numerics.envAt, cutThreadEnv, withCutVal, threadEnv, hvp_ld]
  rcases j with _ | _ | j
  · have hrs := all_rgs_w0_ok
    simp only [Bool.and_eq_true] at hrs
    have hr0a := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hr0b := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hr4a := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hr4b := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hr2a := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.1.1.1.1.1.1.1.1.1.1.2
    have hr2b := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.1.1.1.1.1.1.1.1.1.2
    have hr6a := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.1.1.1.1.1.1.1.1.2
    have hr6b := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.1.1.1.1.1.1.1.2
    have hr1a := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.1.1.1.1.1.1.2
    have hr1b := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.1.1.1.1.1.2
    have hr5a := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.1.1.1.1.2
    have hr5b := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.1.1.1.2
    have hr3a := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.1.1.2
    have hr3b := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.1.2
    have hr7a := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.2
    have hr7b := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.2
    have b0 := eval_dot16_block (fdDoLo := 2) (fdOLo := 3) (fdDoHi := 0) (fdOHi := 1) (rowOff := 0) (mask := 0) cf hL hM hcells hspec hpre hcuts hgrid ht_mod (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl hbase hruns ht0 hr0a hr0b hc0l hc0h
    have b4 := eval_dot16_block (fdDoLo := 2) (fdOLo := 3) (fdDoHi := 0) (fdOHi := 1) (rowOff := 0) (mask := 4) cf hL hM hcells hspec hpre hcuts hgrid ht_mod (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl hbase hruns ht4 hr4a hr4b hc4l hc4h
    have b2 := eval_dot16_block (fdDoLo := 2) (fdOLo := 3) (fdDoHi := 0) (fdOHi := 1) (rowOff := 0) (mask := 2) cf hL hM hcells hspec hpre hcuts hgrid ht_mod (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl hbase hruns ht2 hr2a hr2b hc2l hc2h
    have b6 := eval_dot16_block (fdDoLo := 2) (fdOLo := 3) (fdDoHi := 0) (fdOHi := 1) (rowOff := 0) (mask := 6) cf hL hM hcells hspec hpre hcuts hgrid ht_mod (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl hbase hruns ht6 hr6a hr6b hc6l hc6h
    have b1 := eval_dot16_block (fdDoLo := 2) (fdOLo := 3) (fdDoHi := 0) (fdOHi := 1) (rowOff := 0) (mask := 1) cf hL hM hcells hspec hpre hcuts hgrid ht_mod (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl hbase hruns ht1 hr1a hr1b hc1l hc1h
    have b5 := eval_dot16_block (fdDoLo := 2) (fdOLo := 3) (fdDoHi := 0) (fdOHi := 1) (rowOff := 0) (mask := 5) cf hL hM hcells hspec hpre hcuts hgrid ht_mod (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl hbase hruns ht5 hr5a hr5b hc5l hc5h
    have b3 := eval_dot16_block (fdDoLo := 2) (fdOLo := 3) (fdDoHi := 0) (fdOHi := 1) (rowOff := 0) (mask := 3) cf hL hM hcells hspec hpre hcuts hgrid ht_mod (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl hbase hruns ht3 hr3a hr3b hc3l hc3h
    have b7 := eval_dot16_block (fdDoLo := 2) (fdOLo := 3) (fdDoHi := 0) (fdOHi := 1) (rowOff := 0) (mask := 7) cf hL hM hcells hspec hpre hcuts hgrid ht_mod (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl hbase hruns ht7 hr7a hr7b hc7l hc7h
    rw [show (fdSpec 2).1 = 142 from rfl, show (fdSpec 3).1 = 201 from rfl,
        show (fdSpec 0).1 = 149 from rfl, show (fdSpec 1).1 = 208 from rfl] at b0 b4 b2 b6 b1 b5 b3 b7
    rw [← leaf_w0_0] at b0; rw [← leaf_w0_1] at b4; rw [← leaf_w0_2] at b2; rw [← leaf_w0_3] at b6
    rw [← leaf_w0_4] at b1; rw [← leaf_w0_5] at b5; rw [← leaf_w0_6] at b3; rw [← leaf_w0_7] at b7
    have a04 := exactVal_fbin_add_f32 (m := fmaMod) rfl b0 b4 rfl rfl
    have a26 := exactVal_fbin_add_f32 (m := fmaMod) rfl b2 b6 rfl rfl
    have a15 := exactVal_fbin_add_f32 (m := fmaMod) rfl b1 b5 rfl rfl
    have a37 := exactVal_fbin_add_f32 (m := fmaMod) rfl b3 b7 rfl rfl
    have aL  := exactVal_fbin_add_f32 (m := fmaMod) rfl a04 a26 rfl rfl
    have aR  := exactVal_fbin_add_f32 (m := fmaMod) rfl a15 a37 rfl rfl
    have aT  := exactVal_fbin_add_f32 (m := fmaMod) rfl aL aR rfl rfl
    have hfin := exactVal_fbin_mul_f32 (m := fmaMod) rfl rfl hp372 aT hvp_fp rfl
    change exactVal env M₀ Numerics.t_882 = _
    rw [show Numerics.t_882 = .app2 (.fbin .mul fmaMod .f32) (.var (.param 372 .w32))
      (.app2 (.fbin .add fmaMod .f32)
        (.app2 (.fbin .add fmaMod .f32)
          (.app2 (.fbin .add fmaMod .f32) Numerics.t_136 Numerics.t_242)
          (.app2 (.fbin .add fmaMod .f32) Numerics.t_349 Numerics.t_454))
        (.app2 (.fbin .add fmaMod .f32)
          (.app2 (.fbin .add fmaMod .f32) Numerics.t_561 Numerics.t_667)
          (.app2 (.fbin .add fmaMod .f32) Numerics.t_773 Numerics.t_878))) from rfl]
    rw [hfin, one_mul]
    simp only [← WithBot.coe_add, ← WithTop.coe_add]
    congr 2
    exact congrArg (fun x : 𝕜 => (x : ExtReal 𝕜))
      (by simpa [row] using sum_8_blocks_eq_128 (fun c => rowColVal b h i.dout (64 * cid.x + 0 + t / 8) c * rowColVal b h i.o (64 * cid.x + 0 + t / 8) c))
  · have hrs := all_rgs_w1_ok
    simp only [Bool.and_eq_true] at hrs
    have hr0 := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.1.1.1.1.1.1
    have hr4 := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.1.1.1.1.1.2
    have hr2 := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.1.1.1.1.2
    have hr6 := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.1.1.1.2
    have hr1 := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.1.1.2
    have hr5 := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.1.2
    have hr3 := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.1.2
    have hr7 := eval_of_checkRowGuard cf hbase hcx hcy ht ht_mod hrow_ge (by decide) hrs.2
    have b0 := eval_dot16_block (fdDoLo := 6) (fdOLo := 7) (fdDoHi := 4) (fdOHi := 5) (rowOff := 32) (mask := 0) cf hL hM hcells hspec hpre hcuts hgrid ht_mod (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl hbase hruns ht0 hr0 hr0 hc0l hc0h
    have b4 := eval_dot16_block (fdDoLo := 6) (fdOLo := 7) (fdDoHi := 4) (fdOHi := 5) (rowOff := 32) (mask := 4) cf hL hM hcells hspec hpre hcuts hgrid ht_mod (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl hbase hruns ht4 hr4 hr4 hc4l hc4h
    have b2 := eval_dot16_block (fdDoLo := 6) (fdOLo := 7) (fdDoHi := 4) (fdOHi := 5) (rowOff := 32) (mask := 2) cf hL hM hcells hspec hpre hcuts hgrid ht_mod (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl hbase hruns ht2 hr2 hr2 hc2l hc2h
    have b6 := eval_dot16_block (fdDoLo := 6) (fdOLo := 7) (fdDoHi := 4) (fdOHi := 5) (rowOff := 32) (mask := 6) cf hL hM hcells hspec hpre hcuts hgrid ht_mod (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl hbase hruns ht6 hr6 hr6 hc6l hc6h
    have b1 := eval_dot16_block (fdDoLo := 6) (fdOLo := 7) (fdDoHi := 4) (fdOHi := 5) (rowOff := 32) (mask := 1) cf hL hM hcells hspec hpre hcuts hgrid ht_mod (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl hbase hruns ht1 hr1 hr1 hc1l hc1h
    have b5 := eval_dot16_block (fdDoLo := 6) (fdOLo := 7) (fdDoHi := 4) (fdOHi := 5) (rowOff := 32) (mask := 5) cf hL hM hcells hspec hpre hcuts hgrid ht_mod (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl hbase hruns ht5 hr5 hr5 hc5l hc5h
    have b3 := eval_dot16_block (fdDoLo := 6) (fdOLo := 7) (fdDoHi := 4) (fdOHi := 5) (rowOff := 32) (mask := 3) cf hL hM hcells hspec hpre hcuts hgrid ht_mod (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl hbase hruns ht3 hr3 hr3 hc3l hc3h
    have b7 := eval_dot16_block (fdDoLo := 6) (fdOLo := 7) (fdDoHi := 4) (fdOHi := 5) (rowOff := 32) (mask := 7) cf hL hM hcells hspec hpre hcuts hgrid ht_mod (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl hbase hruns ht7 hr7 hr7 hc7l hc7h
    rw [show (fdSpec 6).1 = 170 from rfl, show (fdSpec 7).1 = 226 from rfl,
        show (fdSpec 4).1 = 176 from rfl, show (fdSpec 5).1 = 232 from rfl] at b0 b4 b2 b6 b1 b5 b3 b7
    rw [← leaf_w1_0] at b0; rw [← leaf_w1_1] at b4; rw [← leaf_w1_2] at b2; rw [← leaf_w1_3] at b6
    rw [← leaf_w1_4] at b1; rw [← leaf_w1_5] at b5; rw [← leaf_w1_6] at b3; rw [← leaf_w1_7] at b7
    have a04 := exactVal_fbin_add_f32 (m := fmaMod) rfl b0 b4 rfl rfl
    have a26 := exactVal_fbin_add_f32 (m := fmaMod) rfl b2 b6 rfl rfl
    have a15 := exactVal_fbin_add_f32 (m := fmaMod) rfl b1 b5 rfl rfl
    have a37 := exactVal_fbin_add_f32 (m := fmaMod) rfl b3 b7 rfl rfl
    have aL  := exactVal_fbin_add_f32 (m := fmaMod) rfl a04 a26 rfl rfl
    have aR  := exactVal_fbin_add_f32 (m := fmaMod) rfl a15 a37 rfl rfl
    have aT  := exactVal_fbin_add_f32 (m := fmaMod) rfl aL aR rfl rfl
    have hfin := exactVal_fbin_mul_f32 (m := fmaMod) rfl rfl hp372 aT hvp_fp rfl
    change exactVal env M₀ Numerics.t_1666 = _
    rw [show Numerics.t_1666 = .app2 (.fbin .mul fmaMod .f32) (.var (.param 372 .w32))
      (.app2 (.fbin .add fmaMod .f32)
        (.app2 (.fbin .add fmaMod .f32)
          (.app2 (.fbin .add fmaMod .f32) Numerics.t_979 Numerics.t_1076)
          (.app2 (.fbin .add fmaMod .f32) Numerics.t_1174 Numerics.t_1271))
        (.app2 (.fbin .add fmaMod .f32)
          (.app2 (.fbin .add fmaMod .f32) Numerics.t_1370 Numerics.t_1467)
          (.app2 (.fbin .add fmaMod .f32) Numerics.t_1565 Numerics.t_1662))) from rfl]
    rw [hfin, one_mul]
    simp only [← WithBot.coe_add, ← WithTop.coe_add]
    congr 2
    exact congrArg (fun x : 𝕜 => (x : ExtReal 𝕜))
      (by simpa [row] using sum_8_blocks_eq_128 (fun c => rowColVal b h i.dout (64 * cid.x + 32 + t / 8) c * rowColVal b h i.o (64 * cid.x + 32 + t / 8) c))
  · omega

set_option maxHeartbeats 2000000 in
/-- Full release-clean Functional Correctness (`AllFinalValuesUnder`) for
`flash_bwd_dot_do_o_kernel` (`82bb0af90f`, `Clear_dQaccum = true`) under `Structural.SafeFromIssue3162`. -/
theorem final_values :
    AllFinalValuesUnder (memSpec (𝕜 := 𝕜)) Structural.summary Numerics.summary Structural.SafeFromIssue3162 where
  writes_len := by decide
  writes_aligned := by
    have hall : ((List.range 34).all fun j =>
        match Structural.summary.writes[j]?, Numerics.summary.writes[j]? with
        | some ws, some wn => ws.site == wn.site && ws.elem.view == wn.outputView && ws.span == wn.span
        | _, _ => false) = true := by decide
    intro j hj
    have hj34 : j < 34 := by simpa [Structural.summary] using hj
    have hmem := List.all_eq_true.mp hall j (List.mem_range.mpr hj34)
    have hgetS : Structural.summary.writes[j]? = some (Structural.summary.writes[j]'hj) := List.getElem?_eq_getElem hj
    have hgetN : Numerics.summary.writes[j]? = some (Numerics.summary.writes[j]'(by simpa [Structural.summary, Numerics.summary] using hj)) :=
      List.getElem?_eq_getElem _
    rw [hgetS, hgetN] at hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hmem
    exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩
  write_values := by
    intro j hj L M₀ sz s i cuts env _hsafe hL hM hcells hspec hpre hcuts cid t iter
      hgrid hiter hguard hbase hruns layout hlay view hview idx hidx
    have hj34 : j < 34 := by simpa [Structural.summary] using hj
    have cf := extract_coreFacts hL hM hpre (Nat.zero_lt_of_lt hgrid.1)
    by_cases hj2 : j < 2
    · have hcx_lt : cid.x < L.nctaid.x := hgrid.1
      have hcy_lt : cid.y < sz.B := by rw [← cf.hgy]; exact hgrid.2.1
      have hcz_lt : cid.z < sz.H := by rw [← cf.hgz]; exact hgrid.2.2.1
      have ht_lt : t < 256 := by simpa [show Structural.summary.ntid = 256 from rfl] using hgrid.2.2.2
      have hw_meta : (Structural.summary.writes[j]'hj).loop = none ∧
          (Structural.summary.writes[j]'hj).guard = Numerics.t_32 ∧
          (Structural.summary.writes[j]'hj).elem.view = 0 ∧
          (Structural.summary.writes[j]'hj).span = 1 := by
        rcases j with _ | _ | j <;> first | (exact ⟨rfl, rfl, rfl, rfl⟩) | omega
      have hiter0 : iter = 0 := by rw [hw_meta.1] at hiter; exact hiter
      subst hiter0
      rw [hw_meta.1] at hguard hbase hidx
      rw [hw_meta.2.1] at hguard
      obtain ⟨hrow_ge, ht_mod⟩ := write_guard_facts cf hcx_lt hcy_lt ht_lt hguard
      have hidx_eq := write_indices_at (cuts := cuts) (L := L) (M₀ := M₀) cf hcx_lt hcy_lt hcz_lt ht_lt hj2
      rw [hidx_eq] at hidx; cases hidx
      have hpv := eval_write_val cf hL hM hcells hspec hpre hcuts hgrid hrow_ge ht_mod hj2 hbase hruns
      refine ⟨_, hpv, ?_⟩
      intro k hk e he
      rw [hw_meta.2.2.2] at hk ⊢
      have hk0 : k = 0 := by omega
      subst hk0
      dsimp only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec, Spec.TensorLayout.withAllocation] at hlay
      rw [cf.h_clear] at hlay
      injection hlay with hlay_eq; subst hlay_eq
      rw [hw_meta.2.2.1] at hview
      dsimp only [List.getElem?_cons_zero] at hview
      injection hview with hview_eq; subst hview_eq
      rcases e with ⟨be, he', ie, ⟨⟩⟩
      dsimp only [bumpLast, Shape.Index.toInts] at he
      injection he with hbe_eq he
      injection he with hhe_eq he
      injection he with hie_eq _
      set b0 : Fin sz.B := ⟨cid.y, hcy_lt⟩
      set h0 : Fin sz.H := ⟨cid.z, hcz_lt⟩
      have hbe : be = b0 := Fin.ext (by dsimp [b0]; omega)
      subst hbe
      have hhe : he' = h0 := Fin.ext (by dsimp [h0]; omega)
      subst hhe
      have hie_val : (ie : Nat) = 64 * cid.x + 32 * j + t / 8 := by omega
      have htarget_fp32 : ∀ (offExpr : Layout.Expr) (p : ℤ) (target : SrcType),
          eval binding params L M₀ (Layout.Expr.var "params.dsoftmax_sum" + offExpr) = some (.pointer p target) →
          target = .float .fp32 := by
        intro offExpr p target hev
        dsimp only [Spec.Lowering.eval] at hev
        cases h1 : srcVar binding params L "params.dsoftmax_sum" with
        | none => simp [h1] at hev
        | some v1 =>
          rw [h1] at hev
          cases h2 : eval binding params L M₀ offExpr with
          | none => simp [h2] at hev
          | some v2 =>
            rw [h2] at hev
            have hv1 : ∃ p0, v1 = .pointer p0 (.float .fp32) := by
              lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at h1
              cases hm : MemRead.intAt? L.param 624 .w64 with
              | none => simp [hm] at h1
              | some z => simp [hm] at h1; exact ⟨z, h1.symm⟩
            obtain ⟨p0, rfl⟩ := hv1
            cases v2 with
            | int off => simp [SrcValue.add, SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.fp32] at hev; exact hev.2.symm
            | _ => simp [SrcValue.add] at hev
      refine ⟨_, valElementOf_span1 _, fun f_l _ p target hev => ?_⟩
      dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα] at hev ⊢
      rw [htarget_fp32 _ p target hev, Spec.Lowering.srcValue_real]
      refine srcValue_same_float_num ?_
      have hD_le : sz.D ≤ 128 := cf.hD_bounds.2.1
      rw [show (128 : Nat) = sz.D + (128 - sz.D) by omega, Finset.sum_range_add]
      have htail : ∑ x ∈ Finset.range (128 - sz.D),
          rowColVal b0 h0 i.dout (64 * cid.x + 32 * j + t / 8) (sz.D + x) *
          rowColVal b0 h0 i.o    (64 * cid.x + 32 * j + t / 8) (sz.D + x) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [rowColVal, show ¬ (sz.D + x < sz.D) by omega]
      rw [htail, add_zero]
      change ∑ x ∈ Finset.range sz.D,
          rowColVal b0 h0 i.dout (64 * cid.x + 32 * j + t / 8) x *
          rowColVal b0 h0 i.o (64 * cid.x + 32 * j + t / 8) x =
        ∑ d : Fin sz.D, i.dout b0 ie h0 d * i.o b0 ie h0 d
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc_lt : c < sz.D := Finset.mem_range.mp hc
      have hrow_lt : 64 * cid.x + 32 * j + t / 8 < sz.seqlen_q b0 := by rw [← hie_val]; exact ie.isLt
      simp only [rowColVal, hrow_lt, hc_lt, ↓reduceDIte]
      have hie_eq' : (⟨64 * cid.x + 32 * j + t / 8, hrow_lt⟩ : Fin (sz.seqlen_q b0)) = ie := Fin.ext hie_val.symm
      rw [hie_eq']
    · -- `2 ≤ j < 34`: `dq_accum` zero-clearing writes (`outputView = 1`, `span = 1`, `ptxValue = .const 0`)
      have hall_clr : ((List.range 32).all fun d =>
          match Structural.summary.writes[d + 2]?, Numerics.summary.writes[d + 2]? with
          | some ws, some wn => ws.elem.view == 1 && ws.span == 1 && symEq wn.ptxValue (.const 0)
          | _, _ => false) = true := by decide
      have hd_lt : j - 2 < 32 := by omega
      have hclr := List.all_eq_true.mp hall_clr (j - 2) (List.mem_range.mpr hd_lt)
      have hj_eq : j - 2 + 2 = j := by omega
      rw [hj_eq, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by simpa [Structural.summary, Numerics.summary] using hj)] at hclr
      simp only [Bool.and_eq_true, beq_iff_eq] at hclr
      have hw_vw : (Structural.summary.writes[j]'hj).elem.view = 1 := hclr.1.1
      have hw_sp : (Structural.summary.writes[j]'hj).span = 1 := hclr.1.2
      have hw_val : (Numerics.summary.writes[j]'(by simpa [Structural.summary, Numerics.summary] using hj)).ptxValue = .const 0 := symEq_eq hclr.2
      have h_clear_in : i.Clear_dQaccum = true := by
        have hpre' := hpre
        dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_dot_do_o_kernel_spec,
          Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre'
        rw [cf.h_clear] at hpre'
        rcases hpre' with ⟨_, hLow⟩
        simp only [List.forall_mem_cons] at hLow
        have hc := hLow.2.2.2.1 ()
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hc
        cases hci : i.Clear_dQaccum
        · simp [hci] at hc
        · rfl
      refine ⟨.int 0, by rw [hw_val]; exact exactVal_const env M₀ 0, ?_⟩
      intro k hk e _he
      rw [hw_sp] at hk ⊢
      have hk0 : k = 0 := by omega
      subst hk0
      dsimp only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec, Spec.TensorLayout.withAllocation] at hlay
      rw [cf.h_clear] at hlay
      injection hlay with hlay_eq; subst hlay_eq
      rw [hw_vw] at hview
      dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
      injection hview with hview_eq; subst hview_eq
      have htarget_fp32 : ∀ (offExpr : Layout.Expr) (p : ℤ) (target : SrcType),
          eval binding params L M₀ (Layout.Expr.var "params.dq_accum_ptr" + offExpr) = some (.pointer p target) →
          target = .float .fp32 := by
        intro offExpr p target hev
        dsimp only [Spec.Lowering.eval] at hev
        cases h1 : srcVar binding params L "params.dq_accum_ptr" with
        | none => simp [h1] at hev
        | some v1 =>
          rw [h1] at hev
          cases h2 : eval binding params L M₀ offExpr with
          | none => simp [h2] at hev
          | some v2 =>
            rw [h2] at hev
            have hv1 : ∃ p0, v1 = .pointer p0 (.float .fp32) := by
              lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at h1
              cases hm : MemRead.intAt? L.param 504 .w64 with
              | none => simp [hm] at h1
              | some z => simp [hm] at h1; exact ⟨z, h1.symm⟩
            obtain ⟨p0, rfl⟩ := hv1
            cases v2 with
            | int off => simp [SrcValue.add, SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.fp32] at hev; exact hev.2.symm
            | _ => simp [SrcValue.add] at hev
      refine ⟨.int 0, valElementOf_span1 _, fun f_l _ p target hev => ?_⟩
      rcases e with ⟨be, ie, he', de, ⟨⟩⟩
      dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, cast_eq] at hev ⊢
      rw [htarget_fp32 _ p target hev, h_clear_in]
      simp only [↓reduceIte, Spec.Lowering.srcValue_real]
      exact srcValue_same_float_ofVal FP.ofVal_fp32_int_zero rfl

end Helpers

#print axioms final_values
