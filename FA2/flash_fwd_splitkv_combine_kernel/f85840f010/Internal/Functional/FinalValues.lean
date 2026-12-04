import FA2.flash_fwd_splitkv_combine_kernel.f85840f010.Internal.Structural.Structural
import FA2.flash_fwd_splitkv_combine_kernel.f85840f010.Internal.Numerics.Summary
import Reconstruct.FinalValue

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Functional Correctness (`AllFinalValuesUnder`) proof for
`flash_fwd_splitkv_combine_kernel` (sm90, `f85840f010`, `Log_max_splits = 7`, `M = 128`), over `ℝ`.

Exports three theorems (zero `specs/` edits):
1. `o_final_values`: exact value correctness of `output.o` (`w_2`, `w_3`) unconditionally under
   `Structural.SafeCombineAll` (including rows where all splits have `softmax_lseaccum = -∞`,
   where the kernel produces `scale = exp(-∞ - (+∞)) = 0` matching `Tensor.softmax`).
2. `final_values`: full `AllFinalValuesUnder` (`output.o` and `output.softmax_lse`) under
   `SafeCombineFinalValues` (`Structural.SafeCombineAll` plus non-all-`-∞` rows in `M₀`).
3. `not_lse_final_values_all_neginf`: formal disproof of `AllFinalValuesUnder` under
   `Structural.SafeCombineAll` alone, witnessing the `+∞` vs `-∞` sentinel mismatch on all-`-∞`
   rows (`w_0` writes `0x7f800000 = +∞` while `Tensor.logsumexp` specifies `-∞`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.Numerics
open PtxSem.Symbolic.Reconstruct.FinalValue
open _ZN5flash32flash_fwd_splitkv_combine_kernelI23Flash_fwd_kernel_traitsILi128ELi64ELi128ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi4ES3_EELi4ELi7ELb1EEEvNS_16Flash_fwd_paramsE
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template
  (flash_fwd_splitkv_combine_kernel_spec flash_fwd_splitkv_combine_kernel_In flash_fwd_splitkv_combine_kernel_Out)

namespace FA_2.flash_fwd_splitkv_combine_kernel.f85840f010.Functional

/-- Functional safe domain for `flash_fwd_splitkv_combine_kernel` (`f85840f010`, `Log_max_splits = 7`):
`Structural.SafeCombineAll` together with the requirement that every query row `r < sz.Lq` has
at least one split `s < sz.Nsplit` with finite `softmax_lseaccum[s, 0, 0, r]` in initial memory `M₀`.
Rows where all splits are `-∞` suffer a sentinel mismatch on `output.softmax_lse` (`+∞` vs `-∞`);
see `not_lse_final_values_all_neginf` (while `output.o` still holds unconditionally under
`Structural.SafeCombineAll`; see `o_final_values`). -/
def SafeCombineFinalValues (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) : Prop :=
  Structural.SafeCombineAll L M₀ sz ∧
  ∀ (r : Nat), r < sz.Lq →
    ∃ (s : Nat), s < sz.Nsplit ∧ ∃ (v : Val ℝ) (x : ℝ),
      MemRead.load M₀ (paramInt L 168 .w64 + ((s * sz.Lq + r : Nat) : ℤ) * 4).toNat .w32 = some v ∧
      FP.ofVal .fp32 v = some (x : ExtReal ℝ)

section Helpers

private abbrev fMod : FMods := { rnd := none, ftz := true, sat := false, approx := false, full := false }
private abbrev exMod : FMods := { rnd := none, ftz := true, sat := false, approx := true, full := false }

/-! ## 1. Pure Structural `SymTerm` Equality, Arithmetic, & Congruence Helpers -/

private abbrev toExt (x : WithBot ℝ) : ExtReal ℝ := WithBot.map (fun y : ℝ => (y : WithTop ℝ)) x
private theorem toExt_bot : toExt ⊥ = (⊥ : ExtReal ℝ) := rfl
private theorem toExt_coe (x : ℝ) : toExt (x : WithBot ℝ) = (x : ExtReal ℝ) := rfl

private def symEq : SymTerm → SymTerm → Bool
  | .const a, .const b => a == b
  | .var a, .var b => a == b
  | .app1 f1 a1, .app1 f2 a2 => f1 == f2 && symEq a1 a2
  | .app2 f1 a1 b1, .app2 f2 a2 b2 => f1 == f2 && symEq a1 a2 && symEq b1 b2
  | .app3 f1 a1 b1 c1, .app3 f2 a2 b2 c2 => f1 == f2 && symEq a1 a2 && symEq b1 b2 && symEq c1 c2
  | .unknown, .unknown => true
  | _, _ => false

private theorem symEq_eq : ∀ {a b : SymTerm}, symEq a b = true → a = b
  | .const a, .const b, h => by simp [symEq] at h; rw [h]
  | .var a, .var b, h => by simp [symEq] at h; rw [h]
  | .app1 f1 a1, .app1 f2 a2, h => by
    simp only [symEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, symEq_eq h.2]
  | .app2 f1 a1 b1, .app2 f2 a2 b2, h => by
    simp only [symEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, symEq_eq h.1.2, symEq_eq h.2]
  | .app3 f1 a1 b1 c1, .app3 f2 a2 b2 c2, h => by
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

private theorem toSigned_of_lt {w : Width} {x : ℤ} (h : x < 2 ^ (w.bits - 1)) :
    toSigned w x = x := by
  unfold toSigned; simp [show ¬ (2 ^ (w.bits - 1) ≤ x) by omega]

private theorem signedBits_eq_of_nonneg {w : Width} {p z : ℤ}
    (hp0 : 0 ≤ p) (hp1 : p < 2 ^ w.bits) (hz0 : 0 ≤ z)
    (hs : signedBits w p = z) :
    p < 2 ^ (w.bits - 1) ∧ p = z := by
  have hbits : 1 ≤ w.bits := by cases w <;> decide
  have hpow : 2 ^ w.bits = 2 * 2 ^ (w.bits - 1) := by
    conv_lhs => rw [show w.bits = (w.bits - 1) + 1 by omega, pow_succ]
    ring
  unfold signedBits at hs
  split_ifs at hs with hlt
  · exact ⟨hlt, hs⟩
  · omega

private theorem exactVal_app1_int {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {f : Fn1}
    {a : SymTerm} {x r : ℤ}
    (hd : f.isData = false) (ha : exactVal env M₀ a = some (.int x)) (hr : f.eval x = some r) :
    exactVal env M₀ (.app1 f a) = some (.int r) := by
  have hrm : readsMath (.app1 f a) = false := by
    cases f with | fun1 op _ _ => cases op <;> simp [Fn1.isData] at hd | _ => rfl
  unfold exactVal at ha ⊢
  rw [readExp_of_readsMath_false hrm]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, Option.bind_some,
    Fn1.evalVal_int hd M₀ x, hr, Option.map_some]

private theorem exactVal_app2_int {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {f : Fn2}
    {a b : SymTerm} {x y r : ℤ}
    (hp : isPureIntFn2 f = true)
    (ha : exactVal env M₀ a = some (.int x)) (hb : exactVal env M₀ b = some (.int y))
    (hr : f.eval x y = some r) :
    exactVal env M₀ (.app2 f a b) = some (.int r) := by
  unfold exactVal at ha hb ⊢
  have hrm : readsMath (.app2 f a b) = false := by
    cases f with
    | fbin op _ _ => cases op <;> simp [isPureIntFn2, Fn2.isData] at hp
    | _ => rfl
  rw [readExp_of_readsMath_false hrm]
  have hd : f.isData = false := by cases f <;> simp [isPureIntFn2, Fn2.isData] at hp ⊢
  have hnc : ∀ s w, f ≠ .cutValue s w := by cases f <;> simp [isPureIntFn2] at hp ⊢
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal_int hd hnc env M₀ x y, hr, Option.map_some]

private def IsIntVal (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (t : SymTerm) : Prop :=
  ∃ z, exactVal env M₀ t = some (.int z)

private theorem isIntVal_pnot {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a : SymTerm}
    (ha : IsIntVal env M₀ a) : IsIntVal env M₀ (.app1 .pnot a) := by
  obtain ⟨x, hx⟩ := ha
  exact ⟨_, exactVal_app1_int rfl hx rfl⟩

private theorem isIntVal_pbin {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {op : PBin}
    {a b : SymTerm} (ha : IsIntVal env M₀ a) (hb : IsIntVal env M₀ b) :
    IsIntVal env M₀ (.app2 (.pbin op) a b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  cases op <;> exact ⟨_, exactVal_app2_int rfl hx hy rfl⟩

private theorem isIntVal_setp {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {c : Cmp} {ty : ITy}
    {a b : SymTerm} (ha : IsIntVal env M₀ a) (hb : IsIntVal env M₀ b) :
    IsIntVal env M₀ (.app2 (.setp c ty) a b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨_, exactVal_app2_int rfl hx hy rfl⟩

private theorem exactVal_pbin_and_0l {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm}
    (ha : exactVal env M₀ a = some (.int 0)) (hb : IsIntVal env M₀ b) :
    exactVal env M₀ (.app2 (.pbin .and) a b) = some (.int 0) := by
  obtain ⟨y, hy⟩ := hb; exact exactVal_app2_int rfl ha hy (by simp [Fn2.eval])

private theorem exactVal_pbin_and_0r {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm}
    (ha : IsIntVal env M₀ a) (hb : exactVal env M₀ b = some (.int 0)) :
    exactVal env M₀ (.app2 (.pbin .and) a b) = some (.int 0) := by
  obtain ⟨x, hx⟩ := ha; exact exactVal_app2_int rfl hx hb (by simp [Fn2.eval])

private theorem exactVal_pbin_and_11 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm}
    (ha : exactVal env M₀ a = some (.int 1)) (hb : exactVal env M₀ b = some (.int 1)) :
    exactVal env M₀ (.app2 (.pbin .and) a b) = some (.int 1) :=
  exactVal_app2_int rfl ha hb rfl

private theorem exactVal_pbin_or_1l {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm}
    (ha : exactVal env M₀ a = some (.int 1)) (hb : IsIntVal env M₀ b) :
    exactVal env M₀ (.app2 (.pbin .or) a b) = some (.int 1) := by
  obtain ⟨y, hy⟩ := hb; exact exactVal_app2_int rfl ha hy (by simp [Fn2.eval])

private theorem exactVal_pbin_or_1r {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm}
    (ha : IsIntVal env M₀ a) (hb : exactVal env M₀ b = some (.int 1)) :
    exactVal env M₀ (.app2 (.pbin .or) a b) = some (.int 1) := by
  obtain ⟨x, hx⟩ := ha; exact exactVal_app2_int rfl hx hb (by simp [Fn2.eval])

private theorem exactVal_pbin_or_00 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm}
    (ha : exactVal env M₀ a = some (.int 0)) (hb : exactVal env M₀ b = some (.int 0)) :
    exactVal env M₀ (.app2 (.pbin .or) a b) = some (.int 0) :=
  exactVal_app2_int rfl ha hb rfl

private theorem exactVal_sc_hit_zero {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b c : SymTerm} (ha : IsIntVal env M₀ a) (hb : IsIntVal env M₀ b) (hc : IsIntVal env M₀ c)
    (hbc : exactVal env M₀ (.app2 (.pbin .and) b c) = some (.int 0)) :
    exactVal env M₀ (.app2 (.pbin .and) (.app2 (.pbin .and) a b) c) = some (.int 0) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨yb, hyb⟩ := hb; obtain ⟨yc, hyc⟩ := hc
  have hbc1 : exactVal env M₀ (.app2 (.pbin .and) b c) = some (.int (if yb == 1 && yc == 1 then 1 else 0)) :=
    exactVal_app2_int rfl hyb hyc rfl
  rw [hbc1, Option.some.injEq, Val.int.injEq] at hbc
  have hab : exactVal env M₀ (.app2 (.pbin .and) a b) = some (.int (if x == 1 && yb == 1 then 1 else 0)) :=
    exactVal_app2_int rfl hx hyb rfl
  refine exactVal_app2_int rfl hab hyc ?_
  simp only [Fn2.eval, Option.some.injEq]
  cases h1 : (x == 1) <;> cases h2 : (yb == 1) <;> cases h3 : (yc == 1) <;> simp_all

private theorem evalInt_of_exactVal_noMath {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {t : SymTerm} {z : ℤ} (hnm : noMathOps t = true) (h : exactVal env M₀ t = some (.int z)) :
    evalInt env M₀ t = some z := by
  unfold exactVal at h; rw [readExp_of_noMathOps hnm] at h; simp [evalInt, h]

private theorem exactVal_cvt_s32_to_s64 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a : SymTerm} {x : ℤ} {dstS : Bool}
    (ha : exactVal env M₀ a = some (.int x)) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    exactVal env M₀ (.app1 (.cvt true .w32 dstS .w64 .w64) a) = some (.int x) := by
  refine exactVal_app1_int rfl ha ?_
  dsimp only [Fn1.eval]
  have h32 : x % 2 ^ Width.w32.bits = x := by simp [Width.bits]; omega
  have h64 : x % 2 ^ Width.w64.bits = x := by simp [Width.bits]; omega
  have hts : toSigned .w32 x = x := toSigned_of_lt (by simp [Width.bits]; omega)
  cases dstS <;> simp only [↓reduceIte, h32, hts, h64, ne_eq, not_true_eq_false, and_false, Bool.false_eq_true, false_and]

private theorem exactVal_cvt_w64_to_w32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a : SymTerm} {x : ℤ}
    (ha : exactVal env M₀ a = some (.int x)) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) :
    exactVal env M₀ (.app1 (.cvt false .w64 false .w32 .w32) a) = some (.int x) := by
  refine exactVal_app1_int rfl ha ?_
  dsimp only [Fn1.eval]
  have h64 : x % 2 ^ Width.w64.bits = x := by simp [Width.bits]; omega
  have h32 : x % 2 ^ Width.w32.bits = x := by simp [Width.bits]; omega
  simp only [Bool.false_eq_true, ↓reduceIte, h64, h32, false_and]

private theorem exactVal_setp_s32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {c : Cmp}
    {a b : SymTerm} {x y : ℤ}
    (ha : exactVal env M₀ a = some (.int x)) (hb : exactVal env M₀ b = some (.int y))
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31) :
    exactVal env M₀ (.app2 (.setp c { basic := .s, width := .w32 }) a b) =
      some (.int (if c.eval x y then 1 else 0)) := by
  refine exactVal_app2_int rfl ha hb ?_
  simp only [Fn2.eval, ITy.read, Width.bits, ↓reduceIte, Option.some.injEq]
  rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega),
      toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]

private theorem exactVal_setp_s64 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {c : Cmp}
    {a b : SymTerm} {x y : ℤ}
    (ha : exactVal env M₀ a = some (.int x)) (hb : exactVal env M₀ b = some (.int y))
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 63) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 63) :
    exactVal env M₀ (.app2 (.setp c { basic := .s, width := .w64 }) a b) =
      some (.int (if c.eval x y then 1 else 0)) := by
  refine exactVal_app2_int rfl ha hb ?_
  simp only [Fn2.eval, ITy.read, Width.bits, ↓reduceIte, Option.some.injEq]
  rw [toSigned_of_lt (w := .w64) (by simp [Width.bits]; omega),
      toSigned_of_lt (w := .w64) (by simp [Width.bits]; omega)]

private theorem exactVal_ibin_s32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {op : IBin}
    {a b : SymTerm} {x y r : ℤ}
    (ha : exactVal env M₀ a = some (.int x)) (hb : exactVal env M₀ b = some (.int y))
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31)
    (hr : (op.eval { basic := .s, width := .w32 } x y).map (· % 2 ^ 32) = some r) :
    exactVal env M₀ (.app2 (.ibin op { basic := .s, width := .w32 }) a b) = some (.int r) := by
  refine exactVal_app2_int rfl ha hb ?_
  simp only [Fn2.eval, ITy.read, Width.bits, ↓reduceIte]
  rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega),
      toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
  exact hr

private theorem exactVal_ibin_s64 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {op : IBin}
    {a b : SymTerm} {x y r : ℤ}
    (ha : exactVal env M₀ a = some (.int x)) (hb : exactVal env M₀ b = some (.int y))
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 63) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 63)
    (hr : (op.eval { basic := .s, width := .w64 } x y).map (· % 2 ^ 64) = some r) :
    exactVal env M₀ (.app2 (.ibin op { basic := .s, width := .w64 }) a b) = some (.int r) := by
  refine exactVal_app2_int rfl ha hb ?_
  simp only [Fn2.eval, ITy.read, Width.bits, ↓reduceIte]
  rw [toSigned_of_lt (w := .w64) (by simp [Width.bits]; omega),
      toSigned_of_lt (w := .w64) (by simp [Width.bits]; omega)]
  exact hr

private theorem exactVal_shl_b32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a : SymTerm} {x k : ℤ}
    (ha : exactVal env M₀ a = some (.int x)) (hx0 : 0 ≤ x) (hk0 : 0 ≤ k) (hk1 : k < 32)
    (hprod : x * 2 ^ k.toNat < 2 ^ 32) :
    exactVal env M₀ (.app2 (.shl { basic := .b, width := .w32 }) a (.const k)) = some (.int (x * 2 ^ k.toNat)) := by
  refine exactVal_app2_int rfl ha (exactVal_const _ _ _) ?_
  simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, show ¬ (k < 0) by omega,
    show k < 32 by omega, Option.some.injEq]
  rw [show min k.toNat 32 = k.toNat by omega, Int.emod_eq_of_lt (by positivity) hprod]

private theorem exactVal_shfl_total {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a : SymTerm} {x : ℤ}
    (bit : ℤ) (ha : exactVal env M₀ a = some (.int x)) :
    ∃ z : ℤ, exactVal env M₀
      (.app2 (.ibin .add { basic := .u, width := .w32 })
        (.app2 (.shl { basic := .u, width := .w32 }) (.app2 (.shr { basic := .u, width := .w32 }) a (.const 5)) (.const 5))
        (.app2 (.ibin .and { basic := .u, width := .w32 }) (.app2 (.ibin .xor { basic := .b, width := .w32 }) a (.const bit)) (.const 31))) =
      some (.int z) := by
  have h1 : ∃ z1, exactVal env M₀ (.app2 (.shr { basic := .u, width := .w32 }) a (.const 5)) = some (.int z1) :=
    ⟨_, exactVal_app2_int rfl ha (exactVal_const _ _ _) (by simp [Fn2.eval, ITy.read, Width.bits]; rfl)⟩
  obtain ⟨z1, hz1⟩ := h1
  have h2 : ∃ z2, exactVal env M₀ (.app2 (.shl { basic := .u, width := .w32 }) (.app2 (.shr { basic := .u, width := .w32 }) a (.const 5)) (.const 5)) = some (.int z2) :=
    ⟨_, exactVal_app2_int rfl hz1 (exactVal_const _ _ _) (by simp [Fn2.eval, ITy.read, Width.bits]; rfl)⟩
  obtain ⟨z2, hz2⟩ := h2
  have h3 : ∃ z3, exactVal env M₀ (.app2 (.ibin .xor { basic := .b, width := .w32 }) a (.const bit)) = some (.int z3) :=
    ⟨_, exactVal_app2_int rfl ha (exactVal_const _ _ _) (by simp [Fn2.eval, IBin.eval, ITy.read, Width.bits]; rfl)⟩
  obtain ⟨z3, hz3⟩ := h3
  have h4 : ∃ z4, exactVal env M₀ (.app2 (.ibin .and { basic := .u, width := .w32 }) (.app2 (.ibin .xor { basic := .b, width := .w32 }) a (.const bit)) (.const 31)) = some (.int z4) :=
    ⟨_, exactVal_app2_int rfl hz3 (exactVal_const _ _ _) (by simp [Fn2.eval, IBin.eval, ITy.read, Width.bits]; rfl)⟩
  obtain ⟨z4, hz4⟩ := h4
  exact ⟨_, exactVal_app2_int rfl hz2 hz4 (by simp [Fn2.eval, IBin.eval, ITy.read, Width.bits]; rfl)⟩

private theorem FP.ofVal_fp32_neginf :
    FP.ofVal (𝕜 := ℝ) .fp32 (.int 4286578688) = some (⊥ : ExtReal ℝ) := by
  change FP.ofBits (𝕜 := ℝ) .fp32 4286578688 = some ⊥
  unfold FP.ofBits
  have h1 : FloatFormat.fp32.nonFinite = .ieee ∧
      (4286578688 : ℤ) % 2 ^ FloatBits.width FloatFormat.fp32 = (FP.negInf FloatFormat.fp32 : ℤ) := by
    decide
  simp [h1]

private theorem FP.ofVal_fp32_posinf :
    FP.ofVal (𝕜 := ℝ) .fp32 (.int 2139095040) = some (⊤ : ExtReal ℝ) := by
  change FP.ofBits (𝕜 := ℝ) .fp32 2139095040 = some ⊤
  unfold FP.ofBits
  have h1 : ¬(FloatFormat.fp32.nonFinite = .ieee ∧
      (2139095040 : ℤ) % 2 ^ FloatBits.width FloatFormat.fp32 = (FP.negInf FloatFormat.fp32 : ℤ)) := by
    decide
  have h2 : FloatFormat.fp32.nonFinite = .ieee ∧
      (2139095040 : ℤ) % 2 ^ FloatBits.width FloatFormat.fp32 = (FP.posInf FloatFormat.fp32 : ℤ) := by
    decide
  have h3 : FP.posInf FloatFormat.fp32 ≠ FP.negInf FloatFormat.fp32 := by decide
  simp [h1, h2, h3]

private def isConstIdxList : SymTerm → Bool
  | .const _ => true
  | .app2 .idxCons (.const _) b => isConstIdxList b
  | _ => false

private theorem indexInts_eq_of_isConstIdxList (e1 e2 : Var → Option (Val ℝ)) :
    ∀ x : SymTerm, isConstIdxList x = true → x.indexInts e1 = x.indexInts e2 := by
  intro x; induction x with
  | const z => intro _; by_cases hz : z = 0 <;> simp [SymTerm.indexInts, hz]
  | app2 f a b _ ihb =>
    intro h
    cases f <;> try (simp [isConstIdxList] at h)
    cases a <;> try (simp [isConstIdxList] at h)
    simp only [SymTerm.indexInts, SymTerm.eval, Option.bind_eq_bind, Option.bind_some, ihb h]
  | _ => intro h; cases h

private def termUsesOnly (allowed : Var → Bool) : SymTerm → Bool
  | .const _ | .unknown => true
  | .var v => match v with | .readAt .. | .familyAt .. | .carriedAt .. | .wgElemAt .. => false | _ => allowed v
  | .app1 _ a => termUsesOnly allowed a
  | .app2 (.readOf g s p) a b => allowed (.readAt g s p 0 0) && termUsesOnly allowed a && termUsesOnly allowed b
  | .app2 (.carried s c i) a b => allowed (.carriedAt s c i 0 0) && termUsesOnly allowed a && termUsesOnly allowed b
  | .app2 (.readIn ..) _ _ | .app2 (.cutValue ..) _ _ | .app2 (.initElem ..) _ _ => false
  | .app2 _ a b => termUsesOnly allowed a && termUsesOnly allowed b
  | .app3 (.familyReadOf g s p) a b c => allowed (.familyAt g s p 0 0 []) && termUsesOnly allowed a && termUsesOnly allowed b && isConstIdxList c
  | .app3 (.wgElemOf ..) _ _ _ | .app3 (.reduce ..) _ _ _ => false
  | .app3 _ a b c => termUsesOnly allowed a && termUsesOnly allowed b && termUsesOnly allowed c

private theorem evalVal_eq_of_termUsesOnly {e1 e2 : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    (allowed : Var → Bool)
    (hall : ∀ v, allowed v = true → e1 v = e2 v)
    (hr : ∀ g s p tv kv, allowed (.readAt g s p 0 0) = true → e1 (.readAt g s p tv kv) = e2 (.readAt g s p tv kv))
    (hc : ∀ s c i tv kv, allowed (.carriedAt s c i 0 0) = true → e1 (.carriedAt s c i tv kv) = e2 (.carriedAt s c i tv kv))
    (hf : ∀ g s p tv kv is, allowed (.familyAt g s p 0 0 []) = true → e1 (.familyAt g s p tv kv is) = e2 (.familyAt g s p tv kv is)) :
    ∀ x : SymTerm, termUsesOnly allowed x = true → x.evalVal e1 M₀ = x.evalVal e2 M₀ := by
  intro x; induction x with
  | const _ | unknown => intro _; rfl
  | var v =>
    intro hok
    cases v <;> simp only [termUsesOnly] at hok <;> first | cases hok | exact hall _ hok
  | app1 f a iha =>
    intro hok; simp only [SymTerm.evalVal, iha hok]
  | app2 f a b iha ihb =>
    intro hok
    cases f with
    | readOf g s p =>
      simp only [termUsesOnly, Bool.and_eq_true] at hok
      simp only [SymTerm.evalVal, iha hok.1.2, ihb hok.2]
      cases a.evalVal e2 M₀ with | none => rfl | some va =>
        cases b.evalVal e2 M₀ with | none => rfl | some vb =>
          cases va <;> cases vb <;> try rfl
          exact hr g s p _ _ hok.1.1
    | carried s c i =>
      simp only [termUsesOnly, Bool.and_eq_true] at hok
      simp only [SymTerm.evalVal, iha hok.1.2, ihb hok.2]
      cases a.evalVal e2 M₀ with | none => rfl | some va =>
        cases b.evalVal e2 M₀ with | none => rfl | some vb =>
          cases va <;> cases vb <;> try rfl
          exact hc s c i _ _ hok.1.1
    | readIn _ _ | initElem _ _ | cutValue _ _ => simp [termUsesOnly] at hok
    | _ =>
      simp only [termUsesOnly, Bool.and_eq_true] at hok
      simp only [SymTerm.evalVal, iha hok.1, ihb hok.2]
      cases a.evalVal e2 M₀ with | none => rfl | some va =>
        cases b.evalVal e2 M₀ with | none => rfl | some vb =>
          cases va <;> cases vb <;> rfl
  | app3 f a b c iha ihb ihc =>
    intro hok
    cases f with
    | familyReadOf g s p =>
      simp only [termUsesOnly, Bool.and_eq_true] at hok
      simp only [SymTerm.evalVal, iha hok.1.1.2, ihb hok.1.2, indexInts_eq_of_isConstIdxList e1 e2 c hok.2]
      cases a.evalVal e2 M₀ with | none => rfl | some va =>
        cases b.evalVal e2 M₀ with | none => rfl | some vb =>
          cases c.indexInts e2 with
          | none => cases va <;> cases vb <;> rfl
          | some is =>
            cases va <;> cases vb <;> try rfl
            exact hf g s p _ _ is hok.1.1.1
    | wgElemOf _ _ _ | reduce _ _ => simp [termUsesOnly] at hok
    | selp | bfe _ | madLo _ | madWide _ | prmt | ffma _ _ | ffmaMix _ _ _ | substHoles _ _ =>
      simp only [termUsesOnly, Bool.and_eq_true] at hok
      simp only [SymTerm.evalVal, iha hok.1.1, ihb hok.1.2, ihc hok.2]

private theorem exactVal_congr_noMath_app1 {e1 e2 : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    (f : Fn1) {a : SymTerm}
    (hrm : readsMath (.app1 f a) = false)
    (ha : exactVal e1 M₀ a = exactVal e2 M₀ a) :
    exactVal e1 M₀ (.app1 f a) = exactVal e2 M₀ (.app1 f a) := by
  unfold exactVal at ha ⊢
  rw [readExp_of_readsMath_false hrm]
  simp only [readExpChildren, SymTerm.evalVal, ha]

private theorem exactVal_congr_noMath_app2 {e1 e2 : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    (f : Fn2) {a b : SymTerm}
    (hrm : readsMath (.app2 f a b) = false) (hnc : isCallFn2 f = false)
    (hni : ∀ t w, f ≠ .initElem t w) (hcut : ∀ s w, f ≠ .cutValue s w)
    (ha : exactVal e1 M₀ a = exactVal e2 M₀ a) (hb : exactVal e1 M₀ b = exactVal e2 M₀ b) :
    exactVal e1 M₀ (.app2 f a b) = exactVal e2 M₀ (.app2 f a b) := by
  unfold exactVal at ha hb ⊢
  rw [readExp_of_readsMath_false hrm]
  simp only [readExpChildren, SymTerm.evalVal, ha, hb]
  cases a.readExp.evalVal e2 M₀ with
  | none => rfl
  | some va =>
    cases b.readExp.evalVal e2 M₀ with
    | none => rfl
    | some vb =>
      cases f with
      | readOf _ _ _ | readIn _ _ | carried _ _ _ => simp [isCallFn2] at hnc
      | initElem t w => exact absurd rfl (hni t w)
      | cutValue s w => exact absurd rfl (hcut s w)
      | ibin _ _ | shl _ | shr _ | mulWide _ | setp _ _ | pbin _ | pack _ | addx2 _
      | fbin _ _ _ | fsetp _ _ _ _ | cvtPack _ | cvtToF8x2 _ | mmaAcc | mmaSum
      | real _ | realCmp _ | idxCons | zbin _ | zcmp _ | tripsOf _ =>
        cases va <;> cases vb <;> rfl

private theorem exactVal_congr_selp {e1 e2 : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {c a b : SymTerm}
    (hc : exactVal e1 M₀ c = exactVal e2 M₀ c)
    (ha : exactVal e1 M₀ a = exactVal e2 M₀ a) (hb : exactVal e1 M₀ b = exactVal e2 M₀ b) :
    exactVal e1 M₀ (.app3 .selp c a b) = exactVal e2 M₀ (.app3 .selp c a b) := by
  unfold exactVal at hc ha hb ⊢
  rw [readExp_of_readsMath_false rfl]
  simp only [readExpChildren, SymTerm.evalVal, hc, ha, hb]

private theorem exactVal_congr_ex2_sub {e1 e2 : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b : SymTerm}
    (ha : exactVal e1 M₀ a = exactVal e2 M₀ a) (hb : exactVal e1 M₀ b = exactVal e2 M₀ b) :
    exactVal e1 M₀ (.app1 (.fun1 .ex2 exMod .f32) (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) a b) (.const 1069066811))) =
    exactVal e2 M₀ (.app1 (.fun1 .ex2 exMod .f32) (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) a b) (.const 1069066811))) := by
  unfold exactVal at ha hb ⊢
  have hre : (SymTerm.app1 (.fun1 .ex2 exMod .f32) (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) a b) (.const 1069066811))).readExp =
      .app1 (.fun1 .exp exMod .f32) (.app2 (.fbin .sub fMod .f32) a.readExp b.readExp) := by
    simp [SymTerm.readExp, fp32Log2e]
  rw [hre]
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, ha, hb]
  cases a.readExp.evalVal e2 M₀ with | none => rfl | some va =>
    cases b.readExp.evalVal e2 M₀ with | none => rfl | some vb =>
      cases va <;> cases vb <;> rfl

private theorem exactVal_congr_ffma_lg2 {e1 e2 : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b : SymTerm}
    (ha : exactVal e1 M₀ a = exactVal e2 M₀ a) (hb : exactVal e1 M₀ b = exactVal e2 M₀ b) :
    exactVal e1 M₀ (.app3 (.ffma fMod .f32) (.app1 (.fun1 .lg2 exMod .f32) a) (.const 1060205080) b) =
    exactVal e2 M₀ (.app3 (.ffma fMod .f32) (.app1 (.fun1 .lg2 exMod .f32) a) (.const 1060205080) b) := by
  unfold exactVal at ha hb ⊢
  have hre : (SymTerm.app3 (.ffma fMod .f32) (.app1 (.fun1 .lg2 exMod .f32) a) (.const 1060205080) b).readExp =
      .app2 (.fbin .add fMod .f32) (.app1 (.fun1 .log exMod .f32) a.readExp) b.readExp := by
    simp [SymTerm.readExp, fp32Ln2]
  rw [hre]
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, ha, hb]
  cases a.readExp.evalVal e2 M₀ with | none => rfl | some va =>
    simp only [Option.bind_some]
    cases Fn1.evalVal M₀ (.fun1 .log exMod .f32) va with | none => rfl | some vl =>
      simp only [Option.bind_some]
      cases b.readExp.evalVal e2 M₀ with | none => rfl | some vb =>
        cases vl <;> cases vb <;> rfl

private theorem envSetTid_envAt (e : Var → Option (Val ℝ)) (u z kv : ℤ) :
    envSetTid (envAt e 0 u kv) z = envAt e 0 z kv := by
  funext v; simp only [envSetTid, envAt]; by_cases h1 : v = .tid <;> simp [h1]

private def exprNoGet : Layout.Expr → Bool
  | .get _ _ => false
  | .var _ | .lit _ => true
  | .not a | .as _ a => exprNoGet a
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b
  | .lt a b | .le a b | .eq a b | .ne a b | .and a b | .or a b | .pow a b => exprNoGet a && exprNoGet b
  | .ite c a b => exprNoGet c && exprNoGet a && exprNoGet b

private theorem cellsRead_eq_nil_of_noGet (b : Binding) (ps : List Param) (L : Launch ℝ) (M : Mem ℝ) :
    ∀ e : Layout.Expr, exprNoGet e = true → Spec.Lowering.cellsRead b ps L M e = []
  | .var _, _ | .lit _, _ => rfl
  | .get _ _, h => by cases h
  | .not a, h | .as _ a, h => cellsRead_eq_nil_of_noGet b ps L M a h
  | .add a b', h | .sub a b', h | .mul a b', h | .div a b', h | .mod a b', h
  | .lt a b', h | .le a b', h | .eq a b', h | .ne a b', h | .pow a b', h => by
    simp only [exprNoGet, Bool.and_eq_true] at h
    simp [Spec.Lowering.cellsRead, cellsRead_eq_nil_of_noGet b ps L M a h.1, cellsRead_eq_nil_of_noGet b ps L M b' h.2]
  | .and a b', h => by
    simp only [exprNoGet, Bool.and_eq_true] at h
    simp only [Spec.Lowering.cellsRead, cellsRead_eq_nil_of_noGet b ps L M a h.1, cellsRead_eq_nil_of_noGet b ps L M b' h.2, List.nil_append]
    cases (eval b ps L M a).bind (·.toInt) with | none => rfl | some z => dsimp only; split_ifs <;> rfl
  | .or a b', h => by
    simp only [exprNoGet, Bool.and_eq_true] at h
    simp only [Spec.Lowering.cellsRead, cellsRead_eq_nil_of_noGet b ps L M a h.1, cellsRead_eq_nil_of_noGet b ps L M b' h.2, List.nil_append]
    cases (eval b ps L M a).bind (·.toInt) with | none => rfl | some z => dsimp only; split_ifs <;> rfl
  | .ite c a b', h => by
    simp only [exprNoGet, Bool.and_eq_true] at h
    simp only [Spec.Lowering.cellsRead, cellsRead_eq_nil_of_noGet b ps L M c h.1.1,
      cellsRead_eq_nil_of_noGet b ps L M a h.1.2, cellsRead_eq_nil_of_noGet b ps L M b' h.2, List.nil_append]
    cases eval b ps L M c with
    | none => rfl
    | some v => cases v <;> simp [SrcValue.toInt]

/-! ## 2. Minimal Launch Precondition Facts (`CoreFacts`) under `SafeCombineAll` -/

private structure CoreFacts (L : Launch ℝ) (sz : Sizes) : Prop where
  hB        : sz.B = 1
  hH        : sz.H = 1
  hD        : sz.D = 128
  hLq_pos   : 0 < sz.Lq
  hLq_mod4  : sz.Lq % 4 = 0
  hLq_128   : (sz.Lq : ℤ) * 128 < 2 ^ 31
  hNsplit   : 1 < sz.Nsplit ∧ sz.Nsplit ≤ 128
  hgx       : (L.nctaid.x : ℤ) = (sz.Lq : ℤ) / 4
  hload_96  : MemRead.load L.param 96  .w32 = some (.int 1)
  hload_176 : MemRead.load L.param 176 .w32 = some (.int 1)
  hload_180 : MemRead.load L.param 180 .w32 = some (.int (sz.Lq : ℤ))
  hload_204 : MemRead.load L.param 204 .w32 = some (.int 128)
  hload_444 : MemRead.load L.param 444 .w32 = some (.int (sz.Nsplit : ℤ))
  hload_464 : MemRead.load L.param 464 .w8  = some (.int 0)
  hload_465 : MemRead.load L.param 465 .w8  = some (.int 0)
  hload_168 : MemRead.load L.param 168 .w64 = some (.int (paramInt L 168 .w64))
  hint_168  : MemRead.intAt? L.param 168 .w64 = some (paramInt L 168 .w64)
  hint_120  : MemRead.intAt? L.param 120 .w64 = some (paramInt L 120 .w64)
  hint_112  : MemRead.intAt? L.param 112 .w64 = some (paramInt L 112 .w64)
  hint_160  : MemRead.intAt? L.param 160 .w64 = some (paramInt L 160 .w64)

set_option maxHeartbeats 8000000 in
private theorem extract_coreFacts {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : (memSpec (𝕜 := ℝ)).In sz}
    (hsafe : Structural.SafeCombineAll L M₀ sz)
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀)
    (hcx_pos : 0 < L.nctaid.x) :
    CoreFacts L sz := by
  have p444 := hL.intParam_facts (off := 444) (w := .w32) (by decide) (by decide)
  have p96  := hL.intParam_facts (off := 96)  (w := .w32) (by decide) (by decide)
  have p176 := hL.intParam_facts (off := 176) (w := .w32) (by decide) (by decide)
  have p180 := hL.intParam_facts (off := 180) (w := .w32) (by decide) (by decide)
  have p168 := hL.intParam_facts (off := 168) (w := .w64) (by decide) (by decide)
  have p120 := hL.intParam_facts (off := 120) (w := .w64) (by decide) (by decide)
  have p204 := hL.intParam_facts (off := 204) (w := .w32) (by decide) (by decide)
  have p464 := hL.intParam_facts (off := 464) (w := .w8)  (by decide) (by decide)
  have p160 := hL.intParam_facts (off := 160) (w := .w64) (by decide) (by decide)
  have p465 := hL.intParam_facts (off := 465) (w := .w8)  (by decide) (by decide)
  have p112 := hL.intParam_facts (off := 112) (w := .w64) (by decide) (by decide)
  rcases hsafe with ⟨⟨h464_0, h465_0, hmod4, hlt31⟩, hBle, hHle, h128⟩
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_splitkv_combine_kernel_spec,
    Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, h_b, h_h, h_d, h_lq, h_nsplit, h_drnd, h_kt, _, _, _, h_ns_b, h_grid, _⟩
  have h192_some : ∃ z, MemRead.intAt? L.param 192 .w32 = some z := by
    rcases h : MemRead.intAt? L.param 192 .w32 with _ | z
    · exfalso; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h] at h_d
    · exact ⟨z, rfl⟩
  obtain ⟨z192, h192⟩ := h192_some
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    p444.2.1, p96.2.1, p176.2.1, p180.2.1, p204.2.1, h192]
    at h_b h_h h_d h_lq h_nsplit h_drnd h_kt h_ns_b h_grid
  have hD_eq : sz.D = 128 := by omega
  have hs_z192 : signedBits .w32 z192 = 128 := by omega
  rw [hs_z192] at h_drnd
  have h_drnd_sb : signedBits .w32 (paramInt L 204 .w32) = 128 := by
    rcases h_drnd with ⟨_, h⟩ | ⟨hf, _⟩
    · simpa [show Int.tdiv (128 + 31) 32 * 32 = 128 by decide] using h
    · exfalso; exact hf (by decide)
  have h_drnd_eq : paramInt L 204 .w32 = 128 :=
    (signedBits_eq_of_nonneg p204.2.2.1 p204.2.2.2 (by decide) h_drnd_sb).2
  obtain ⟨_, h_b_eq⟩ := signedBits_eq_of_nonneg p176.2.2.1 p176.2.2.2 (Nat.cast_nonneg sz.B) h_b
  obtain ⟨_, h_h_eq⟩ := signedBits_eq_of_nonneg p96.2.2.1 p96.2.2.2 (Nat.cast_nonneg sz.H) h_h
  obtain ⟨_, h_lq_eq⟩ := signedBits_eq_of_nonneg p180.2.2.1 p180.2.2.2 (Nat.cast_nonneg sz.Lq) h_lq
  obtain ⟨_, h_ns_eq⟩ := signedBits_eq_of_nonneg p444.2.2.1 p444.2.2.2 (Nat.cast_nonneg sz.Nsplit) h_nsplit
  rw [h_nsplit] at h_ns_b
  have hN_b : 1 < sz.Nsplit ∧ sz.Nsplit ≤ 128 := by omega
  rw [h_b, h_h, h_lq] at h_grid
  have hbhlq_nn : (0 : ℤ) ≤ (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega : (0 : ℤ) ≤ (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) + 4 - 1)] at h_grid
  have hprod_pos : 0 < sz.B * sz.H * sz.Lq := by
    by_contra h0
    have hz : (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) = 0 := by exact_mod_cast Nat.eq_zero_of_not_pos h0
    rw [hz] at h_grid; omega
  have hB_eq : sz.B = 1 := by
    have : 0 < sz.B := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hprod_pos); omega
  have hH_eq : sz.H = 1 := by
    have : 0 < sz.H := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hprod_pos); omega
  have hLq_pos : 0 < sz.Lq := Nat.pos_of_mul_pos_left hprod_pos
  have hLq_mod4 : sz.Lq % 4 = 0 := by
    rw [hB_eq, hH_eq] at hmod4; simp only [Nat.cast_one, one_mul] at hmod4; omega
  have hLq_128 : (sz.Lq : ℤ) * 128 < 2 ^ 31 := by
    rw [hB_eq, hH_eq] at h128; simpa using h128
  have hgx_eq : (L.nctaid.x : ℤ) = (sz.Lq : ℤ) / 4 := by
    rw [hB_eq, hH_eq] at h_grid; simp only [Nat.cast_one, one_mul] at h_grid; omega
  exact {
    hB := hB_eq, hH := hH_eq, hD := hD_eq, hLq_pos := hLq_pos, hLq_mod4 := hLq_mod4,
    hLq_128 := hLq_128, hNsplit := hN_b, hgx := hgx_eq,
    hload_96  := by rw [h_h_eq, hH_eq, Nat.cast_one] at p96; exact p96.1,
    hload_176 := by rw [h_b_eq, hB_eq, Nat.cast_one] at p176; exact p176.1,
    hload_180 := by rw [h_lq_eq] at p180; exact p180.1,
    hload_204 := by rw [h_drnd_eq] at p204; exact p204.1,
    hload_444 := by rw [h_ns_eq] at p444; exact p444.1,
    hload_464 := by rw [h464_0] at p464; exact p464.1,
    hload_465 := by rw [h465_0] at p465; exact p465.1,
    hload_168 := p168.1, hint_168 := p168.2.1, hint_120 := p120.2.1,
    hint_112  := p112.2.1, hint_160 := p160.2.1 }

/-! ## 3. Shared CTA-Level Pure-Integer Evaluation -/

private theorem eval_cta_ints
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {cuts : CutVal} {env : Var → Option (Val ℝ)}
    {cid : Dim3} {t : Nat}
    (cf : CoreFacts L sz) (hcx : cid.x < L.nctaid.x)
    (hagree : ∀ v : Var, isCallTableVar v = false → isThreadLocalSreg v = false →
      v ≠ .tid → (∀ d, v ≠ .iter d) → (∀ s idx, v ≠ .partIndex s idx) → env v = cutThreadEnv cuts L cid t v) :
    exactVal env M₀ Numerics.t_99 = some (.int (sz.Lq : ℤ)) ∧
    exactVal env M₀ Numerics.t_100 = some (.int ((4 * cid.x : Nat) : ℤ)) ∧
    exactVal env M₀ Numerics.t_101 = some (.int ((sz.Lq - 4 * cid.x : Nat) : ℤ)) ∧
    exactVal env M₀ Numerics.t_366 = some (.int (sz.Lq : ℤ)) ∧
    exactVal env M₀ Numerics.t_367 = some (.int ((4 * cid.x : Nat) : ℤ)) ∧
    exactVal env M₀ Numerics.t_373 = some (.int (sz.Nsplit : ℤ)) ∧
    exactVal env M₀ Numerics.t_383 = some (.int 1) ∧
    exactVal env M₀ Numerics.t_385 = some (.int 0) := by
  have hcx4_lt : 4 * cid.x + 3 < sz.Lq := by
    have := cf.hgx; have := cf.hLq_mod4; omega
  have hLq_lt31 : (sz.Lq : ℤ) < 2 ^ 31 := by have := cf.hLq_128; omega
  have hcx_lt31 : (cid.x : ℤ) < 2 ^ 31 := by omega
  have h96  : exactVal env M₀ (.var (.param 96  .w32)) = some (.int 1) := by
    rw [exactVal_var, hagree _ rfl rfl (by decide) (fun _ h => by cases h) (fun _ _ h => by cases h)]
    simp [cutThreadEnv, withCutVal, threadEnv, cf.hload_96]
  have h176 : exactVal env M₀ (.var (.param 176 .w32)) = some (.int 1) := by
    rw [exactVal_var, hagree _ rfl rfl (by decide) (fun _ h => by cases h) (fun _ _ h => by cases h)]
    simp [cutThreadEnv, withCutVal, threadEnv, cf.hload_176]
  have h180 : exactVal env M₀ (.var (.param 180 .w32)) = some (.int (sz.Lq : ℤ)) := by
    rw [exactVal_var, hagree _ rfl rfl (by decide) (fun _ h => by cases h) (fun _ _ h => by cases h)]
    simp [cutThreadEnv, withCutVal, threadEnv, cf.hload_180]
  have h444 : exactVal env M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)) := by
    rw [exactVal_var, hagree _ rfl rfl (by decide) (fun _ h => by cases h) (fun _ _ h => by cases h)]
    simp [cutThreadEnv, withCutVal, threadEnv, cf.hload_444]
  have h464 : exactVal env M₀ (.var (.param 464 .w8)) = some (.int 0) := by
    rw [exactVal_var, hagree _ rfl rfl (by decide) (fun _ h => by cases h) (fun _ _ h => by cases h)]
    simp [cutThreadEnv, withCutVal, threadEnv, cf.hload_464]
  have hcx_ev : exactVal env M₀ (.var (.sreg .ctaidX)) = some (.int (cid.x : ℤ)) := by
    rw [exactVal_var, hagree _ rfl rfl (by decide) (fun _ h => by cases h) (fun _ _ h => by cases h)]
    simp [cutThreadEnv, withCutVal, threadEnv, Launch.sreg]
  have hm1 : exactVal env M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w32 })
      (.var (.param 96 .w32)) (.var (.param 176 .w32))) = some (.int 1) :=
    exactVal_ibin_s32 h96 h176 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hm2 : exactVal env M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w32 })
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 96 .w32)) (.var (.param 176 .w32)))
      (.var (.param 180 .w32))) = some (.int (sz.Lq : ℤ)) :=
    exactVal_ibin_s32 hm1 h180 (by decide) (by decide) (Nat.cast_nonneg _) hLq_lt31 (by
      simp only [IBin.eval, one_mul, Option.map_some, Option.some.injEq]
      exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega))
  have ht_Lq64 : exactVal env M₀ Numerics.t_99 = some (.int (sz.Lq : ℤ)) :=
    exactVal_cvt_s32_to_s64 hm2 (Nat.cast_nonneg _) hLq_lt31
  have hsh : exactVal env M₀ (.app2 (.shl { basic := .b, width := .w32 }) (.var (.sreg .ctaidX)) (.const 2)) =
      some (.int ((4 * cid.x : Nat) : ℤ)) := by
    have h := exactVal_shl_b32 (k := 2) hcx_ev (Nat.cast_nonneg _) (by decide) (by decide) (by simp; omega)
    simpa only [show (cid.x : ℤ) * 2 ^ (2 : ℤ).toNat = ((4 * cid.x : Nat) : ℤ) by push_cast; ring] using h
  have ht_4cx64 : exactVal env M₀ Numerics.t_100 = some (.int ((4 * cid.x : Nat) : ℤ)) :=
    exactVal_cvt_s32_to_s64 hsh (Nat.cast_nonneg _) (by omega)
  have ht_sub64 : exactVal env M₀ Numerics.t_101 = some (.int ((sz.Lq - 4 * cid.x : Nat) : ℤ)) := by
    refine exactVal_ibin_s64 ht_Lq64 ht_4cx64 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    have hsub : (sz.Lq : ℤ) - ((4 * cid.x : Nat) : ℤ) = ((sz.Lq - 4 * cid.x : Nat) : ℤ) := by omega
    rw [hsub, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  have ht_Lq32 : exactVal env M₀ Numerics.t_366 = some (.int (sz.Lq : ℤ)) :=
    exactVal_cvt_w64_to_w32 ht_Lq64 (Nat.cast_nonneg _) (by omega)
  have ht_4cx32 : exactVal env M₀ Numerics.t_367 = some (.int ((4 * cid.x : Nat) : ℤ)) :=
    exactVal_cvt_w64_to_w32 ht_4cx64 (Nat.cast_nonneg _) (by omega)
  have hns64 : exactVal env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.var (.param 444 .w32))) =
      some (.int (sz.Nsplit : ℤ)) :=
    exactVal_cvt_s32_to_s64 h444 (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
  have hnsm1 : exactVal env M₀ (.app2 (.ibin .sub { basic := .s, width := .w64 })
      (.app1 (.cvt true .w32 true .w64 .w64) (.var (.param 444 .w32))) (.const 1)) =
      some (.int ((sz.Nsplit - 1 : Nat) : ℤ)) := by
    refine exactVal_ibin_s64 hns64 (exactVal_const _ _ _) (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
      (by decide) (by decide) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    have hs : (sz.Nsplit : ℤ) - 1 = ((sz.Nsplit - 1 : Nat) : ℤ) := by have := cf.hNsplit; omega
    rw [hs, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)]
  have hmax : exactVal env M₀ (.app2 (.ibin .max { basic := .s, width := .w64 }) (.const 0)
      (.app2 (.ibin .sub { basic := .s, width := .w64 })
        (.app1 (.cvt true .w32 true .w64 .w64) (.var (.param 444 .w32))) (.const 1))) =
      some (.int ((sz.Nsplit - 1 : Nat) : ℤ)) := by
    refine exactVal_ibin_s64 (exactVal_const _ _ _) hnsm1 (by decide) (by decide)
      (Nat.cast_nonneg _) (by have := cf.hNsplit; omega) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    rw [max_eq_right (Nat.cast_nonneg _), Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)]
  have ht_trips : exactVal env M₀ Numerics.t_373 = some (.int (sz.Nsplit : ℤ)) := by
    refine exactVal_ibin_s64 hmax (exactVal_const _ _ _) (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
      (by decide) (by decide) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    have ha : ((sz.Nsplit - 1 : Nat) : ℤ) + 1 = (sz.Nsplit : ℤ) := by have := cf.hNsplit; omega
    rw [ha, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)]
  have h464_16 : exactVal env M₀ (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 464 .w8))) = some (.int 0) :=
    exactVal_app1_int rfl h464 rfl
  have ht_unpad0 : exactVal env M₀ Numerics.t_383 = some (.int 1) :=
    exactVal_app2_int rfl h464_16 (exactVal_const _ _ _) rfl
  have ht_ns_lt1 : exactVal env M₀ Numerics.t_385 = some (.int 0) := by
    have h := exactVal_setp_s32 (c := .lt) h444 (exactVal_const _ _ 1)
      (Nat.cast_nonneg _) (by have := cf.hNsplit; omega) (by decide) (by decide)
    simp only [Cmp.eval, decide_eq_true_eq, show ¬ ((sz.Nsplit : ℤ) < 1) by have := cf.hNsplit; omega, ↓reduceIte] at h
    exact h
  exact ⟨ht_Lq64, ht_4cx64, ht_sub64, ht_Lq32, ht_4cx32, ht_trips, ht_unpad0, ht_ns_lt1⟩

/-! ## 4. Exact Global `softmax_lseaccum` Reads (`parts = 4`) & Shared-Memory `sLSE` Family Read (`fd_0`, site 192) -/

private def rowLse {sz : Sizes} (i : (memSpec (𝕜 := ℝ)).In sz) (hB : sz.B = 1) (hH : sz.H = 1)
    (r : Fin sz.Lq) (s : Nat) : WithBot ℝ :=
  if hs : s < sz.Nsplit then i.softmax_lseaccum ⟨s, hs⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ r else ⊥

private theorem eval_lseaccum_part0
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : (memSpec (𝕜 := ℝ)).In sz}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t t' : Nat} {kv : ℤ}
    (cf : CoreFacts L sz) (hsafe : Structural.SafeCombineAll L M₀ sz)
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (hM : MemIntFits M₀)
    (hspec : (memSpec (𝕜 := ℝ)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀)
    (hcuts : Structural.summary.CutValSatisfies L M₀ cuts)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (ht' : t' < 128) (hsp_lt : t' / 4 + 0 < sz.Nsplit)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀) :
    have hr : 4 * cid.x + t' % 4 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    exactVal (envAt env 0 (t' : ℤ) kv) M₀ Numerics.rd_2.body =
      some (.num .fp32 (toExt (i.softmax_lseaccum ⟨t' / 4 + 0, hsp_lt⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ ⟨4 * cid.x + t' % 4, hr⟩))) := by
  intro hr
  have hgrid' : InGrid L Structural.summary.ntid cid t' := by
    refine ⟨hcx, hcy, hcz, ?_⟩; simpa [show Structural.summary.ntid = 128 from rfl] using ht'
  have hr_get : Structural.summary.reads[0]? = some (Structural.summary.reads[0]'(by decide)) := rfl
  have hread := Structural.lseaccum_reads_land_under_safe L M₀ sz s i cuts hsafe.1 hL hM hspec.2.2.1 hpre hcuts
    _ (List.mem_of_getElem? hr_get) rfl
  set r0 := Structural.summary.reads[0]'(by decide)
  set envR := cutIterEnv cuts L cid t' none 0
  have htid_r : envR .tid = some (.int t') := by simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hv_r : ∀ v z, (if v == .tid then some (t' : ℤ) else none) = some z → envR v = some (.int z) := by
    intro v z hv'; split_ifs at hv' with hv; cases hv'; rw [beq_iff_eq.mp hv]; exact htid_r
  have hcta_r := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t') (env := envR) cf hcx (fun _ _ _ _ _ _ => rfl)
  have hchk_sp_row : ((List.range 128).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_98 == some ((t0 / 4 + 0 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_102 == some ((t0 % 4 : Nat) : ℤ)) = true := by decide
  have hsp_row := List.all_eq_true.mp hchk_sp_row t' (List.mem_range.mpr ht')
  simp only [Bool.and_eq_true] at hsp_row
  have hsp_r := exactVal_of_evalPureIntOver (env := envR) (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp hsp_row.1)
  have hrow_r := exactVal_of_evalPureIntOver (env := envR) (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp hsp_row.2)
  have h444_r : exactVal envR M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)) := by
    rw [exactVal_var]; simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_444]
  have hge_s : exactVal envR M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) Numerics.t_98 (.var (.param 444 .w32))) = some (.int 0) := by
    have h := exactVal_setp_s32 (c := .ge) hsp_r h444_r (Nat.cast_nonneg _) (by omega)
      (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
    simp only [Cmp.eval, decide_eq_true_eq, show ¬ ((sz.Nsplit : ℤ) ≤ ((t' / 4 + 0 : Nat) : ℤ)) by omega, ↓reduceIte] at h
    exact h
  have hle_r : exactVal envR M₀ Numerics.t_103 = some (.int 0) := by
    have h := exactVal_setp_s64 (c := .le) hcta_r.2.2.1 hrow_r (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
      (Nat.cast_nonneg _) (by omega)
    simp only [Cmp.eval, decide_eq_true_eq, show ¬ (((sz.Lq - 4 * cid.x : Nat) : ℤ) ≤ ((t' % 4 : Nat) : ℤ)) by omega, ↓reduceIte] at h
    exact h
  have hgd_eq : r0.guard = .app1 .pnot (.app2 (.pbin .or)
      (.app2 (.setp .ge { basic := .s, width := .w32 }) Numerics.t_98 (.var (.param 444 .w32)))
      Numerics.t_103) := symEq_eq (by decide)
  have hguard : HoldsIn envR M₀ r0.guard := by
    rw [hgd_eq]
    have hg_ex : exactVal envR M₀ (.app1 .pnot (.app2 (.pbin .or)
        (.app2 (.setp .ge { basic := .s, width := .w32 }) Numerics.t_98 (.var (.param 444 .w32)))
        Numerics.t_103)) = some (.int 1) :=
      exactVal_app1_int rfl (exactVal_app2_int rfl hge_s hle_r rfl) rfl
    rwa [exactVal, readExp_of_noMathOps (by decide)] at hg_ex
  have hlay : ((memSpec (𝕜 := ℝ)).spec sz).Layout = some _ := rfl
  have hmem_sz : ViewsInMemory ((memSpec (𝕜 := ℝ)).spec sz) params binding L M₀ := (hspec.2.2.2.2.2 sz s i hpre).1
  obtain ⟨view, hview, f_layout, hfl, idx, hidx, a, ha_ev, ha0, halt, hload_at⟩ :=
    load_span1_of_readEventLands (r := r0) (iter := 0) (hlift := rfl) Structural.view_forms hmem_sz hpre hread hgrid' rfl hguard hlay
  have hidx_eval : idx = [((t' / 4 + 0 : Nat) : ℤ), 0, 0, ((4 * cid.x + t' % 4 : Nat) : ℤ)] := by
    have hcx_ev : exactVal envR M₀ (.var (.sreg .ctaidX)) = some (.int (cid.x : ℤ)) := by
      rw [exactVal_var]; simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, Launch.sreg]
    have h96_r : exactVal envR M₀ (.var (.param 96 .w32)) = some (.int 1) := by
      rw [exactVal_var]; simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_96]
    have h180_r : exactVal envR M₀ (.var (.param 180 .w32)) = some (.int (sz.Lq : ℤ)) := by
      rw [exactVal_var]; simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_180]
    have hchk_rem4 : ((List.range 128).all fun t0 =>
        evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none)
          (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .div { basic := .s, width := .w32 }) (.var .tid) (.const 4))) == some ((t0 / 4 : Nat) : ℤ) &&
        evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none)
          (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .rem { basic := .s, width := .w32 }) (.var .tid) (.const 4))) == some ((t0 % 4 : Nat) : ℤ)) = true := by decide
    have hdiv_rem := List.all_eq_true.mp hchk_rem4 t' (List.mem_range.mpr ht')
    simp only [Bool.and_eq_true] at hdiv_rem
    have hi0 := evalInt_of_exactVal_noMath (by decide) (exactVal_of_evalPureIntOver (env := envR) (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp hdiv_rem.1))
    have hrem4 := exactVal_of_evalPureIntOver (env := envR) (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp hdiv_rem.2)
    have hcx64 := exactVal_cvt_s32_to_s64 (dstS := false) hcx_ev (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    have hcx4 := exactVal_ibin_s64 (op := .mulLo) hcx64 (exactVal_const envR M₀ (4 : ℤ))
      (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (by decide) (by decide) (r := ((4 * cid.x : Nat) : ℤ)) (by
        simp only [IBin.eval, Option.map_some, Option.some.injEq]
        rw [show (cid.x : ℤ) * 4 = ((4 * cid.x : Nat) : ℤ) by push_cast; ring, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
    have hrow64 := exactVal_ibin_s64 (op := .add) hrem4 hcx4
      (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := ((4 * cid.x + t' % 4 : Nat) : ℤ)) (by
        simp only [IBin.eval, Option.map_some, Option.some.injEq]
        rw [show ((t' % 4 : Nat) : ℤ) + ((4 * cid.x : Nat) : ℤ) = ((4 * cid.x + t' % 4 : Nat) : ℤ) by push_cast; ring,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
    have hlq64 := exactVal_cvt_s32_to_s64 (dstS := false) h180_r (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    have hh64 := exactVal_cvt_s32_to_s64 (dstS := false) h96_r (by decide) (by decide)
    have hdiv_lq := exactVal_ibin_s64 (op := .div) hrow64 hlq64 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
      (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := 0) (by
        simp only [IBin.eval, show (sz.Lq : ℤ) ≠ 0 by omega, show (sz.Lq : ℤ) ≠ -1 by omega,
          false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
        rw [Int.tdiv_eq_ediv_of_nonneg (Nat.cast_nonneg _), Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by omega)]; rfl)
    have hdiv_h := exactVal_ibin_s64 (op := .div) hdiv_lq hh64 (by decide) (by decide) (by decide) (by decide) (r := 0) (by decide)
    have hrem_h := exactVal_ibin_s64 (op := .rem) hdiv_lq hh64 (by decide) (by decide) (by decide) (by decide) (r := 0) (by decide)
    have hrem_lq := exactVal_ibin_s64 (op := .rem) hrow64 hlq64 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
      (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := ((4 * cid.x + t' % 4 : Nat) : ℤ)) (by
        simp only [IBin.eval, show (sz.Lq : ℤ) ≠ 0 by omega, show (sz.Lq : ℤ) ≠ -1 by omega,
          reduceCtorEq, false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
        rw [Int.tmod_eq_emod_of_nonneg (Nat.cast_nonneg _), Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega),
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
    have hi1 := evalInt_of_exactVal_noMath (by decide) hdiv_h
    have hi2 := evalInt_of_exactVal_noMath (by decide) hrem_h
    have hi3 := evalInt_of_exactVal_noMath (by decide) hrem_lq
    change List.mapM (evalInt envR M₀) [_, _, _, _] = some idx at hidx
    rw [List.mapM_cons, hi0, List.mapM_cons, hi1, List.mapM_cons, hi2, List.mapM_cons, hi3] at hidx
    simp only [List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hidx
    exact hidx.symm
  dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
  injection hview with hv_eq; subst hv_eq
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.of] at hfl
  injection hfl with hfl_eq; subst hfl_eq
  let e : (Shape.dim sz.Nsplit fun _ => Shape.dim sz.B fun _ => Shape.dim sz.H fun _ => Shape.dim sz.Lq fun _ => Shape.scalar).Index :=
    ⟨⟨t' / 4 + 0, hsp_lt⟩, ⟨0, by have := cf.hB; omega⟩, ⟨0, by have := cf.hH; omega⟩, ⟨4 * cid.x + t' % 4, hr⟩, ()⟩
  obtain ⟨target, wt, hev, hwt, hbytes, hld⟩ := hload_at e (by rw [hidx_eval]; dsimp only [e, Shape.Index.toInts]; rfl)
  have htarget_fp32 : ∀ (offExpr : Layout.Expr) (p0 : ℤ) (target : SrcType),
      eval binding params L M₀ (Layout.Expr.var "params.softmax_lseaccum_ptr" + offExpr) = some (.pointer p0 target) →
      target = .float .fp32 := by
    intro offExpr p0 target hev
    dsimp only [Spec.Lowering.eval] at hev
    cases h1 : srcVar binding params L "params.softmax_lseaccum_ptr" with
    | none => simp [h1] at hev
    | some v1 =>
      rw [h1] at hev
      cases h2 : eval binding params L M₀ offExpr with
      | none => simp [h2] at hev
      | some v2 =>
        rw [h2] at hev
        have hv1 : ∃ pa, v1 = .pointer pa (.float .fp32) := by
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, cf.hint_168] at h1
          exact ⟨_, h1.symm⟩
        obtain ⟨pa, rfl⟩ := hv1
        cases v2 with
        | int off => simp [SrcValue.add, SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32] at hev; exact hev.2.symm
        | _ => simp [SrcValue.add] at hev
  dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
    Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, e, cast_eq] at hev
  have htarget_eq : target = .float .fp32 := htarget_fp32 _ a target hev
  have hwt_eq : wt = .w32 := by rw [htarget_eq] at hwt; simp [SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32] at hwt; exact hwt.symm
  subst hwt_eq
  have hload_a : MemRead.load M₀ a.toNat .w32 =
      some (.num .fp32 (toExt (i.softmax_lseaccum ⟨t' / 4 + 0, hsp_lt⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ ⟨4 * cid.x + t' % 4, hr⟩))) := by
    refine hld .fp32 _ htarget_eq ?_
    dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
      Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, e, cast_eq]
    exact Spec.Lowering.srcValue_extendedReal _
  have haddr_eq : r0.addr = Numerics.t_105 := symEq_eq (by decide)
  rw [haddr_eq] at ha_ev
  have hagree_addr : Numerics.t_105.evalVal (envAt env 0 (t' : ℤ) kv) M₀ = Numerics.t_105.evalVal envR M₀ := by
    have hagree_it : EnvCtaAgree (envAt envR 0 (t' : ℤ) kv) (envAt env 0 (t' : ℤ) kv) := by
      intro v hv hs
      simp only [envAt]
      by_cases h1 : v = .tid
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : v = .iter 0
        · simp [h2]
        · simp only [h2, ↓reduceIte]
          rw [hbase v hv]
          simp only [writeBaseEnv, envAt, h1, h2, ↓reduceIte, envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal]
          cases v with
          | tid => exact absurd rfl h1
          | sreg sr => cases sr <;> simp [isThreadLocalSreg] at hs <;> simp [threadEnv, Launch.sreg]
          | _ => rfl
    rw [hagree_it.evalVal_eq (by decide)]
    exact evalVal_eq_of_termUsesOnly
      (fun v => match v with | .iter 0 => false | .readAt .. | .carriedAt .. | .familyAt .. | .wgElemAt .. => false | _ => true)
      (fun v hv => by
        simp only [envAt]
        by_cases h1 : v = .tid
        · subst h1; simp [htid_r]
        · have h2 : v ≠ .iter 0 := by intro h; subst h; simp at hv
          simp [h1, h2])
      (fun _ _ _ _ _ hv => by simp at hv)
      (fun _ _ _ _ _ hv => by simp at hv)
      (fun _ _ _ _ _ _ hv => by simp at hv)
      Numerics.t_105 (by decide)
  have haddr_e : exactVal (envAt env 0 (t' : ℤ) kv) M₀ Numerics.t_105 = some (.int a) := by
    rw [exactVal, readExp_of_noMathOps (by decide : noMathOps Numerics.t_105 = true), hagree_addr]
    change evalInt envR M₀ Numerics.t_105 = some a at ha_ev
    unfold evalInt at ha_ev
    cases h : Numerics.t_105.evalVal envR M₀ with
    | none => rw [h] at ha_ev; cases ha_ev
    | some v => rw [h] at ha_ev; cases v with | int z => cases ha_ev; rfl | num _ _ => cases ha_ev | pair _ _ => cases ha_ev
  change exactVal (envAt env 0 (t' : ℤ) kv) M₀ (.app1 (.initCell .w32) Numerics.t_105) = _
  rw [exactVal_initCell haddr_e ha0, hload_a]
private theorem eval_lseaccum_part1
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : (memSpec (𝕜 := ℝ)).In sz}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t t' : Nat} {kv : ℤ}
    (cf : CoreFacts L sz) (hsafe : Structural.SafeCombineAll L M₀ sz)
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (hM : MemIntFits M₀)
    (hspec : (memSpec (𝕜 := ℝ)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀)
    (hcuts : Structural.summary.CutValSatisfies L M₀ cuts)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (ht' : t' < 128) (hsp_lt : t' / 4 + 32 < sz.Nsplit)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀) :
    have hr : 4 * cid.x + t' % 4 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    exactVal (envAt env 0 (t' : ℤ) kv) M₀ Numerics.rd_4.body =
      some (.num .fp32 (toExt (i.softmax_lseaccum ⟨t' / 4 + 32, hsp_lt⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ ⟨4 * cid.x + t' % 4, hr⟩))) := by
  intro hr
  have hgrid' : InGrid L Structural.summary.ntid cid t' := by
    refine ⟨hcx, hcy, hcz, ?_⟩; simpa [show Structural.summary.ntid = 128 from rfl] using ht'
  have hr_get : Structural.summary.reads[1]? = some (Structural.summary.reads[1]'(by decide)) := rfl
  have hread := Structural.lseaccum_reads_land_under_safe L M₀ sz s i cuts hsafe.1 hL hM hspec.2.2.1 hpre hcuts
    _ (List.mem_of_getElem? hr_get) rfl
  set r0 := Structural.summary.reads[1]'(by decide)
  set envR := cutIterEnv cuts L cid t' none 0
  have htid_r : envR .tid = some (.int t') := by simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hv_r : ∀ v z, (if v == .tid then some (t' : ℤ) else none) = some z → envR v = some (.int z) := by
    intro v z hv'; split_ifs at hv' with hv; cases hv'; rw [beq_iff_eq.mp hv]; exact htid_r
  have hcta_r := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t') (env := envR) cf hcx (fun _ _ _ _ _ _ => rfl)
  have hchk_sp_row : ((List.range 128).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_106 == some ((t0 / 4 + 32 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_102 == some ((t0 % 4 : Nat) : ℤ)) = true := by decide
  have hsp_row := List.all_eq_true.mp hchk_sp_row t' (List.mem_range.mpr ht')
  simp only [Bool.and_eq_true] at hsp_row
  have hsp_r := exactVal_of_evalPureIntOver (env := envR) (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp hsp_row.1)
  have hrow_r := exactVal_of_evalPureIntOver (env := envR) (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp hsp_row.2)
  have h444_r : exactVal envR M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)) := by
    rw [exactVal_var]; simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_444]
  have hge_s : exactVal envR M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) Numerics.t_106 (.var (.param 444 .w32))) = some (.int 0) := by
    have h := exactVal_setp_s32 (c := .ge) hsp_r h444_r (Nat.cast_nonneg _) (by omega)
      (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
    simp only [Cmp.eval, decide_eq_true_eq, show ¬ ((sz.Nsplit : ℤ) ≤ ((t' / 4 + 32 : Nat) : ℤ)) by omega, ↓reduceIte] at h
    exact h
  have hle_r : exactVal envR M₀ Numerics.t_103 = some (.int 0) := by
    have h := exactVal_setp_s64 (c := .le) hcta_r.2.2.1 hrow_r (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
      (Nat.cast_nonneg _) (by omega)
    simp only [Cmp.eval, decide_eq_true_eq, show ¬ (((sz.Lq - 4 * cid.x : Nat) : ℤ) ≤ ((t' % 4 : Nat) : ℤ)) by omega, ↓reduceIte] at h
    exact h
  have hgd_eq : r0.guard = .app1 .pnot (.app2 (.pbin .or)
      (.app2 (.setp .ge { basic := .s, width := .w32 }) Numerics.t_106 (.var (.param 444 .w32)))
      Numerics.t_103) := symEq_eq (by decide)
  have hguard : HoldsIn envR M₀ r0.guard := by
    rw [hgd_eq]
    have hg_ex : exactVal envR M₀ (.app1 .pnot (.app2 (.pbin .or)
        (.app2 (.setp .ge { basic := .s, width := .w32 }) Numerics.t_106 (.var (.param 444 .w32)))
        Numerics.t_103)) = some (.int 1) :=
      exactVal_app1_int rfl (exactVal_app2_int rfl hge_s hle_r rfl) rfl
    rwa [exactVal, readExp_of_noMathOps (by decide)] at hg_ex
  have hlay : ((memSpec (𝕜 := ℝ)).spec sz).Layout = some _ := rfl
  have hmem_sz : ViewsInMemory ((memSpec (𝕜 := ℝ)).spec sz) params binding L M₀ := (hspec.2.2.2.2.2 sz s i hpre).1
  obtain ⟨view, hview, f_layout, hfl, idx, hidx, a, ha_ev, ha0, halt, hload_at⟩ :=
    load_span1_of_readEventLands (r := r0) (iter := 0) (hlift := rfl) Structural.view_forms hmem_sz hpre hread hgrid' rfl hguard hlay
  have hidx_eval : idx = [((t' / 4 + 32 : Nat) : ℤ), 0, 0, ((4 * cid.x + t' % 4 : Nat) : ℤ)] := by
    have hcx_ev : exactVal envR M₀ (.var (.sreg .ctaidX)) = some (.int (cid.x : ℤ)) := by
      rw [exactVal_var]; simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, Launch.sreg]
    have h96_r : exactVal envR M₀ (.var (.param 96 .w32)) = some (.int 1) := by
      rw [exactVal_var]; simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_96]
    have h180_r : exactVal envR M₀ (.var (.param 180 .w32)) = some (.int (sz.Lq : ℤ)) := by
      rw [exactVal_var]; simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_180]
    have hchk_rem4 : ((List.range 128).all fun t0 =>
        evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none)
          (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .div { basic := .s, width := .w32 }) (.var .tid) (.const 4))) == some ((t0 / 4 : Nat) : ℤ) &&
        evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none)
          (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .rem { basic := .s, width := .w32 }) (.var .tid) (.const 4))) == some ((t0 % 4 : Nat) : ℤ)) = true := by decide
    have hdiv_rem := List.all_eq_true.mp hchk_rem4 t' (List.mem_range.mpr ht')
    simp only [Bool.and_eq_true] at hdiv_rem
    have hchk_i0 : ((List.range 128).all fun t0 =>
        evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none)
          (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const 32)
            (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .div { basic := .s, width := .w32 }) (.var .tid) (.const 4)))) == some ((t0 / 4 + 32 : Nat) : ℤ)) = true := by decide
    have hi0 := evalInt_of_exactVal_noMath (by decide) (exactVal_of_evalPureIntOver (env := envR) (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp (List.all_eq_true.mp hchk_i0 t' (List.mem_range.mpr ht'))))
    have hrem4 := exactVal_of_evalPureIntOver (env := envR) (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp hdiv_rem.2)
    have hcx64 := exactVal_cvt_s32_to_s64 (dstS := false) hcx_ev (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    have hcx4 := exactVal_ibin_s64 (op := .mulLo) hcx64 (exactVal_const envR M₀ (4 : ℤ))
      (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (by decide) (by decide) (r := ((4 * cid.x : Nat) : ℤ)) (by
        simp only [IBin.eval, Option.map_some, Option.some.injEq]
        rw [show (cid.x : ℤ) * 4 = ((4 * cid.x : Nat) : ℤ) by push_cast; ring, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
    have hrow64 := exactVal_ibin_s64 (op := .add) hrem4 hcx4
      (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := ((4 * cid.x + t' % 4 : Nat) : ℤ)) (by
        simp only [IBin.eval, Option.map_some, Option.some.injEq]
        rw [show ((t' % 4 : Nat) : ℤ) + ((4 * cid.x : Nat) : ℤ) = ((4 * cid.x + t' % 4 : Nat) : ℤ) by push_cast; ring,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
    have hlq64 := exactVal_cvt_s32_to_s64 (dstS := false) h180_r (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    have hh64 := exactVal_cvt_s32_to_s64 (dstS := false) h96_r (by decide) (by decide)
    have hdiv_lq := exactVal_ibin_s64 (op := .div) hrow64 hlq64 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
      (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := 0) (by
        simp only [IBin.eval, show (sz.Lq : ℤ) ≠ 0 by omega, show (sz.Lq : ℤ) ≠ -1 by omega,
          false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
        rw [Int.tdiv_eq_ediv_of_nonneg (Nat.cast_nonneg _), Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by omega)]; rfl)
    have hdiv_h := exactVal_ibin_s64 (op := .div) hdiv_lq hh64 (by decide) (by decide) (by decide) (by decide) (r := 0) (by decide)
    have hrem_h := exactVal_ibin_s64 (op := .rem) hdiv_lq hh64 (by decide) (by decide) (by decide) (by decide) (r := 0) (by decide)
    have hrem_lq := exactVal_ibin_s64 (op := .rem) hrow64 hlq64 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
      (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := ((4 * cid.x + t' % 4 : Nat) : ℤ)) (by
        simp only [IBin.eval, show (sz.Lq : ℤ) ≠ 0 by omega, show (sz.Lq : ℤ) ≠ -1 by omega,
          reduceCtorEq, false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
        rw [Int.tmod_eq_emod_of_nonneg (Nat.cast_nonneg _), Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega),
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
    have hi1 := evalInt_of_exactVal_noMath (by decide) hdiv_h
    have hi2 := evalInt_of_exactVal_noMath (by decide) hrem_h
    have hi3 := evalInt_of_exactVal_noMath (by decide) hrem_lq
    change List.mapM (evalInt envR M₀) [_, _, _, _] = some idx at hidx
    rw [List.mapM_cons, hi0, List.mapM_cons, hi1, List.mapM_cons, hi2, List.mapM_cons, hi3] at hidx
    simp only [List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hidx
    exact hidx.symm
  dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
  injection hview with hv_eq; subst hv_eq
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.of] at hfl
  injection hfl with hfl_eq; subst hfl_eq
  let e : (Shape.dim sz.Nsplit fun _ => Shape.dim sz.B fun _ => Shape.dim sz.H fun _ => Shape.dim sz.Lq fun _ => Shape.scalar).Index :=
    ⟨⟨t' / 4 + 32, hsp_lt⟩, ⟨0, by have := cf.hB; omega⟩, ⟨0, by have := cf.hH; omega⟩, ⟨4 * cid.x + t' % 4, hr⟩, ()⟩
  obtain ⟨target, wt, hev, hwt, hbytes, hld⟩ := hload_at e (by rw [hidx_eval]; dsimp only [e, Shape.Index.toInts]; rfl)
  have htarget_fp32 : ∀ (offExpr : Layout.Expr) (p0 : ℤ) (target : SrcType),
      eval binding params L M₀ (Layout.Expr.var "params.softmax_lseaccum_ptr" + offExpr) = some (.pointer p0 target) →
      target = .float .fp32 := by
    intro offExpr p0 target hev
    dsimp only [Spec.Lowering.eval] at hev
    cases h1 : srcVar binding params L "params.softmax_lseaccum_ptr" with
    | none => simp [h1] at hev
    | some v1 =>
      rw [h1] at hev
      cases h2 : eval binding params L M₀ offExpr with
      | none => simp [h2] at hev
      | some v2 =>
        rw [h2] at hev
        have hv1 : ∃ pa, v1 = .pointer pa (.float .fp32) := by
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, cf.hint_168] at h1
          exact ⟨_, h1.symm⟩
        obtain ⟨pa, rfl⟩ := hv1
        cases v2 with
        | int off => simp [SrcValue.add, SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32] at hev; exact hev.2.symm
        | _ => simp [SrcValue.add] at hev
  dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
    Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, e, cast_eq] at hev
  have htarget_eq : target = .float .fp32 := htarget_fp32 _ a target hev
  have hwt_eq : wt = .w32 := by rw [htarget_eq] at hwt; simp [SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32] at hwt; exact hwt.symm
  subst hwt_eq
  have hload_a : MemRead.load M₀ a.toNat .w32 =
      some (.num .fp32 (toExt (i.softmax_lseaccum ⟨t' / 4 + 32, hsp_lt⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ ⟨4 * cid.x + t' % 4, hr⟩))) := by
    refine hld .fp32 _ htarget_eq ?_
    dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
      Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, e, cast_eq]
    exact Spec.Lowering.srcValue_extendedReal _
  have haddr_eq : r0.addr = Numerics.t_107 := symEq_eq (by decide)
  rw [haddr_eq] at ha_ev
  have hagree_addr : Numerics.t_107.evalVal (envAt env 0 (t' : ℤ) kv) M₀ = Numerics.t_107.evalVal envR M₀ := by
    have hagree_it : EnvCtaAgree (envAt envR 0 (t' : ℤ) kv) (envAt env 0 (t' : ℤ) kv) := by
      intro v hv hs
      simp only [envAt]
      by_cases h1 : v = .tid
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : v = .iter 0
        · simp [h2]
        · simp only [h2, ↓reduceIte]
          rw [hbase v hv]
          simp only [writeBaseEnv, envAt, h1, h2, ↓reduceIte, envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal]
          cases v with
          | tid => exact absurd rfl h1
          | sreg sr => cases sr <;> simp [isThreadLocalSreg] at hs <;> simp [threadEnv, Launch.sreg]
          | _ => rfl
    rw [hagree_it.evalVal_eq (by decide)]
    exact evalVal_eq_of_termUsesOnly
      (fun v => match v with | .iter 0 => false | .readAt .. | .carriedAt .. | .familyAt .. | .wgElemAt .. => false | _ => true)
      (fun v hv => by
        simp only [envAt]
        by_cases h1 : v = .tid
        · subst h1; simp [htid_r]
        · have h2 : v ≠ .iter 0 := by intro h; subst h; simp at hv
          simp [h1, h2])
      (fun _ _ _ _ _ hv => by simp at hv)
      (fun _ _ _ _ _ hv => by simp at hv)
      (fun _ _ _ _ _ _ hv => by simp at hv)
      Numerics.t_107 (by decide)
  have haddr_e : exactVal (envAt env 0 (t' : ℤ) kv) M₀ Numerics.t_107 = some (.int a) := by
    rw [exactVal, readExp_of_noMathOps (by decide : noMathOps Numerics.t_107 = true), hagree_addr]
    change evalInt envR M₀ Numerics.t_107 = some a at ha_ev
    unfold evalInt at ha_ev
    cases h : Numerics.t_107.evalVal envR M₀ with
    | none => rw [h] at ha_ev; cases ha_ev
    | some v => rw [h] at ha_ev; cases v with | int z => cases ha_ev; rfl | num _ _ => cases ha_ev | pair _ _ => cases ha_ev
  change exactVal (envAt env 0 (t' : ℤ) kv) M₀ (.app1 (.initCell .w32) Numerics.t_107) = _
  rw [exactVal_initCell haddr_e ha0, hload_a]
private theorem eval_lseaccum_part2
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : (memSpec (𝕜 := ℝ)).In sz}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t t' : Nat} {kv : ℤ}
    (cf : CoreFacts L sz) (hsafe : Structural.SafeCombineAll L M₀ sz)
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (hM : MemIntFits M₀)
    (hspec : (memSpec (𝕜 := ℝ)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀)
    (hcuts : Structural.summary.CutValSatisfies L M₀ cuts)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (ht' : t' < 128) (hsp_lt : t' / 4 + 64 < sz.Nsplit)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀) :
    have hr : 4 * cid.x + t' % 4 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    exactVal (envAt env 0 (t' : ℤ) kv) M₀ Numerics.rd_6.body =
      some (.num .fp32 (toExt (i.softmax_lseaccum ⟨t' / 4 + 64, hsp_lt⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ ⟨4 * cid.x + t' % 4, hr⟩))) := by
  intro hr
  have hgrid' : InGrid L Structural.summary.ntid cid t' := by
    refine ⟨hcx, hcy, hcz, ?_⟩; simpa [show Structural.summary.ntid = 128 from rfl] using ht'
  have hr_get : Structural.summary.reads[2]? = some (Structural.summary.reads[2]'(by decide)) := rfl
  have hread := Structural.lseaccum_reads_land_under_safe L M₀ sz s i cuts hsafe.1 hL hM hspec.2.2.1 hpre hcuts
    _ (List.mem_of_getElem? hr_get) rfl
  set r0 := Structural.summary.reads[2]'(by decide)
  set envR := cutIterEnv cuts L cid t' none 0
  have htid_r : envR .tid = some (.int t') := by simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hv_r : ∀ v z, (if v == .tid then some (t' : ℤ) else none) = some z → envR v = some (.int z) := by
    intro v z hv'; split_ifs at hv' with hv; cases hv'; rw [beq_iff_eq.mp hv]; exact htid_r
  have hcta_r := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t') (env := envR) cf hcx (fun _ _ _ _ _ _ => rfl)
  have hchk_sp_row : ((List.range 128).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_108 == some ((t0 / 4 + 64 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_102 == some ((t0 % 4 : Nat) : ℤ)) = true := by decide
  have hsp_row := List.all_eq_true.mp hchk_sp_row t' (List.mem_range.mpr ht')
  simp only [Bool.and_eq_true] at hsp_row
  have hsp_r := exactVal_of_evalPureIntOver (env := envR) (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp hsp_row.1)
  have hrow_r := exactVal_of_evalPureIntOver (env := envR) (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp hsp_row.2)
  have h444_r : exactVal envR M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)) := by
    rw [exactVal_var]; simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_444]
  have hge_s : exactVal envR M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) Numerics.t_108 (.var (.param 444 .w32))) = some (.int 0) := by
    have h := exactVal_setp_s32 (c := .ge) hsp_r h444_r (Nat.cast_nonneg _) (by omega)
      (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
    simp only [Cmp.eval, decide_eq_true_eq, show ¬ ((sz.Nsplit : ℤ) ≤ ((t' / 4 + 64 : Nat) : ℤ)) by omega, ↓reduceIte] at h
    exact h
  have hle_r : exactVal envR M₀ Numerics.t_103 = some (.int 0) := by
    have h := exactVal_setp_s64 (c := .le) hcta_r.2.2.1 hrow_r (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
      (Nat.cast_nonneg _) (by omega)
    simp only [Cmp.eval, decide_eq_true_eq, show ¬ (((sz.Lq - 4 * cid.x : Nat) : ℤ) ≤ ((t' % 4 : Nat) : ℤ)) by omega, ↓reduceIte] at h
    exact h
  have hgd_eq : r0.guard = .app1 .pnot (.app2 (.pbin .or)
      (.app2 (.setp .ge { basic := .s, width := .w32 }) Numerics.t_108 (.var (.param 444 .w32)))
      Numerics.t_103) := symEq_eq (by decide)
  have hguard : HoldsIn envR M₀ r0.guard := by
    rw [hgd_eq]
    have hg_ex : exactVal envR M₀ (.app1 .pnot (.app2 (.pbin .or)
        (.app2 (.setp .ge { basic := .s, width := .w32 }) Numerics.t_108 (.var (.param 444 .w32)))
        Numerics.t_103)) = some (.int 1) :=
      exactVal_app1_int rfl (exactVal_app2_int rfl hge_s hle_r rfl) rfl
    rwa [exactVal, readExp_of_noMathOps (by decide)] at hg_ex
  have hlay : ((memSpec (𝕜 := ℝ)).spec sz).Layout = some _ := rfl
  have hmem_sz : ViewsInMemory ((memSpec (𝕜 := ℝ)).spec sz) params binding L M₀ := (hspec.2.2.2.2.2 sz s i hpre).1
  obtain ⟨view, hview, f_layout, hfl, idx, hidx, a, ha_ev, ha0, halt, hload_at⟩ :=
    load_span1_of_readEventLands (r := r0) (iter := 0) (hlift := rfl) Structural.view_forms hmem_sz hpre hread hgrid' rfl hguard hlay
  have hidx_eval : idx = [((t' / 4 + 64 : Nat) : ℤ), 0, 0, ((4 * cid.x + t' % 4 : Nat) : ℤ)] := by
    have hcx_ev : exactVal envR M₀ (.var (.sreg .ctaidX)) = some (.int (cid.x : ℤ)) := by
      rw [exactVal_var]; simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, Launch.sreg]
    have h96_r : exactVal envR M₀ (.var (.param 96 .w32)) = some (.int 1) := by
      rw [exactVal_var]; simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_96]
    have h180_r : exactVal envR M₀ (.var (.param 180 .w32)) = some (.int (sz.Lq : ℤ)) := by
      rw [exactVal_var]; simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_180]
    have hchk_rem4 : ((List.range 128).all fun t0 =>
        evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none)
          (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .div { basic := .s, width := .w32 }) (.var .tid) (.const 4))) == some ((t0 / 4 : Nat) : ℤ) &&
        evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none)
          (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .rem { basic := .s, width := .w32 }) (.var .tid) (.const 4))) == some ((t0 % 4 : Nat) : ℤ)) = true := by decide
    have hdiv_rem := List.all_eq_true.mp hchk_rem4 t' (List.mem_range.mpr ht')
    simp only [Bool.and_eq_true] at hdiv_rem
    have hchk_i0 : ((List.range 128).all fun t0 =>
        evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none)
          (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const 64)
            (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .div { basic := .s, width := .w32 }) (.var .tid) (.const 4)))) == some ((t0 / 4 + 64 : Nat) : ℤ)) = true := by decide
    have hi0 := evalInt_of_exactVal_noMath (by decide) (exactVal_of_evalPureIntOver (env := envR) (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp (List.all_eq_true.mp hchk_i0 t' (List.mem_range.mpr ht'))))
    have hrem4 := exactVal_of_evalPureIntOver (env := envR) (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp hdiv_rem.2)
    have hcx64 := exactVal_cvt_s32_to_s64 (dstS := false) hcx_ev (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    have hcx4 := exactVal_ibin_s64 (op := .mulLo) hcx64 (exactVal_const envR M₀ (4 : ℤ))
      (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (by decide) (by decide) (r := ((4 * cid.x : Nat) : ℤ)) (by
        simp only [IBin.eval, Option.map_some, Option.some.injEq]
        rw [show (cid.x : ℤ) * 4 = ((4 * cid.x : Nat) : ℤ) by push_cast; ring, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
    have hrow64 := exactVal_ibin_s64 (op := .add) hrem4 hcx4
      (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := ((4 * cid.x + t' % 4 : Nat) : ℤ)) (by
        simp only [IBin.eval, Option.map_some, Option.some.injEq]
        rw [show ((t' % 4 : Nat) : ℤ) + ((4 * cid.x : Nat) : ℤ) = ((4 * cid.x + t' % 4 : Nat) : ℤ) by push_cast; ring,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
    have hlq64 := exactVal_cvt_s32_to_s64 (dstS := false) h180_r (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    have hh64 := exactVal_cvt_s32_to_s64 (dstS := false) h96_r (by decide) (by decide)
    have hdiv_lq := exactVal_ibin_s64 (op := .div) hrow64 hlq64 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
      (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := 0) (by
        simp only [IBin.eval, show (sz.Lq : ℤ) ≠ 0 by omega, show (sz.Lq : ℤ) ≠ -1 by omega,
          false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
        rw [Int.tdiv_eq_ediv_of_nonneg (Nat.cast_nonneg _), Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by omega)]; rfl)
    have hdiv_h := exactVal_ibin_s64 (op := .div) hdiv_lq hh64 (by decide) (by decide) (by decide) (by decide) (r := 0) (by decide)
    have hrem_h := exactVal_ibin_s64 (op := .rem) hdiv_lq hh64 (by decide) (by decide) (by decide) (by decide) (r := 0) (by decide)
    have hrem_lq := exactVal_ibin_s64 (op := .rem) hrow64 hlq64 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
      (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := ((4 * cid.x + t' % 4 : Nat) : ℤ)) (by
        simp only [IBin.eval, show (sz.Lq : ℤ) ≠ 0 by omega, show (sz.Lq : ℤ) ≠ -1 by omega,
          reduceCtorEq, false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
        rw [Int.tmod_eq_emod_of_nonneg (Nat.cast_nonneg _), Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega),
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
    have hi1 := evalInt_of_exactVal_noMath (by decide) hdiv_h
    have hi2 := evalInt_of_exactVal_noMath (by decide) hrem_h
    have hi3 := evalInt_of_exactVal_noMath (by decide) hrem_lq
    change List.mapM (evalInt envR M₀) [_, _, _, _] = some idx at hidx
    rw [List.mapM_cons, hi0, List.mapM_cons, hi1, List.mapM_cons, hi2, List.mapM_cons, hi3] at hidx
    simp only [List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hidx
    exact hidx.symm
  dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
  injection hview with hv_eq; subst hv_eq
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.of] at hfl
  injection hfl with hfl_eq; subst hfl_eq
  let e : (Shape.dim sz.Nsplit fun _ => Shape.dim sz.B fun _ => Shape.dim sz.H fun _ => Shape.dim sz.Lq fun _ => Shape.scalar).Index :=
    ⟨⟨t' / 4 + 64, hsp_lt⟩, ⟨0, by have := cf.hB; omega⟩, ⟨0, by have := cf.hH; omega⟩, ⟨4 * cid.x + t' % 4, hr⟩, ()⟩
  obtain ⟨target, wt, hev, hwt, hbytes, hld⟩ := hload_at e (by rw [hidx_eval]; dsimp only [e, Shape.Index.toInts]; rfl)
  have htarget_fp32 : ∀ (offExpr : Layout.Expr) (p0 : ℤ) (target : SrcType),
      eval binding params L M₀ (Layout.Expr.var "params.softmax_lseaccum_ptr" + offExpr) = some (.pointer p0 target) →
      target = .float .fp32 := by
    intro offExpr p0 target hev
    dsimp only [Spec.Lowering.eval] at hev
    cases h1 : srcVar binding params L "params.softmax_lseaccum_ptr" with
    | none => simp [h1] at hev
    | some v1 =>
      rw [h1] at hev
      cases h2 : eval binding params L M₀ offExpr with
      | none => simp [h2] at hev
      | some v2 =>
        rw [h2] at hev
        have hv1 : ∃ pa, v1 = .pointer pa (.float .fp32) := by
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, cf.hint_168] at h1
          exact ⟨_, h1.symm⟩
        obtain ⟨pa, rfl⟩ := hv1
        cases v2 with
        | int off => simp [SrcValue.add, SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32] at hev; exact hev.2.symm
        | _ => simp [SrcValue.add] at hev
  dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
    Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, e, cast_eq] at hev
  have htarget_eq : target = .float .fp32 := htarget_fp32 _ a target hev
  have hwt_eq : wt = .w32 := by rw [htarget_eq] at hwt; simp [SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32] at hwt; exact hwt.symm
  subst hwt_eq
  have hload_a : MemRead.load M₀ a.toNat .w32 =
      some (.num .fp32 (toExt (i.softmax_lseaccum ⟨t' / 4 + 64, hsp_lt⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ ⟨4 * cid.x + t' % 4, hr⟩))) := by
    refine hld .fp32 _ htarget_eq ?_
    dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
      Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, e, cast_eq]
    exact Spec.Lowering.srcValue_extendedReal _
  have haddr_eq : r0.addr = Numerics.t_109 := symEq_eq (by decide)
  rw [haddr_eq] at ha_ev
  have hagree_addr : Numerics.t_109.evalVal (envAt env 0 (t' : ℤ) kv) M₀ = Numerics.t_109.evalVal envR M₀ := by
    have hagree_it : EnvCtaAgree (envAt envR 0 (t' : ℤ) kv) (envAt env 0 (t' : ℤ) kv) := by
      intro v hv hs
      simp only [envAt]
      by_cases h1 : v = .tid
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : v = .iter 0
        · simp [h2]
        · simp only [h2, ↓reduceIte]
          rw [hbase v hv]
          simp only [writeBaseEnv, envAt, h1, h2, ↓reduceIte, envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal]
          cases v with
          | tid => exact absurd rfl h1
          | sreg sr => cases sr <;> simp [isThreadLocalSreg] at hs <;> simp [threadEnv, Launch.sreg]
          | _ => rfl
    rw [hagree_it.evalVal_eq (by decide)]
    exact evalVal_eq_of_termUsesOnly
      (fun v => match v with | .iter 0 => false | .readAt .. | .carriedAt .. | .familyAt .. | .wgElemAt .. => false | _ => true)
      (fun v hv => by
        simp only [envAt]
        by_cases h1 : v = .tid
        · subst h1; simp [htid_r]
        · have h2 : v ≠ .iter 0 := by intro h; subst h; simp at hv
          simp [h1, h2])
      (fun _ _ _ _ _ hv => by simp at hv)
      (fun _ _ _ _ _ hv => by simp at hv)
      (fun _ _ _ _ _ _ hv => by simp at hv)
      Numerics.t_109 (by decide)
  have haddr_e : exactVal (envAt env 0 (t' : ℤ) kv) M₀ Numerics.t_109 = some (.int a) := by
    rw [exactVal, readExp_of_noMathOps (by decide : noMathOps Numerics.t_109 = true), hagree_addr]
    change evalInt envR M₀ Numerics.t_109 = some a at ha_ev
    unfold evalInt at ha_ev
    cases h : Numerics.t_109.evalVal envR M₀ with
    | none => rw [h] at ha_ev; cases ha_ev
    | some v => rw [h] at ha_ev; cases v with | int z => cases ha_ev; rfl | num _ _ => cases ha_ev | pair _ _ => cases ha_ev
  change exactVal (envAt env 0 (t' : ℤ) kv) M₀ (.app1 (.initCell .w32) Numerics.t_109) = _
  rw [exactVal_initCell haddr_e ha0, hload_a]
private theorem eval_lseaccum_part3
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : (memSpec (𝕜 := ℝ)).In sz}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t t' : Nat} {kv : ℤ}
    (cf : CoreFacts L sz) (hsafe : Structural.SafeCombineAll L M₀ sz)
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (hM : MemIntFits M₀)
    (hspec : (memSpec (𝕜 := ℝ)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀)
    (hcuts : Structural.summary.CutValSatisfies L M₀ cuts)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (ht' : t' < 128) (hsp_lt : t' / 4 + 96 < sz.Nsplit)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀) :
    have hr : 4 * cid.x + t' % 4 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    exactVal (envAt env 0 (t' : ℤ) kv) M₀ Numerics.rd_8.body =
      some (.num .fp32 (toExt (i.softmax_lseaccum ⟨t' / 4 + 96, hsp_lt⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ ⟨4 * cid.x + t' % 4, hr⟩))) := by
  intro hr
  have hgrid' : InGrid L Structural.summary.ntid cid t' := by
    refine ⟨hcx, hcy, hcz, ?_⟩; simpa [show Structural.summary.ntid = 128 from rfl] using ht'
  have hr_get : Structural.summary.reads[3]? = some (Structural.summary.reads[3]'(by decide)) := rfl
  have hread := Structural.lseaccum_reads_land_under_safe L M₀ sz s i cuts hsafe.1 hL hM hspec.2.2.1 hpre hcuts
    _ (List.mem_of_getElem? hr_get) rfl
  set r0 := Structural.summary.reads[3]'(by decide)
  set envR := cutIterEnv cuts L cid t' none 0
  have htid_r : envR .tid = some (.int t') := by simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hv_r : ∀ v z, (if v == .tid then some (t' : ℤ) else none) = some z → envR v = some (.int z) := by
    intro v z hv'; split_ifs at hv' with hv; cases hv'; rw [beq_iff_eq.mp hv]; exact htid_r
  have hcta_r := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t') (env := envR) cf hcx (fun _ _ _ _ _ _ => rfl)
  have hchk_sp_row : ((List.range 128).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_110 == some ((t0 / 4 + 96 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_102 == some ((t0 % 4 : Nat) : ℤ)) = true := by decide
  have hsp_row := List.all_eq_true.mp hchk_sp_row t' (List.mem_range.mpr ht')
  simp only [Bool.and_eq_true] at hsp_row
  have hsp_r := exactVal_of_evalPureIntOver (env := envR) (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp hsp_row.1)
  have hrow_r := exactVal_of_evalPureIntOver (env := envR) (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp hsp_row.2)
  have h444_r : exactVal envR M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)) := by
    rw [exactVal_var]; simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_444]
  have hge_s : exactVal envR M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) Numerics.t_110 (.var (.param 444 .w32))) = some (.int 0) := by
    have h := exactVal_setp_s32 (c := .ge) hsp_r h444_r (Nat.cast_nonneg _) (by omega)
      (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
    simp only [Cmp.eval, decide_eq_true_eq, show ¬ ((sz.Nsplit : ℤ) ≤ ((t' / 4 + 96 : Nat) : ℤ)) by omega, ↓reduceIte] at h
    exact h
  have hle_r : exactVal envR M₀ Numerics.t_103 = some (.int 0) := by
    have h := exactVal_setp_s64 (c := .le) hcta_r.2.2.1 hrow_r (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
      (Nat.cast_nonneg _) (by omega)
    simp only [Cmp.eval, decide_eq_true_eq, show ¬ (((sz.Lq - 4 * cid.x : Nat) : ℤ) ≤ ((t' % 4 : Nat) : ℤ)) by omega, ↓reduceIte] at h
    exact h
  have hgd_eq : r0.guard = .app1 .pnot (.app2 (.pbin .or)
      (.app2 (.setp .ge { basic := .s, width := .w32 }) Numerics.t_110 (.var (.param 444 .w32)))
      Numerics.t_103) := symEq_eq (by decide)
  have hguard : HoldsIn envR M₀ r0.guard := by
    rw [hgd_eq]
    have hg_ex : exactVal envR M₀ (.app1 .pnot (.app2 (.pbin .or)
        (.app2 (.setp .ge { basic := .s, width := .w32 }) Numerics.t_110 (.var (.param 444 .w32)))
        Numerics.t_103)) = some (.int 1) :=
      exactVal_app1_int rfl (exactVal_app2_int rfl hge_s hle_r rfl) rfl
    rwa [exactVal, readExp_of_noMathOps (by decide)] at hg_ex
  have hlay : ((memSpec (𝕜 := ℝ)).spec sz).Layout = some _ := rfl
  have hmem_sz : ViewsInMemory ((memSpec (𝕜 := ℝ)).spec sz) params binding L M₀ := (hspec.2.2.2.2.2 sz s i hpre).1
  obtain ⟨view, hview, f_layout, hfl, idx, hidx, a, ha_ev, ha0, halt, hload_at⟩ :=
    load_span1_of_readEventLands (r := r0) (iter := 0) (hlift := rfl) Structural.view_forms hmem_sz hpre hread hgrid' rfl hguard hlay
  have hidx_eval : idx = [((t' / 4 + 96 : Nat) : ℤ), 0, 0, ((4 * cid.x + t' % 4 : Nat) : ℤ)] := by
    have hcx_ev : exactVal envR M₀ (.var (.sreg .ctaidX)) = some (.int (cid.x : ℤ)) := by
      rw [exactVal_var]; simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, Launch.sreg]
    have h96_r : exactVal envR M₀ (.var (.param 96 .w32)) = some (.int 1) := by
      rw [exactVal_var]; simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_96]
    have h180_r : exactVal envR M₀ (.var (.param 180 .w32)) = some (.int (sz.Lq : ℤ)) := by
      rw [exactVal_var]; simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_180]
    have hchk_rem4 : ((List.range 128).all fun t0 =>
        evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none)
          (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .div { basic := .s, width := .w32 }) (.var .tid) (.const 4))) == some ((t0 / 4 : Nat) : ℤ) &&
        evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none)
          (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .rem { basic := .s, width := .w32 }) (.var .tid) (.const 4))) == some ((t0 % 4 : Nat) : ℤ)) = true := by decide
    have hdiv_rem := List.all_eq_true.mp hchk_rem4 t' (List.mem_range.mpr ht')
    simp only [Bool.and_eq_true] at hdiv_rem
    have hchk_i0 : ((List.range 128).all fun t0 =>
        evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none)
          (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const 96)
            (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .div { basic := .s, width := .w32 }) (.var .tid) (.const 4)))) == some ((t0 / 4 + 96 : Nat) : ℤ)) = true := by decide
    have hi0 := evalInt_of_exactVal_noMath (by decide) (exactVal_of_evalPureIntOver (env := envR) (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp (List.all_eq_true.mp hchk_i0 t' (List.mem_range.mpr ht'))))
    have hrem4 := exactVal_of_evalPureIntOver (env := envR) (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp hdiv_rem.2)
    have hcx64 := exactVal_cvt_s32_to_s64 (dstS := false) hcx_ev (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    have hcx4 := exactVal_ibin_s64 (op := .mulLo) hcx64 (exactVal_const envR M₀ (4 : ℤ))
      (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (by decide) (by decide) (r := ((4 * cid.x : Nat) : ℤ)) (by
        simp only [IBin.eval, Option.map_some, Option.some.injEq]
        rw [show (cid.x : ℤ) * 4 = ((4 * cid.x : Nat) : ℤ) by push_cast; ring, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
    have hrow64 := exactVal_ibin_s64 (op := .add) hrem4 hcx4
      (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := ((4 * cid.x + t' % 4 : Nat) : ℤ)) (by
        simp only [IBin.eval, Option.map_some, Option.some.injEq]
        rw [show ((t' % 4 : Nat) : ℤ) + ((4 * cid.x : Nat) : ℤ) = ((4 * cid.x + t' % 4 : Nat) : ℤ) by push_cast; ring,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
    have hlq64 := exactVal_cvt_s32_to_s64 (dstS := false) h180_r (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    have hh64 := exactVal_cvt_s32_to_s64 (dstS := false) h96_r (by decide) (by decide)
    have hdiv_lq := exactVal_ibin_s64 (op := .div) hrow64 hlq64 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
      (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := 0) (by
        simp only [IBin.eval, show (sz.Lq : ℤ) ≠ 0 by omega, show (sz.Lq : ℤ) ≠ -1 by omega,
          false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
        rw [Int.tdiv_eq_ediv_of_nonneg (Nat.cast_nonneg _), Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by omega)]; rfl)
    have hdiv_h := exactVal_ibin_s64 (op := .div) hdiv_lq hh64 (by decide) (by decide) (by decide) (by decide) (r := 0) (by decide)
    have hrem_h := exactVal_ibin_s64 (op := .rem) hdiv_lq hh64 (by decide) (by decide) (by decide) (by decide) (r := 0) (by decide)
    have hrem_lq := exactVal_ibin_s64 (op := .rem) hrow64 hlq64 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
      (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := ((4 * cid.x + t' % 4 : Nat) : ℤ)) (by
        simp only [IBin.eval, show (sz.Lq : ℤ) ≠ 0 by omega, show (sz.Lq : ℤ) ≠ -1 by omega,
          reduceCtorEq, false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
        rw [Int.tmod_eq_emod_of_nonneg (Nat.cast_nonneg _), Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega),
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
    have hi1 := evalInt_of_exactVal_noMath (by decide) hdiv_h
    have hi2 := evalInt_of_exactVal_noMath (by decide) hrem_h
    have hi3 := evalInt_of_exactVal_noMath (by decide) hrem_lq
    change List.mapM (evalInt envR M₀) [_, _, _, _] = some idx at hidx
    rw [List.mapM_cons, hi0, List.mapM_cons, hi1, List.mapM_cons, hi2, List.mapM_cons, hi3] at hidx
    simp only [List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hidx
    exact hidx.symm
  dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
  injection hview with hv_eq; subst hv_eq
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.of] at hfl
  injection hfl with hfl_eq; subst hfl_eq
  let e : (Shape.dim sz.Nsplit fun _ => Shape.dim sz.B fun _ => Shape.dim sz.H fun _ => Shape.dim sz.Lq fun _ => Shape.scalar).Index :=
    ⟨⟨t' / 4 + 96, hsp_lt⟩, ⟨0, by have := cf.hB; omega⟩, ⟨0, by have := cf.hH; omega⟩, ⟨4 * cid.x + t' % 4, hr⟩, ()⟩
  obtain ⟨target, wt, hev, hwt, hbytes, hld⟩ := hload_at e (by rw [hidx_eval]; dsimp only [e, Shape.Index.toInts]; rfl)
  have htarget_fp32 : ∀ (offExpr : Layout.Expr) (p0 : ℤ) (target : SrcType),
      eval binding params L M₀ (Layout.Expr.var "params.softmax_lseaccum_ptr" + offExpr) = some (.pointer p0 target) →
      target = .float .fp32 := by
    intro offExpr p0 target hev
    dsimp only [Spec.Lowering.eval] at hev
    cases h1 : srcVar binding params L "params.softmax_lseaccum_ptr" with
    | none => simp [h1] at hev
    | some v1 =>
      rw [h1] at hev
      cases h2 : eval binding params L M₀ offExpr with
      | none => simp [h2] at hev
      | some v2 =>
        rw [h2] at hev
        have hv1 : ∃ pa, v1 = .pointer pa (.float .fp32) := by
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, cf.hint_168] at h1
          exact ⟨_, h1.symm⟩
        obtain ⟨pa, rfl⟩ := hv1
        cases v2 with
        | int off => simp [SrcValue.add, SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32] at hev; exact hev.2.symm
        | _ => simp [SrcValue.add] at hev
  dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
    Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, e, cast_eq] at hev
  have htarget_eq : target = .float .fp32 := htarget_fp32 _ a target hev
  have hwt_eq : wt = .w32 := by rw [htarget_eq] at hwt; simp [SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32] at hwt; exact hwt.symm
  subst hwt_eq
  have hload_a : MemRead.load M₀ a.toNat .w32 =
      some (.num .fp32 (toExt (i.softmax_lseaccum ⟨t' / 4 + 96, hsp_lt⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ ⟨4 * cid.x + t' % 4, hr⟩))) := by
    refine hld .fp32 _ htarget_eq ?_
    dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
      Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, e, cast_eq]
    exact Spec.Lowering.srcValue_extendedReal _
  have haddr_eq : r0.addr = Numerics.t_111 := symEq_eq (by decide)
  rw [haddr_eq] at ha_ev
  have hagree_addr : Numerics.t_111.evalVal (envAt env 0 (t' : ℤ) kv) M₀ = Numerics.t_111.evalVal envR M₀ := by
    have hagree_it : EnvCtaAgree (envAt envR 0 (t' : ℤ) kv) (envAt env 0 (t' : ℤ) kv) := by
      intro v hv hs
      simp only [envAt]
      by_cases h1 : v = .tid
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : v = .iter 0
        · simp [h2]
        · simp only [h2, ↓reduceIte]
          rw [hbase v hv]
          simp only [writeBaseEnv, envAt, h1, h2, ↓reduceIte, envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal]
          cases v with
          | tid => exact absurd rfl h1
          | sreg sr => cases sr <;> simp [isThreadLocalSreg] at hs <;> simp [threadEnv, Launch.sreg]
          | _ => rfl
    rw [hagree_it.evalVal_eq (by decide)]
    exact evalVal_eq_of_termUsesOnly
      (fun v => match v with | .iter 0 => false | .readAt .. | .carriedAt .. | .familyAt .. | .wgElemAt .. => false | _ => true)
      (fun v hv => by
        simp only [envAt]
        by_cases h1 : v = .tid
        · subst h1; simp [htid_r]
        · have h2 : v ≠ .iter 0 := by intro h; subst h; simp at hv
          simp [h1, h2])
      (fun _ _ _ _ _ hv => by simp at hv)
      (fun _ _ _ _ _ hv => by simp at hv)
      (fun _ _ _ _ _ _ hv => by simp at hv)
      Numerics.t_111 (by decide)
  have haddr_e : exactVal (envAt env 0 (t' : ℤ) kv) M₀ Numerics.t_111 = some (.int a) := by
    rw [exactVal, readExp_of_noMathOps (by decide : noMathOps Numerics.t_111 = true), hagree_addr]
    change evalInt envR M₀ Numerics.t_111 = some a at ha_ev
    unfold evalInt at ha_ev
    cases h : Numerics.t_111.evalVal envR M₀ with
    | none => rw [h] at ha_ev; cases ha_ev
    | some v => rw [h] at ha_ev; cases v with | int z => cases ha_ev; rfl | num _ _ => cases ha_ev | pair _ _ => cases ha_ev
  change exactVal (envAt env 0 (t' : ℤ) kv) M₀ (.app1 (.initCell .w32) Numerics.t_111) = _
  rw [exactVal_initCell haddr_e ha0, hload_a]

private def baseLeaf : Nat → SymTerm
  | 0 => Numerics.t_112 | 1 => Numerics.t_113 | 2 => Numerics.t_114 | 3 => Numerics.t_115
  | _ => .unknown

private def fd0U (t0 p0 q : Nat) : ℤ :=
  let sub : Nat := (20 * (t0 % 32) + 4 * (t0 / 32) + 640 * p0 + (2 ^ 32 - 640 * q)) % 2 ^ 32
  ((((sub % 20) / 4 + (sub / 20) * 4) % 2 ^ 32 : Nat) : ℤ)

private def fd0OvU_0 (t0 p0 : Nat) (x : SymTerm) : Option ℤ :=
  if symEq x Numerics.t_321 then some (fd0U t0 p0 0)
  else if symEq x Numerics.t_319 then some ((20 * (t0 % 32) + 4 * (t0 / 32) + 640 * p0 : Nat) : ℤ)
  else none

set_option maxHeartbeats 2000000 in
private theorem fd0_hit_chk_0 : ((List.range 128).all fun t0 => (List.range 4).all fun p0 =>
    evalPureIntOver (fun _ => none) (fd0OvU_0 t0 p0) Numerics.t_325 == some (if 0 == p0 then 1 else 0)) = true := by decide
private def fd0OvU_1 (t0 p0 : Nat) (x : SymTerm) : Option ℤ :=
  if symEq x Numerics.t_328 then some (fd0U t0 p0 1)
  else if symEq x Numerics.t_319 then some ((20 * (t0 % 32) + 4 * (t0 / 32) + 640 * p0 : Nat) : ℤ)
  else none

set_option maxHeartbeats 2000000 in
private theorem fd0_hit_chk_1 : ((List.range 128).all fun t0 => (List.range 4).all fun p0 =>
    evalPureIntOver (fun _ => none) (fd0OvU_1 t0 p0) Numerics.t_332 == some (if 1 == p0 then 1 else 0)) = true := by decide
private def fd0OvU_2 (t0 p0 : Nat) (x : SymTerm) : Option ℤ :=
  if symEq x Numerics.t_336 then some (fd0U t0 p0 2)
  else if symEq x Numerics.t_319 then some ((20 * (t0 % 32) + 4 * (t0 / 32) + 640 * p0 : Nat) : ℤ)
  else none

set_option maxHeartbeats 2000000 in
private theorem fd0_hit_chk_2 : ((List.range 128).all fun t0 => (List.range 4).all fun p0 =>
    evalPureIntOver (fun _ => none) (fd0OvU_2 t0 p0) Numerics.t_340 == some (if 2 == p0 then 1 else 0)) = true := by decide
private def fd0OvU_3 (t0 p0 : Nat) (x : SymTerm) : Option ℤ :=
  if symEq x Numerics.t_344 then some (fd0U t0 p0 3)
  else if symEq x Numerics.t_319 then some ((20 * (t0 % 32) + 4 * (t0 / 32) + 640 * p0 : Nat) : ℤ)
  else none

set_option maxHeartbeats 2000000 in
private theorem fd0_hit_chk_3 : ((List.range 128).all fun t0 => (List.range 4).all fun p0 =>
    evalPureIntOver (fun _ => none) (fd0OvU_3 t0 p0) Numerics.t_348 == some (if 3 == p0 then 1 else 0)) = true := by decide

set_option maxHeartbeats 4000000 in
private theorem eval_baseLeaf
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : (memSpec (𝕜 := ℝ)).In sz}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t tv p : Nat} {kv : ℤ}
    (cf : CoreFacts L sz) (hsafe : Structural.SafeCombineAll L M₀ sz)
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (hM : MemIntFits M₀)
    (hspec : (memSpec (𝕜 := ℝ)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀)
    (hcuts : Structural.summary.CutValSatisfies L M₀ cuts)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (htv : tv < 128) (hp : p < 4)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀) :
    have hr : 4 * cid.x + tv / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    ∃ v : Val ℝ, exactVal (envAt env 0 (tv : ℤ) kv) M₀ (baseLeaf p) = some v ∧
      FP.ofVal .fp32 v = some (toExt (rowLse i cf.hB cf.hH ⟨4 * cid.x + tv / 32, hr⟩ (p * 32 + tv % 32))) := by
  intro hr
  set envT := envAt env 0 (tv : ℤ) kv
  have htid_e : envT .tid = some (.int tv) := by simp [envT, envAt]
  have hiter_e : envT (.iter 0) = some (.int kv) := by simp [envT, envAt]
  set envP := envAtIndices env 0 (tv : ℤ) kv Numerics.fd_0.indices [(p : ℤ)]
  have htid_p : exactVal envP M₀ (.var .tid) = some (.int tv) := by
    rw [exactVal_var]; simp only [envP, envAtIndices, Numerics.fd_0, List.zip_cons_cons, List.zip_nil_right, List.lookup, envAt]; rfl
  have hv_p_tp : ∀ v z, (if v == .tid then some (tv : ℤ) else if v == .partIndex 192 0 then some (p : ℤ) else none) = some z → envP v = some (.int z) := by
    intro v z hv'; split_ifs at hv' with h1 h2
    · cases hv'; rw [beq_iff_eq.mp h1]
      simp only [envP, envAtIndices, Numerics.fd_0, List.zip_cons_cons, List.zip_nil_right, List.lookup, envAt]; rfl
    · cases hv'; rw [beq_iff_eq.mp h2]
      simp only [envP, envAtIndices, Numerics.fd_0, List.zip_cons_cons, List.zip_nil_right, List.lookup]; rfl
  have hchk_addr : ((List.range 128).all fun t0 => (List.range 4).all fun p0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else if v == .partIndex 192 0 then some (p0 : ℤ) else none) (fun _ => none) Numerics.t_319 ==
        some ((20 * (t0 % 32) + 4 * (t0 / 32) + 640 * p0 : Nat) : ℤ)) = true := by decide
  have haddr := exactVal_of_evalPureIntOver (env := envP) (M₀ := M₀) hv_p_tp (fun _ _ h => by cases h)
    (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk_addr tv (List.mem_range.mpr htv)) p (List.mem_range.mpr hp)))
  let ovA (t0 p0 : Nat) (x : SymTerm) : Option ℤ := if symEq x Numerics.t_319 then some ((20 * (t0 % 32) + 4 * (t0 / 32) + 640 * p0 : Nat) : ℤ) else none
  have hovA_ok : ∀ x z, ovA tv p x = some z → exactVal envP M₀ x = some (.int z) := by
    intro x z hx; dsimp only [ovA] at hx; split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact haddr
  have hchk_u : ((List.range 128).all fun t0 => (List.range 4).all fun p0 =>
      evalPureIntOver (fun _ => none) (ovA t0 p0) Numerics.t_321 == some (fd0U t0 p0 0) &&
      evalPureIntOver (fun _ => none) (ovA t0 p0) Numerics.t_328 == some (fd0U t0 p0 1) &&
      evalPureIntOver (fun _ => none) (ovA t0 p0) Numerics.t_336 == some (fd0U t0 p0 2) &&
      evalPureIntOver (fun _ => none) (ovA t0 p0) Numerics.t_344 == some (fd0U t0 p0 3)) = true := by decide
  have hcu := List.all_eq_true.mp (List.all_eq_true.mp hchk_u tv (List.mem_range.mpr htv)) p (List.mem_range.mpr hp)
  simp only [Bool.and_eq_true] at hcu
  obtain ⟨⟨⟨hu_0_ev, hu_1_ev⟩, hu_2_ev⟩, hu_3_ev⟩ := hcu
  have hu_0 := exactVal_of_evalPureIntOver (env := envP) (M₀ := M₀) (fun _ _ h => by cases h) hovA_ok (beq_iff_eq.mp hu_0_ev)
  have hu_1 := exactVal_of_evalPureIntOver (env := envP) (M₀ := M₀) (fun _ _ h => by cases h) hovA_ok (beq_iff_eq.mp hu_1_ev)
  have hu_2 := exactVal_of_evalPureIntOver (env := envP) (M₀ := M₀) (fun _ _ h => by cases h) hovA_ok (beq_iff_eq.mp hu_2_ev)
  have hu_3 := exactVal_of_evalPureIntOver (env := envP) (M₀ := M₀) (fun _ _ h => by cases h) hovA_ok (beq_iff_eq.mp hu_3_ev)
  have hhit_0 : exactVal envP M₀ Numerics.t_325 = some (.int (if 0 == p then 1 else 0)) := by
    exact exactVal_of_evalPureIntOver (env := envP) (M₀ := M₀) (fun _ _ h => by cases h)
      (fun x z hx => by
        dsimp only [fd0OvU_0] at hx
        by_cases h1 : symEq x Numerics.t_321 = true
        · simp only [h1, ↓reduceIte, Option.some.injEq] at hx; subst hx; rw [symEq_eq h1]; exact hu_0
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
          split_ifs at hx with h2; cases hx; rw [symEq_eq h2]; exact haddr)
      (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp fd0_hit_chk_0 tv (List.mem_range.mpr htv)) p (List.mem_range.mpr hp)))
  have hor_0 : exactVal envP M₀ Numerics.t_326 = some (.int (if 0 == p then 1 else 0)) := by
    by_cases hqp : 0 = p
    · have hqb : (0 == p) = true := beq_iff_eq.mpr hqp
      simp only [hqb, ↓reduceIte] at hhit_0 ⊢
      exact exactVal_pbin_or_1l hhit_0 (isIntVal_pbin (isIntVal_setp ⟨_, hu_0⟩ ⟨_, htid_p⟩) ⟨_, hhit_0⟩)
    · have hqb : (0 == p) = false := beq_eq_false_iff_ne.mpr hqp
      simp only [hqb, Bool.false_eq_true, ↓reduceIte] at hhit_0 ⊢
      exact exactVal_pbin_or_00 hhit_0 (exactVal_pbin_and_0r (isIntVal_setp ⟨_, hu_0⟩ ⟨_, htid_p⟩) hhit_0)
  have hpnot_0 : exactVal envP M₀ Numerics.t_353 = some (.int (if 0 == p then 0 else 1)) := by
    refine exactVal_app1_int rfl hor_0 ?_; cases (0 == p) <;> rfl
  have hhit_1 : exactVal envP M₀ Numerics.t_332 = some (.int (if 1 == p then 1 else 0)) := by
    exact exactVal_of_evalPureIntOver (env := envP) (M₀ := M₀) (fun _ _ h => by cases h)
      (fun x z hx => by
        dsimp only [fd0OvU_1] at hx
        by_cases h1 : symEq x Numerics.t_328 = true
        · simp only [h1, ↓reduceIte, Option.some.injEq] at hx; subst hx; rw [symEq_eq h1]; exact hu_1
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
          split_ifs at hx with h2; cases hx; rw [symEq_eq h2]; exact haddr)
      (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp fd0_hit_chk_1 tv (List.mem_range.mpr htv)) p (List.mem_range.mpr hp)))
  have hor_1 : exactVal envP M₀ Numerics.t_333 = some (.int (if 1 == p then 1 else 0)) := by
    by_cases hqp : 1 = p
    · have hqb : (1 == p) = true := beq_iff_eq.mpr hqp
      simp only [hqb, ↓reduceIte] at hhit_1 ⊢
      exact exactVal_pbin_or_1l hhit_1 (isIntVal_pbin (isIntVal_setp ⟨_, hu_1⟩ ⟨_, htid_p⟩) ⟨_, hhit_1⟩)
    · have hqb : (1 == p) = false := beq_eq_false_iff_ne.mpr hqp
      simp only [hqb, Bool.false_eq_true, ↓reduceIte] at hhit_1 ⊢
      exact exactVal_pbin_or_00 hhit_1 (exactVal_pbin_and_0r (isIntVal_setp ⟨_, hu_1⟩ ⟨_, htid_p⟩) hhit_1)
  have hpnot_1 : exactVal envP M₀ Numerics.t_334 = some (.int (if 1 == p then 0 else 1)) := by
    refine exactVal_app1_int rfl hor_1 ?_; cases (1 == p) <;> rfl
  have hhit_2 : exactVal envP M₀ Numerics.t_340 = some (.int (if 2 == p then 1 else 0)) := by
    exact exactVal_of_evalPureIntOver (env := envP) (M₀ := M₀) (fun _ _ h => by cases h)
      (fun x z hx => by
        dsimp only [fd0OvU_2] at hx
        by_cases h1 : symEq x Numerics.t_336 = true
        · simp only [h1, ↓reduceIte, Option.some.injEq] at hx; subst hx; rw [symEq_eq h1]; exact hu_2
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
          split_ifs at hx with h2; cases hx; rw [symEq_eq h2]; exact haddr)
      (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp fd0_hit_chk_2 tv (List.mem_range.mpr htv)) p (List.mem_range.mpr hp)))
  have hor_2 : exactVal envP M₀ Numerics.t_341 = some (.int (if 2 == p then 1 else 0)) := by
    by_cases hqp : 2 = p
    · have hqb : (2 == p) = true := beq_iff_eq.mpr hqp
      simp only [hqb, ↓reduceIte] at hhit_2 ⊢
      exact exactVal_pbin_or_1l hhit_2 (isIntVal_pbin (isIntVal_setp ⟨_, hu_2⟩ ⟨_, htid_p⟩) ⟨_, hhit_2⟩)
    · have hqb : (2 == p) = false := beq_eq_false_iff_ne.mpr hqp
      simp only [hqb, Bool.false_eq_true, ↓reduceIte] at hhit_2 ⊢
      exact exactVal_pbin_or_00 hhit_2 (exactVal_pbin_and_0r (isIntVal_setp ⟨_, hu_2⟩ ⟨_, htid_p⟩) hhit_2)
  have hpnot_2 : exactVal envP M₀ Numerics.t_342 = some (.int (if 2 == p then 0 else 1)) := by
    refine exactVal_app1_int rfl hor_2 ?_; cases (2 == p) <;> rfl
  have hhit_3 : exactVal envP M₀ Numerics.t_348 = some (.int (if 3 == p then 1 else 0)) := by
    exact exactVal_of_evalPureIntOver (env := envP) (M₀ := M₀) (fun _ _ h => by cases h)
      (fun x z hx => by
        dsimp only [fd0OvU_3] at hx
        by_cases h1 : symEq x Numerics.t_344 = true
        · simp only [h1, ↓reduceIte, Option.some.injEq] at hx; subst hx; rw [symEq_eq h1]; exact hu_3
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
          split_ifs at hx with h2; cases hx; rw [symEq_eq h2]; exact haddr)
      (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp fd0_hit_chk_3 tv (List.mem_range.mpr htv)) p (List.mem_range.mpr hp)))
  have hor_3 : exactVal envP M₀ Numerics.t_349 = some (.int (if 3 == p then 1 else 0)) := by
    by_cases hqp : 3 = p
    · have hqb : (3 == p) = true := beq_iff_eq.mpr hqp
      simp only [hqb, ↓reduceIte] at hhit_3 ⊢
      exact exactVal_pbin_or_1l hhit_3 (isIntVal_pbin (isIntVal_setp ⟨_, hu_3⟩ ⟨_, htid_p⟩) ⟨_, hhit_3⟩)
    · have hqb : (3 == p) = false := beq_eq_false_iff_ne.mpr hqp
      simp only [hqb, Bool.false_eq_true, ↓reduceIte] at hhit_3 ⊢
      exact exactVal_pbin_or_00 hhit_3 (exactVal_pbin_and_0r (isIntVal_setp ⟨_, hu_3⟩ ⟨_, htid_p⟩) hhit_3)
  have hpnot_3 : exactVal envP M₀ Numerics.t_350 = some (.int (if 3 == p then 0 else 1)) := by
    refine exactVal_app1_int rfl hor_3 ?_; cases (3 == p) <;> rfl
  have hcta := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envP) cf hcx (fun v hv _ hnt hni hnp => by
    have hnot : (Numerics.fd_0.indices.zip [(p : ℤ)]).lookup v = none := by
      have hne1 : (v == Var.partIndex 192 0) = false := beq_eq_false_iff_ne.mpr (hnp 192 0)
      have hne2 : (Var.partIndex 192 0 == v) = false := beq_eq_false_iff_ne.mpr (hnp 192 0).symm
      simp [Numerics.fd_0, List.lookup, hne1, hne2]
    simp only [envP, envAtIndices, hnot, envAt, hnt, hni 0, ↓reduceIte]
    rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
  have h444 : exactVal envP M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)) := by
    rw [exactVal_var]
    have hnot : (Numerics.fd_0.indices.zip [(p : ℤ)]).lookup (.param 444 .w32) = none := by
      simp only [Numerics.fd_0, List.zip_cons_cons, List.zip_nil_right, List.lookup]; rfl
    simp only [envP, envAtIndices, hnot, envAt, reduceCtorEq, ↓reduceIte]
    rw [hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_444]
  rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl | rfl
  · -- part p = 0
    have hbase_step : exactVal envT M₀ Numerics.t_112 = exactVal envP M₀ Numerics.fd_0.body := by
      change exactVal envT M₀ (.app3 (.familyReadOf 0 192 0) (.var .tid) (.var (.iter 0)) (.app2 .idxCons (.const 0) (.const 0))) = _
      exact exactVal_familyReadOf (d := Numerics.fd_0) (is := [(0 : ℤ)]) hruns
        ((EnvGlobalAgree.refl env).envAt 0 tv kv)
        (List.mem_of_getElem? (i := 0) rfl) (by rw [exactVal_var, htid_e]) (by rw [exactVal_var, hiter_e])
        (indexInts_singleton_const envT (0 : ℤ)) rfl
    change ∃ v, exactVal envT M₀ Numerics.t_112 = some v ∧ _
    rw [hbase_step]
    change ∃ v, exactVal envP M₀ Numerics.t_364 = some v ∧ _
    dsimp only [Numerics.t_364, Numerics.t_363, Numerics.t_362, Numerics.t_361]
    have hor_p_0 : exactVal envP M₀ Numerics.t_326 = some (.int 1) := by simpa using hor_0
    have hpnot_p_0 : exactVal envP M₀ Numerics.t_353 = some (.int 0) := by simpa using hpnot_0
    have hor_p_1 : exactVal envP M₀ Numerics.t_333 = some (.int 0) := by simpa using hor_1
    have hpnot_p_1 : exactVal envP M₀ Numerics.t_334 = some (.int 1) := by simpa using hpnot_1
    have hor_p_2 : exactVal envP M₀ Numerics.t_341 = some (.int 0) := by simpa using hor_2
    have hpnot_p_2 : exactVal envP M₀ Numerics.t_342 = some (.int 1) := by simpa using hpnot_2
    have hor_p_3 : exactVal envP M₀ Numerics.t_349 = some (.int 0) := by simpa using hor_3
    have hpnot_p_3 : exactVal envP M₀ Numerics.t_350 = some (.int 1) := by simpa using hpnot_3
    have hgd_0 : exactVal envP M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (Numerics.t_326) (Numerics.t_334)) (Numerics.t_342)) (Numerics.t_350)) = some (.int 1) := (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 hor_p_0 hpnot_p_1) hpnot_p_2) hpnot_p_3)
    rw [exactVal_selp_true hgd_0]
    have hchk_p0 : ((List.range 128).all fun t0 =>
        let ovU (x : SymTerm) : Option ℤ := if symEq x Numerics.t_321 then some ((4 * (t0 % 32) + t0 / 32 : Nat) : ℤ) else none
        fd0U t0 0 0 == ((4 * (t0 % 32) + t0 / 32 : Nat) : ℤ) &&
        evalPureIntOver (fun _ => none) ovU (Numerics.t_323) == some ((t0 % 32 + 0 : Nat) : ℤ) &&
        evalPureIntOver (fun _ => none) ovU Numerics.t_324 == some ((t0 / 32 : Nat) : ℤ)) = true := by decide
    have hcp := List.all_eq_true.mp hchk_p0 tv (List.mem_range.mpr htv)
    simp only [Bool.and_eq_true] at hcp
    have hu : exactVal envP M₀ Numerics.t_321 = some (.int ((4 * (tv % 32) + tv / 32 : Nat) : ℤ)) := by
      rw [← beq_iff_eq.mp hcp.1.1]; exact hu_0
    have hovU_p : ∀ x z, (if symEq x Numerics.t_321 then some ((4 * (tv % 32) + tv / 32 : Nat) : ℤ) else none) = some z → exactVal envP M₀ x = some (.int z) := by
      intro x z hx; split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hu
    have hsp_v := exactVal_of_evalPureIntOver (env := envP) (M₀ := M₀) (fun _ _ h => by cases h) hovU_p (beq_iff_eq.mp hcp.1.2)
    have hrow_v := exactVal_of_evalPureIntOver (env := envP) (M₀ := M₀) (fun _ _ h => by cases h) hovU_p (beq_iff_eq.mp hcp.2)
    have hle0 : exactVal envP M₀ (.app2 (.setp .le { basic := .s, width := .w64 }) Numerics.t_101 Numerics.t_324) = some (.int 0) := by
      have h := exactVal_setp_s64 (c := .le) hcta.2.2.1 hrow_v (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega)
      simp only [Cmp.eval, decide_eq_true_eq, show ¬ (((sz.Lq - 4 * cid.x : Nat) : ℤ) ≤ ((tv / 32 : Nat) : ℤ)) by omega, ↓reduceIte] at h
      exact h
    have hge_cond : exactVal envP M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) (Numerics.t_323) (.var (.param 444 .w32))) =
        some (.int (if (tv % 32 + 0 : Nat) ≥ sz.Nsplit then 1 else 0)) := by
      have h := exactVal_setp_s32 (c := .ge) hsp_v h444 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
      simp only [Cmp.eval, decide_eq_true_eq] at h
      have hiff : ((sz.Nsplit : ℤ) ≤ ((tv % 32 + 0 : Nat) : ℤ)) ↔ (tv % 32 + 0 ≥ sz.Nsplit) := by omega
      simpa only [hiff] using h
    by_cases hsp : 0 * 32 + tv % 32 < sz.Nsplit
    · have hge0 : exactVal envP M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) (Numerics.t_323) (.var (.param 444 .w32))) = some (.int 0) := by
        have h := hge_cond
        rw [show (if (tv % 32 + 0 : Nat) ≥ sz.Nsplit then (1 : ℤ) else 0) = 0 by split_ifs <;> omega] at h
        exact h
      have hor0 : exactVal envP M₀ (.app2 (.pbin .or) _ _) = some (.int 0) := exactVal_app2_int (f := .pbin .or) rfl hge0 hle0 rfl
      change ∃ v, exactVal envP M₀ (.app3 .selp _ (.const 4286578688) Numerics.t_351) = some v ∧ _
      rw [exactVal_selp_false hor0 (by decide)]
      have hrd := exactVal_readOf (d := Numerics.rd_2) (tTerm := Numerics.t_321) (kTerm := .var (.iter 0))
        (tv := ((4 * (tv % 32) + tv / 32 : Nat) : ℤ)) (kv := kv)
        hruns ((EnvGlobalAgree.refl env).envAtIndices 0 tv kv (by decide : Numerics.fd_0.indices.all isLocalVar = true) [((0 : Nat) : ℤ)])
        (List.mem_of_getElem? (i := 2) rfl) hu (by rw [exactVal_var]; simp only [envP, envAtIndices, Numerics.fd_0, List.zip_cons_cons, List.zip_nil_right, List.lookup, envAt]; rfl)
      dsimp only [Numerics.rd_2] at hrd
      change exactVal envP M₀ (.app2 (.readOf 0 114 0) Numerics.t_321 (.var (.iter 0))) = _ at hrd
      change ∃ v, exactVal envP M₀ (.app2 (.readOf 0 114 0) Numerics.t_321 (.var (.iter 0))) = some v ∧ _
      rw [hrd]
      have ht' : 4 * (tv % 32) + tv / 32 < 128 := by omega
      have hdiv : (4 * (tv % 32) + tv / 32) / 4 = tv % 32 := by omega
      have hmod : (4 * (tv % 32) + tv / 32) % 4 = tv / 32 := by omega
      have hev := eval_lseaccum_part0 (t' := 4 * (tv % 32) + tv / 32) (kv := kv) cf hsafe hL hM hspec hpre hcuts hcx hcy hcz
        ht' (by rw [hdiv]; omega) hbase hruns
      dsimp only [Numerics.rd_2] at hev
      rw [hev]
      refine ⟨_, rfl, ?_⟩
      simp only [FP.ofVal, rowLse, hsp, ↓reduceDIte]
      refine congrArg (fun x => some (toExt x)) ?_
      exact congr (congrArg (fun a => i.softmax_lseaccum a ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩) (Fin.ext (by dsimp only; omega)))
        (Fin.ext (by dsimp only; omega))
    · have hge1 : exactVal envP M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) (Numerics.t_323) (.var (.param 444 .w32))) = some (.int 1) := by
        have h := hge_cond
        rw [show (if (tv % 32 + 0 : Nat) ≥ sz.Nsplit then (1 : ℤ) else 0) = 1 by split_ifs <;> omega] at h
        exact h
      have hor1 : exactVal envP M₀ (.app2 (.pbin .or) _ _) = some (.int 1) := exactVal_app2_int (f := .pbin .or) rfl hge1 hle0 rfl
      change ∃ v, exactVal envP M₀ (.app3 .selp _ (.const 4286578688) _) = some v ∧ _
      rw [exactVal_selp_true hor1, exactVal_const]
      refine ⟨.int 4286578688, rfl, ?_⟩
      rw [FP.ofVal_fp32_neginf]
      simp only [rowLse, hsp, ↓reduceDIte]; rfl
  · -- part p = 1
    have hbase_step : exactVal envT M₀ Numerics.t_113 = exactVal envP M₀ Numerics.fd_0.body := by
      change exactVal envT M₀ (.app3 (.familyReadOf 0 192 0) (.var .tid) (.var (.iter 0)) (.app2 .idxCons (.const 1) (.const 0))) = _
      exact exactVal_familyReadOf (d := Numerics.fd_0) (is := [(1 : ℤ)]) hruns
        ((EnvGlobalAgree.refl env).envAt 0 tv kv)
        (List.mem_of_getElem? (i := 0) rfl) (by rw [exactVal_var, htid_e]) (by rw [exactVal_var, hiter_e])
        (indexInts_singleton_const envT (1 : ℤ)) rfl
    change ∃ v, exactVal envT M₀ Numerics.t_113 = some v ∧ _
    rw [hbase_step]
    change ∃ v, exactVal envP M₀ Numerics.t_364 = some v ∧ _
    dsimp only [Numerics.t_364, Numerics.t_363, Numerics.t_362, Numerics.t_361]
    have hor_p_0 : exactVal envP M₀ Numerics.t_326 = some (.int 0) := by simpa using hor_0
    have hpnot_p_0 : exactVal envP M₀ Numerics.t_353 = some (.int 1) := by simpa using hpnot_0
    have hor_p_1 : exactVal envP M₀ Numerics.t_333 = some (.int 1) := by simpa using hor_1
    have hpnot_p_1 : exactVal envP M₀ Numerics.t_334 = some (.int 0) := by simpa using hpnot_1
    have hor_p_2 : exactVal envP M₀ Numerics.t_341 = some (.int 0) := by simpa using hor_2
    have hpnot_p_2 : exactVal envP M₀ Numerics.t_342 = some (.int 1) := by simpa using hpnot_2
    have hor_p_3 : exactVal envP M₀ Numerics.t_349 = some (.int 0) := by simpa using hor_3
    have hpnot_p_3 : exactVal envP M₀ Numerics.t_350 = some (.int 1) := by simpa using hpnot_3
    have hgd_0 : exactVal envP M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (Numerics.t_326) (Numerics.t_334)) (Numerics.t_342)) (Numerics.t_350)) = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hor_p_0 ⟨_, hpnot_p_1⟩) ⟨_, hpnot_p_2⟩) ⟨_, hpnot_p_3⟩)
    have hgd_1 : exactVal envP M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (Numerics.t_333) (SymTerm.app2 (Fn2.pbin (PBin.or)) (Numerics.t_353) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (Numerics.t_321) (Numerics.t_328)))) (Numerics.t_342)) (Numerics.t_350)) = some (.int 1) := (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 hor_p_1 (exactVal_pbin_or_1l hpnot_p_0 (isIntVal_setp ⟨_, hu_0⟩ ⟨_, hu_1⟩))) hpnot_p_2) hpnot_p_3)
    rw [exactVal_selp_false hgd_0 (by decide)]; rw [exactVal_selp_true hgd_1]
    have hchk_p1 : ((List.range 128).all fun t0 =>
        let ovU (x : SymTerm) : Option ℤ := if symEq x Numerics.t_328 then some ((4 * (t0 % 32) + t0 / 32 : Nat) : ℤ) else none
        fd0U t0 1 1 == ((4 * (t0 % 32) + t0 / 32 : Nat) : ℤ) &&
        evalPureIntOver (fun _ => none) ovU ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_330) (SymTerm.const 32))) == some ((t0 % 32 + 32 : Nat) : ℤ) &&
        evalPureIntOver (fun _ => none) ovU Numerics.t_331 == some ((t0 / 32 : Nat) : ℤ)) = true := by decide
    have hcp := List.all_eq_true.mp hchk_p1 tv (List.mem_range.mpr htv)
    simp only [Bool.and_eq_true] at hcp
    have hu : exactVal envP M₀ Numerics.t_328 = some (.int ((4 * (tv % 32) + tv / 32 : Nat) : ℤ)) := by
      rw [← beq_iff_eq.mp hcp.1.1]; exact hu_1
    have hovU_p : ∀ x z, (if symEq x Numerics.t_328 then some ((4 * (tv % 32) + tv / 32 : Nat) : ℤ) else none) = some z → exactVal envP M₀ x = some (.int z) := by
      intro x z hx; split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hu
    have hsp_v := exactVal_of_evalPureIntOver (env := envP) (M₀ := M₀) (fun _ _ h => by cases h) hovU_p (beq_iff_eq.mp hcp.1.2)
    have hrow_v := exactVal_of_evalPureIntOver (env := envP) (M₀ := M₀) (fun _ _ h => by cases h) hovU_p (beq_iff_eq.mp hcp.2)
    have hle0 : exactVal envP M₀ (.app2 (.setp .le { basic := .s, width := .w64 }) Numerics.t_101 Numerics.t_331) = some (.int 0) := by
      have h := exactVal_setp_s64 (c := .le) hcta.2.2.1 hrow_v (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega)
      simp only [Cmp.eval, decide_eq_true_eq, show ¬ (((sz.Lq - 4 * cid.x : Nat) : ℤ) ≤ ((tv / 32 : Nat) : ℤ)) by omega, ↓reduceIte] at h
      exact h
    have hge_cond : exactVal envP M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_330) (SymTerm.const 32))) (.var (.param 444 .w32))) =
        some (.int (if (tv % 32 + 32 : Nat) ≥ sz.Nsplit then 1 else 0)) := by
      have h := exactVal_setp_s32 (c := .ge) hsp_v h444 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
      simp only [Cmp.eval, decide_eq_true_eq] at h
      have hiff : ((sz.Nsplit : ℤ) ≤ ((tv % 32 + 32 : Nat) : ℤ)) ↔ (tv % 32 + 32 ≥ sz.Nsplit) := by omega
      simpa only [hiff] using h
    by_cases hsp : 1 * 32 + tv % 32 < sz.Nsplit
    · have hge0 : exactVal envP M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_330) (SymTerm.const 32))) (.var (.param 444 .w32))) = some (.int 0) := by
        have h := hge_cond
        rw [show (if (tv % 32 + 32 : Nat) ≥ sz.Nsplit then (1 : ℤ) else 0) = 0 by split_ifs <;> omega] at h
        exact h
      have hor0 : exactVal envP M₀ (.app2 (.pbin .or) _ _) = some (.int 0) := exactVal_app2_int (f := .pbin .or) rfl hge0 hle0 rfl
      change ∃ v, exactVal envP M₀ (.app3 .selp _ (.const 4286578688) Numerics.t_354) = some v ∧ _
      rw [exactVal_selp_false hor0 (by decide)]
      have hrd := exactVal_readOf (d := Numerics.rd_4) (tTerm := Numerics.t_328) (kTerm := .var (.iter 0))
        (tv := ((4 * (tv % 32) + tv / 32 : Nat) : ℤ)) (kv := kv)
        hruns ((EnvGlobalAgree.refl env).envAtIndices 0 tv kv (by decide : Numerics.fd_0.indices.all isLocalVar = true) [((1 : Nat) : ℤ)])
        (List.mem_of_getElem? (i := 4) rfl) hu (by rw [exactVal_var]; simp only [envP, envAtIndices, Numerics.fd_0, List.zip_cons_cons, List.zip_nil_right, List.lookup, envAt]; rfl)
      dsimp only [Numerics.rd_4] at hrd
      change exactVal envP M₀ (.app2 (.readOf 0 133 0) Numerics.t_328 (.var (.iter 0))) = _ at hrd
      change ∃ v, exactVal envP M₀ (.app2 (.readOf 0 133 0) Numerics.t_328 (.var (.iter 0))) = some v ∧ _
      rw [hrd]
      have ht' : 4 * (tv % 32) + tv / 32 < 128 := by omega
      have hdiv : (4 * (tv % 32) + tv / 32) / 4 = tv % 32 := by omega
      have hmod : (4 * (tv % 32) + tv / 32) % 4 = tv / 32 := by omega
      have hev := eval_lseaccum_part1 (t' := 4 * (tv % 32) + tv / 32) (kv := kv) cf hsafe hL hM hspec hpre hcuts hcx hcy hcz
        ht' (by rw [hdiv]; omega) hbase hruns
      dsimp only [Numerics.rd_4] at hev
      rw [hev]
      refine ⟨_, rfl, ?_⟩
      simp only [FP.ofVal, rowLse, hsp, ↓reduceDIte]
      refine congrArg (fun x => some (toExt x)) ?_
      exact congr (congrArg (fun a => i.softmax_lseaccum a ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩) (Fin.ext (by dsimp only; omega)))
        (Fin.ext (by dsimp only; omega))
    · have hge1 : exactVal envP M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_330) (SymTerm.const 32))) (.var (.param 444 .w32))) = some (.int 1) := by
        have h := hge_cond
        rw [show (if (tv % 32 + 32 : Nat) ≥ sz.Nsplit then (1 : ℤ) else 0) = 1 by split_ifs <;> omega] at h
        exact h
      have hor1 : exactVal envP M₀ (.app2 (.pbin .or) _ _) = some (.int 1) := exactVal_app2_int (f := .pbin .or) rfl hge1 hle0 rfl
      change ∃ v, exactVal envP M₀ (.app3 .selp _ (.const 4286578688) _) = some v ∧ _
      rw [exactVal_selp_true hor1, exactVal_const]
      refine ⟨.int 4286578688, rfl, ?_⟩
      rw [FP.ofVal_fp32_neginf]
      simp only [rowLse, hsp, ↓reduceDIte]; rfl
  · -- part p = 2
    have hbase_step : exactVal envT M₀ Numerics.t_114 = exactVal envP M₀ Numerics.fd_0.body := by
      change exactVal envT M₀ (.app3 (.familyReadOf 0 192 0) (.var .tid) (.var (.iter 0)) (.app2 .idxCons (.const 2) (.const 0))) = _
      exact exactVal_familyReadOf (d := Numerics.fd_0) (is := [(2 : ℤ)]) hruns
        ((EnvGlobalAgree.refl env).envAt 0 tv kv)
        (List.mem_of_getElem? (i := 0) rfl) (by rw [exactVal_var, htid_e]) (by rw [exactVal_var, hiter_e])
        (indexInts_singleton_const envT (2 : ℤ)) rfl
    change ∃ v, exactVal envT M₀ Numerics.t_114 = some v ∧ _
    rw [hbase_step]
    change ∃ v, exactVal envP M₀ Numerics.t_364 = some v ∧ _
    dsimp only [Numerics.t_364, Numerics.t_363, Numerics.t_362, Numerics.t_361]
    have hor_p_0 : exactVal envP M₀ Numerics.t_326 = some (.int 0) := by simpa using hor_0
    have hpnot_p_0 : exactVal envP M₀ Numerics.t_353 = some (.int 1) := by simpa using hpnot_0
    have hor_p_1 : exactVal envP M₀ Numerics.t_333 = some (.int 0) := by simpa using hor_1
    have hpnot_p_1 : exactVal envP M₀ Numerics.t_334 = some (.int 1) := by simpa using hpnot_1
    have hor_p_2 : exactVal envP M₀ Numerics.t_341 = some (.int 1) := by simpa using hor_2
    have hpnot_p_2 : exactVal envP M₀ Numerics.t_342 = some (.int 0) := by simpa using hpnot_2
    have hor_p_3 : exactVal envP M₀ Numerics.t_349 = some (.int 0) := by simpa using hor_3
    have hpnot_p_3 : exactVal envP M₀ Numerics.t_350 = some (.int 1) := by simpa using hpnot_3
    have hgd_0 : exactVal envP M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (Numerics.t_326) (Numerics.t_334)) (Numerics.t_342)) (Numerics.t_350)) = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hor_p_0 ⟨_, hpnot_p_1⟩) ⟨_, hpnot_p_2⟩) ⟨_, hpnot_p_3⟩)
    have hgd_1 : exactVal envP M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (Numerics.t_333) (SymTerm.app2 (Fn2.pbin (PBin.or)) (Numerics.t_353) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (Numerics.t_321) (Numerics.t_328)))) (Numerics.t_342)) (Numerics.t_350)) = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hor_p_1 (isIntVal_pbin ⟨_, hpnot_p_0⟩ (isIntVal_setp ⟨_, hu_0⟩ ⟨_, hu_1⟩))) ⟨_, hpnot_p_2⟩) ⟨_, hpnot_p_3⟩)
    have hgd_2 : exactVal envP M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (Numerics.t_341) (SymTerm.app2 (Fn2.pbin (PBin.or)) (Numerics.t_353) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (Numerics.t_321) (Numerics.t_336)))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (Numerics.t_334) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (Numerics.t_328) (Numerics.t_336)))) (Numerics.t_350)) = some (.int 1) := (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 hor_p_2 (exactVal_pbin_or_1l hpnot_p_0 (isIntVal_setp ⟨_, hu_0⟩ ⟨_, hu_2⟩))) (exactVal_pbin_or_1l hpnot_p_1 (isIntVal_setp ⟨_, hu_1⟩ ⟨_, hu_2⟩))) hpnot_p_3)
    rw [exactVal_selp_false hgd_0 (by decide)]; rw [exactVal_selp_false hgd_1 (by decide)]; rw [exactVal_selp_true hgd_2]
    have hchk_p2 : ((List.range 128).all fun t0 =>
        let ovU (x : SymTerm) : Option ℤ := if symEq x Numerics.t_336 then some ((4 * (t0 % 32) + t0 / 32 : Nat) : ℤ) else none
        fd0U t0 2 2 == ((4 * (t0 % 32) + t0 / 32 : Nat) : ℤ) &&
        evalPureIntOver (fun _ => none) ovU ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_338) (SymTerm.const 64))) == some ((t0 % 32 + 64 : Nat) : ℤ) &&
        evalPureIntOver (fun _ => none) ovU Numerics.t_339 == some ((t0 / 32 : Nat) : ℤ)) = true := by decide
    have hcp := List.all_eq_true.mp hchk_p2 tv (List.mem_range.mpr htv)
    simp only [Bool.and_eq_true] at hcp
    have hu : exactVal envP M₀ Numerics.t_336 = some (.int ((4 * (tv % 32) + tv / 32 : Nat) : ℤ)) := by
      rw [← beq_iff_eq.mp hcp.1.1]; exact hu_2
    have hovU_p : ∀ x z, (if symEq x Numerics.t_336 then some ((4 * (tv % 32) + tv / 32 : Nat) : ℤ) else none) = some z → exactVal envP M₀ x = some (.int z) := by
      intro x z hx; split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hu
    have hsp_v := exactVal_of_evalPureIntOver (env := envP) (M₀ := M₀) (fun _ _ h => by cases h) hovU_p (beq_iff_eq.mp hcp.1.2)
    have hrow_v := exactVal_of_evalPureIntOver (env := envP) (M₀ := M₀) (fun _ _ h => by cases h) hovU_p (beq_iff_eq.mp hcp.2)
    have hle0 : exactVal envP M₀ (.app2 (.setp .le { basic := .s, width := .w64 }) Numerics.t_101 Numerics.t_339) = some (.int 0) := by
      have h := exactVal_setp_s64 (c := .le) hcta.2.2.1 hrow_v (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega)
      simp only [Cmp.eval, decide_eq_true_eq, show ¬ (((sz.Lq - 4 * cid.x : Nat) : ℤ) ≤ ((tv / 32 : Nat) : ℤ)) by omega, ↓reduceIte] at h
      exact h
    have hge_cond : exactVal envP M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_338) (SymTerm.const 64))) (.var (.param 444 .w32))) =
        some (.int (if (tv % 32 + 64 : Nat) ≥ sz.Nsplit then 1 else 0)) := by
      have h := exactVal_setp_s32 (c := .ge) hsp_v h444 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
      simp only [Cmp.eval, decide_eq_true_eq] at h
      have hiff : ((sz.Nsplit : ℤ) ≤ ((tv % 32 + 64 : Nat) : ℤ)) ↔ (tv % 32 + 64 ≥ sz.Nsplit) := by omega
      simpa only [hiff] using h
    by_cases hsp : 2 * 32 + tv % 32 < sz.Nsplit
    · have hge0 : exactVal envP M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_338) (SymTerm.const 64))) (.var (.param 444 .w32))) = some (.int 0) := by
        have h := hge_cond
        rw [show (if (tv % 32 + 64 : Nat) ≥ sz.Nsplit then (1 : ℤ) else 0) = 0 by split_ifs <;> omega] at h
        exact h
      have hor0 : exactVal envP M₀ (.app2 (.pbin .or) _ _) = some (.int 0) := exactVal_app2_int (f := .pbin .or) rfl hge0 hle0 rfl
      change ∃ v, exactVal envP M₀ (.app3 .selp _ (.const 4286578688) Numerics.t_356) = some v ∧ _
      rw [exactVal_selp_false hor0 (by decide)]
      have hrd := exactVal_readOf (d := Numerics.rd_6) (tTerm := Numerics.t_336) (kTerm := .var (.iter 0))
        (tv := ((4 * (tv % 32) + tv / 32 : Nat) : ℤ)) (kv := kv)
        hruns ((EnvGlobalAgree.refl env).envAtIndices 0 tv kv (by decide : Numerics.fd_0.indices.all isLocalVar = true) [((2 : Nat) : ℤ)])
        (List.mem_of_getElem? (i := 6) rfl) hu (by rw [exactVal_var]; simp only [envP, envAtIndices, Numerics.fd_0, List.zip_cons_cons, List.zip_nil_right, List.lookup, envAt]; rfl)
      dsimp only [Numerics.rd_6] at hrd
      change exactVal envP M₀ (.app2 (.readOf 0 147 0) Numerics.t_336 (.var (.iter 0))) = _ at hrd
      change ∃ v, exactVal envP M₀ (.app2 (.readOf 0 147 0) Numerics.t_336 (.var (.iter 0))) = some v ∧ _
      rw [hrd]
      have ht' : 4 * (tv % 32) + tv / 32 < 128 := by omega
      have hdiv : (4 * (tv % 32) + tv / 32) / 4 = tv % 32 := by omega
      have hmod : (4 * (tv % 32) + tv / 32) % 4 = tv / 32 := by omega
      have hev := eval_lseaccum_part2 (t' := 4 * (tv % 32) + tv / 32) (kv := kv) cf hsafe hL hM hspec hpre hcuts hcx hcy hcz
        ht' (by rw [hdiv]; omega) hbase hruns
      dsimp only [Numerics.rd_6] at hev
      rw [hev]
      refine ⟨_, rfl, ?_⟩
      simp only [FP.ofVal, rowLse, hsp, ↓reduceDIte]
      refine congrArg (fun x => some (toExt x)) ?_
      exact congr (congrArg (fun a => i.softmax_lseaccum a ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩) (Fin.ext (by dsimp only; omega)))
        (Fin.ext (by dsimp only; omega))
    · have hge1 : exactVal envP M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_338) (SymTerm.const 64))) (.var (.param 444 .w32))) = some (.int 1) := by
        have h := hge_cond
        rw [show (if (tv % 32 + 64 : Nat) ≥ sz.Nsplit then (1 : ℤ) else 0) = 1 by split_ifs <;> omega] at h
        exact h
      have hor1 : exactVal envP M₀ (.app2 (.pbin .or) _ _) = some (.int 1) := exactVal_app2_int (f := .pbin .or) rfl hge1 hle0 rfl
      change ∃ v, exactVal envP M₀ (.app3 .selp _ (.const 4286578688) _) = some v ∧ _
      rw [exactVal_selp_true hor1, exactVal_const]
      refine ⟨.int 4286578688, rfl, ?_⟩
      rw [FP.ofVal_fp32_neginf]
      simp only [rowLse, hsp, ↓reduceDIte]; rfl
  · -- part p = 3
    have hbase_step : exactVal envT M₀ Numerics.t_115 = exactVal envP M₀ Numerics.fd_0.body := by
      change exactVal envT M₀ (.app3 (.familyReadOf 0 192 0) (.var .tid) (.var (.iter 0)) (.app2 .idxCons (.const 3) (.const 0))) = _
      exact exactVal_familyReadOf (d := Numerics.fd_0) (is := [(3 : ℤ)]) hruns
        ((EnvGlobalAgree.refl env).envAt 0 tv kv)
        (List.mem_of_getElem? (i := 0) rfl) (by rw [exactVal_var, htid_e]) (by rw [exactVal_var, hiter_e])
        (indexInts_singleton_const envT (3 : ℤ)) rfl
    change ∃ v, exactVal envT M₀ Numerics.t_115 = some v ∧ _
    rw [hbase_step]
    change ∃ v, exactVal envP M₀ Numerics.t_364 = some v ∧ _
    dsimp only [Numerics.t_364, Numerics.t_363, Numerics.t_362, Numerics.t_361]
    have hor_p_0 : exactVal envP M₀ Numerics.t_326 = some (.int 0) := by simpa using hor_0
    have hpnot_p_0 : exactVal envP M₀ Numerics.t_353 = some (.int 1) := by simpa using hpnot_0
    have hor_p_1 : exactVal envP M₀ Numerics.t_333 = some (.int 0) := by simpa using hor_1
    have hpnot_p_1 : exactVal envP M₀ Numerics.t_334 = some (.int 1) := by simpa using hpnot_1
    have hor_p_2 : exactVal envP M₀ Numerics.t_341 = some (.int 0) := by simpa using hor_2
    have hpnot_p_2 : exactVal envP M₀ Numerics.t_342 = some (.int 1) := by simpa using hpnot_2
    have hor_p_3 : exactVal envP M₀ Numerics.t_349 = some (.int 1) := by simpa using hor_3
    have hpnot_p_3 : exactVal envP M₀ Numerics.t_350 = some (.int 0) := by simpa using hpnot_3
    have hgd_0 : exactVal envP M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (Numerics.t_326) (Numerics.t_334)) (Numerics.t_342)) (Numerics.t_350)) = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hor_p_0 ⟨_, hpnot_p_1⟩) ⟨_, hpnot_p_2⟩) ⟨_, hpnot_p_3⟩)
    have hgd_1 : exactVal envP M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (Numerics.t_333) (SymTerm.app2 (Fn2.pbin (PBin.or)) (Numerics.t_353) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (Numerics.t_321) (Numerics.t_328)))) (Numerics.t_342)) (Numerics.t_350)) = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hor_p_1 (isIntVal_pbin ⟨_, hpnot_p_0⟩ (isIntVal_setp ⟨_, hu_0⟩ ⟨_, hu_1⟩))) ⟨_, hpnot_p_2⟩) ⟨_, hpnot_p_3⟩)
    have hgd_2 : exactVal envP M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (Numerics.t_341) (SymTerm.app2 (Fn2.pbin (PBin.or)) (Numerics.t_353) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (Numerics.t_321) (Numerics.t_336)))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (Numerics.t_334) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (Numerics.t_328) (Numerics.t_336)))) (Numerics.t_350)) = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hor_p_2 (isIntVal_pbin ⟨_, hpnot_p_0⟩ (isIntVal_setp ⟨_, hu_0⟩ ⟨_, hu_2⟩))) (isIntVal_pbin ⟨_, hpnot_p_1⟩ (isIntVal_setp ⟨_, hu_1⟩ ⟨_, hu_2⟩))) ⟨_, hpnot_p_3⟩)
    have hgd_3 : exactVal envP M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (Numerics.t_349) (SymTerm.app2 (Fn2.pbin (PBin.or)) (Numerics.t_353) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (Numerics.t_321) (Numerics.t_344)))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (Numerics.t_334) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (Numerics.t_328) (Numerics.t_344)))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (Numerics.t_342) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (Numerics.t_336) (Numerics.t_344)))) = some (.int 1) := (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 hor_p_3 (exactVal_pbin_or_1l hpnot_p_0 (isIntVal_setp ⟨_, hu_0⟩ ⟨_, hu_3⟩))) (exactVal_pbin_or_1l hpnot_p_1 (isIntVal_setp ⟨_, hu_1⟩ ⟨_, hu_3⟩))) (exactVal_pbin_or_1l hpnot_p_2 (isIntVal_setp ⟨_, hu_2⟩ ⟨_, hu_3⟩)))
    rw [exactVal_selp_false hgd_0 (by decide)]; rw [exactVal_selp_false hgd_1 (by decide)]; rw [exactVal_selp_false hgd_2 (by decide)]; rw [exactVal_selp_true hgd_3]
    have hchk_p3 : ((List.range 128).all fun t0 =>
        let ovU (x : SymTerm) : Option ℤ := if symEq x Numerics.t_344 then some ((4 * (t0 % 32) + t0 / 32 : Nat) : ℤ) else none
        fd0U t0 3 3 == ((4 * (t0 % 32) + t0 / 32 : Nat) : ℤ) &&
        evalPureIntOver (fun _ => none) ovU ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_346) (SymTerm.const 96))) == some ((t0 % 32 + 96 : Nat) : ℤ) &&
        evalPureIntOver (fun _ => none) ovU Numerics.t_347 == some ((t0 / 32 : Nat) : ℤ)) = true := by decide
    have hcp := List.all_eq_true.mp hchk_p3 tv (List.mem_range.mpr htv)
    simp only [Bool.and_eq_true] at hcp
    have hu : exactVal envP M₀ Numerics.t_344 = some (.int ((4 * (tv % 32) + tv / 32 : Nat) : ℤ)) := by
      rw [← beq_iff_eq.mp hcp.1.1]; exact hu_3
    have hovU_p : ∀ x z, (if symEq x Numerics.t_344 then some ((4 * (tv % 32) + tv / 32 : Nat) : ℤ) else none) = some z → exactVal envP M₀ x = some (.int z) := by
      intro x z hx; split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hu
    have hsp_v := exactVal_of_evalPureIntOver (env := envP) (M₀ := M₀) (fun _ _ h => by cases h) hovU_p (beq_iff_eq.mp hcp.1.2)
    have hrow_v := exactVal_of_evalPureIntOver (env := envP) (M₀ := M₀) (fun _ _ h => by cases h) hovU_p (beq_iff_eq.mp hcp.2)
    have hle0 : exactVal envP M₀ (.app2 (.setp .le { basic := .s, width := .w64 }) Numerics.t_101 Numerics.t_347) = some (.int 0) := by
      have h := exactVal_setp_s64 (c := .le) hcta.2.2.1 hrow_v (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega)
      simp only [Cmp.eval, decide_eq_true_eq, show ¬ (((sz.Lq - 4 * cid.x : Nat) : ℤ) ≤ ((tv / 32 : Nat) : ℤ)) by omega, ↓reduceIte] at h
      exact h
    have hge_cond : exactVal envP M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_346) (SymTerm.const 96))) (.var (.param 444 .w32))) =
        some (.int (if (tv % 32 + 96 : Nat) ≥ sz.Nsplit then 1 else 0)) := by
      have h := exactVal_setp_s32 (c := .ge) hsp_v h444 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
      simp only [Cmp.eval, decide_eq_true_eq] at h
      have hiff : ((sz.Nsplit : ℤ) ≤ ((tv % 32 + 96 : Nat) : ℤ)) ↔ (tv % 32 + 96 ≥ sz.Nsplit) := by omega
      simpa only [hiff] using h
    by_cases hsp : 3 * 32 + tv % 32 < sz.Nsplit
    · have hge0 : exactVal envP M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_346) (SymTerm.const 96))) (.var (.param 444 .w32))) = some (.int 0) := by
        have h := hge_cond
        rw [show (if (tv % 32 + 96 : Nat) ≥ sz.Nsplit then (1 : ℤ) else 0) = 0 by split_ifs <;> omega] at h
        exact h
      have hor0 : exactVal envP M₀ (.app2 (.pbin .or) _ _) = some (.int 0) := exactVal_app2_int (f := .pbin .or) rfl hge0 hle0 rfl
      change ∃ v, exactVal envP M₀ (.app3 .selp _ (.const 4286578688) Numerics.t_358) = some v ∧ _
      rw [exactVal_selp_false hor0 (by decide)]
      have hrd := exactVal_readOf (d := Numerics.rd_8) (tTerm := Numerics.t_344) (kTerm := .var (.iter 0))
        (tv := ((4 * (tv % 32) + tv / 32 : Nat) : ℤ)) (kv := kv)
        hruns ((EnvGlobalAgree.refl env).envAtIndices 0 tv kv (by decide : Numerics.fd_0.indices.all isLocalVar = true) [((3 : Nat) : ℤ)])
        (List.mem_of_getElem? (i := 8) rfl) hu (by rw [exactVal_var]; simp only [envP, envAtIndices, Numerics.fd_0, List.zip_cons_cons, List.zip_nil_right, List.lookup, envAt]; rfl)
      dsimp only [Numerics.rd_8] at hrd
      change exactVal envP M₀ (.app2 (.readOf 0 161 0) Numerics.t_344 (.var (.iter 0))) = _ at hrd
      change ∃ v, exactVal envP M₀ (.app2 (.readOf 0 161 0) Numerics.t_344 (.var (.iter 0))) = some v ∧ _
      rw [hrd]
      have ht' : 4 * (tv % 32) + tv / 32 < 128 := by omega
      have hdiv : (4 * (tv % 32) + tv / 32) / 4 = tv % 32 := by omega
      have hmod : (4 * (tv % 32) + tv / 32) % 4 = tv / 32 := by omega
      have hev := eval_lseaccum_part3 (t' := 4 * (tv % 32) + tv / 32) (kv := kv) cf hsafe hL hM hspec hpre hcuts hcx hcy hcz
        ht' (by rw [hdiv]; omega) hbase hruns
      dsimp only [Numerics.rd_8] at hev
      rw [hev]
      refine ⟨_, rfl, ?_⟩
      simp only [FP.ofVal, rowLse, hsp, ↓reduceDIte]
      refine congrArg (fun x => some (toExt x)) ?_
      exact congr (congrArg (fun a => i.softmax_lseaccum a ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩) (Fin.ext (by dsimp only; omega)))
        (Fin.ext (by dsimp only; omega))
    · have hge1 : exactVal envP M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) ((SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_346) (SymTerm.const 96))) (.var (.param 444 .w32))) = some (.int 1) := by
        have h := hge_cond
        rw [show (if (tv % 32 + 96 : Nat) ≥ sz.Nsplit then (1 : ℤ) else 0) = 1 by split_ifs <;> omega] at h
        exact h
      have hor1 : exactVal envP M₀ (.app2 (.pbin .or) _ _) = some (.int 1) := exactVal_app2_int (f := .pbin .or) rfl hge1 hle0 rfl
      change ∃ v, exactVal envP M₀ (.app3 .selp _ (.const 4286578688) _) = some v ∧ _
      rw [exactVal_selp_true hor1, exactVal_const]
      refine ⟨.int 4286578688, rfl, ?_⟩
      rw [FP.ofVal_fp32_neginf]
      simp only [rowLse, hsp, ↓reduceDIte]; rfl

/-! ## 5. Exact LSE (`t_313`) & Softmax Scale (`rd_0`) Evaluation via `LeafSpec` -/

private inductive LeafSpec
  | leaf (mask part : Nat) (idxTerm? : Option SymTerm) (leafTerm msafeTerm : SymTerm)
  | node (l r : LeafSpec)

private def LeafSpec.maxTerm : LeafSpec → SymTerm
  | .leaf _ _ _ lt _ => lt
  | .node l r => .app2 (.fbin .max fMod .f32) l.maxTerm r.maxTerm

private def LeafSpec.sumTerm : LeafSpec → SymTerm
  | .leaf _ _ _ lt mt => .app1 (.fun1 .ex2 exMod .f32) (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) lt mt) (.const 1069066811))
  | .node l r => .app2 (.fbin .add fMod .f32) l.sumTerm r.sumTerm

private def LeafSpec.splits (lane : Nat) : LeafSpec → List Nat
  | .leaf mask part _ _ _ => [part * 32 + (lane ^^^ mask)]
  | .node l r => l.splits lane ++ r.splits lane

private def LeafSpec.maxVal (g : Nat → ExtReal ℝ) (lane : Nat) : LeafSpec → ExtReal ℝ
  | .leaf mask part _ _ _ => g (part * 32 + (lane ^^^ mask))
  | .node l r => max (l.maxVal g lane) (r.maxVal g lane)

private def LeafSpec.sumVal (h : Nat → ℝ) (lane : Nat) : LeafSpec → ℝ
  | .leaf mask part _ _ _ => h (part * 32 + (lane ^^^ mask))
  | .node l r => l.sumVal h lane + r.sumVal h lane

private def LeafSpec.Valid (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (kv : ℤ) : LeafSpec → Prop
  | .leaf mask part idxT? lt mt =>
      part < 4 ∧ mask < 32 ∧
      match idxT? with
      | none => mask = 0 ∧ lt = baseLeaf part ∧ mt = Numerics.t_280
      | some idxT =>
          noMathOps idxT = true ∧
          lt = substTid idxT (baseLeaf part) ∧
          mt = substTid idxT Numerics.t_280 ∧
          ∀ (u : Nat), u < 128 →
            exactVal (envAt env 0 (u : ℤ) kv) M₀ idxT = some (.int (((32 * (u / 32) + ((u % 32) ^^^ mask) : Nat) : ℤ)))
  | .node l r => l.Valid env M₀ kv ∧ r.Valid env M₀ kv

private def LeafSpec.NmSafe : LeafSpec → Prop
  | .leaf mask part idxT? lt mt =>
      part < 4 ∧ mask < 32 ∧
      match idxT? with
      | none => mask = 0 ∧ lt = baseLeaf part ∧ mt = Numerics.t_280
      | some idxT =>
          noMathOps idxT = true ∧
          substTidSafe idxT = true ∧
          lt = substTid idxT (baseLeaf part) ∧
          mt = substTid idxT Numerics.t_280
  | .node l r => l.NmSafe ∧ r.NmSafe

private def LeafSpec.CongrValid (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) : LeafSpec → Prop
  | .leaf mask part idxT? lt mt =>
      part < 4 ∧
      match idxT? with
      | none => mask = 0 ∧ lt = baseLeaf part ∧ mt = Numerics.t_280
      | some idxT =>
          noMathOps idxT = true ∧
          hasCallTerm idxT = false ∧
          lt = substTid idxT (baseLeaf part) ∧
          mt = substTid idxT Numerics.t_280 ∧
          ∀ (u kv' : ℤ), ∃ z : ℤ, exactVal (envAt env 0 u kv') M₀ idxT = some (.int z)
  | .node l r => l.CongrValid env M₀ ∧ r.CongrValid env M₀

private theorem baseLeaf_nm_safe : ∀ p < 4, noMathOps (baseLeaf p) = true ∧ substTidSafe (baseLeaf p) = true := by
  intro p hp
  rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem LeafSpec.maxTerm_nm_safe :
    ∀ {sp : LeafSpec}, sp.NmSafe → noMathOps sp.maxTerm = true ∧ substTidSafe sp.maxTerm = true
  | .leaf _ part none lt _, h => by
    obtain ⟨hp, -, -, rfl, -⟩ := h; exact baseLeaf_nm_safe part hp
  | .leaf _ part (some idxT) lt _, h => by
    obtain ⟨hp, -, hnm, hsf_i, rfl, -⟩ := h
    have ⟨hbn, hbs⟩ := baseLeaf_nm_safe part hp
    exact ⟨noMathOps_substTid hnm hbn, by
      have hsf : ∀ p < 4, substTidSafe (substTid idxT (baseLeaf p)) = true := by
        intro p' hp'
        rcases (show p' = 0 ∨ p' = 1 ∨ p' = 2 ∨ p' = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [baseLeaf, Numerics.t_112, Numerics.t_113, Numerics.t_114, Numerics.t_115, substTid, substTidSafe, noLocalVars, hsf_i]
      exact hsf part hp⟩
  | .node l r, ⟨hl, hr⟩ => by
    have ⟨hln, hls⟩ := l.maxTerm_nm_safe hl
    have ⟨hrn, hrs⟩ := r.maxTerm_nm_safe hr
    exact ⟨by simp [LeafSpec.maxTerm, noMathOps, hln, hrn], by simp [LeafSpec.maxTerm, substTidSafe, hls, hrs]⟩

private def mainLeafSpec : LeafSpec :=
  .node
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node
                  (.node
                    (.leaf 0 0 none Numerics.t_112 Numerics.t_280)
                    (.leaf 0 1 none Numerics.t_113 Numerics.t_280))
                  (.leaf 0 2 none Numerics.t_114 Numerics.t_280))
                (.leaf 0 3 none Numerics.t_115 Numerics.t_280))
              (.node
                (.node
                  (.node
                    (.leaf 16 0 (some Numerics.t_117) Numerics.t_118 Numerics.t_281)
                    (.leaf 16 1 (some Numerics.t_117) Numerics.t_119 Numerics.t_281))
                  (.leaf 16 2 (some Numerics.t_117) Numerics.t_120 Numerics.t_281))
                (.leaf 16 3 (some Numerics.t_117) Numerics.t_121 Numerics.t_281)))
            (.node
              (.node
                (.node
                  (.node
                    (.leaf 8 0 (some Numerics.t_122) Numerics.t_123 Numerics.t_282)
                    (.leaf 8 1 (some Numerics.t_122) Numerics.t_124 Numerics.t_282))
                  (.leaf 8 2 (some Numerics.t_122) Numerics.t_125 Numerics.t_282))
                (.leaf 8 3 (some Numerics.t_122) Numerics.t_126 Numerics.t_282))
              (.node
                (.node
                  (.node
                    (.leaf 24 0 (some Numerics.t_127) Numerics.t_128 Numerics.t_283)
                    (.leaf 24 1 (some Numerics.t_127) Numerics.t_129 Numerics.t_283))
                  (.leaf 24 2 (some Numerics.t_127) Numerics.t_130 Numerics.t_283))
                (.leaf 24 3 (some Numerics.t_127) Numerics.t_131 Numerics.t_283))))
          (.node
            (.node
              (.node
                (.node
                  (.node
                    (.leaf 4 0 (some Numerics.t_132) Numerics.t_133 Numerics.t_284)
                    (.leaf 4 1 (some Numerics.t_132) Numerics.t_134 Numerics.t_284))
                  (.leaf 4 2 (some Numerics.t_132) Numerics.t_135 Numerics.t_284))
                (.leaf 4 3 (some Numerics.t_132) Numerics.t_136 Numerics.t_284))
              (.node
                (.node
                  (.node
                    (.leaf 20 0 (some Numerics.t_138) Numerics.t_139 Numerics.t_285)
                    (.leaf 20 1 (some Numerics.t_138) Numerics.t_140 Numerics.t_285))
                  (.leaf 20 2 (some Numerics.t_138) Numerics.t_141 Numerics.t_285))
                (.leaf 20 3 (some Numerics.t_138) Numerics.t_142 Numerics.t_285)))
            (.node
              (.node
                (.node
                  (.node
                    (.leaf 12 0 (some Numerics.t_143) Numerics.t_144 Numerics.t_286)
                    (.leaf 12 1 (some Numerics.t_143) Numerics.t_145 Numerics.t_286))
                  (.leaf 12 2 (some Numerics.t_143) Numerics.t_146 Numerics.t_286))
                (.leaf 12 3 (some Numerics.t_143) Numerics.t_147 Numerics.t_286))
              (.node
                (.node
                  (.node
                    (.leaf 28 0 (some Numerics.t_148) Numerics.t_149 Numerics.t_287)
                    (.leaf 28 1 (some Numerics.t_148) Numerics.t_150 Numerics.t_287))
                  (.leaf 28 2 (some Numerics.t_148) Numerics.t_151 Numerics.t_287))
                (.leaf 28 3 (some Numerics.t_148) Numerics.t_152 Numerics.t_287)))))
        (.node
          (.node
            (.node
              (.node
                (.node
                  (.node
                    (.leaf 2 0 (some Numerics.t_153) Numerics.t_154 Numerics.t_288)
                    (.leaf 2 1 (some Numerics.t_153) Numerics.t_155 Numerics.t_288))
                  (.leaf 2 2 (some Numerics.t_153) Numerics.t_156 Numerics.t_288))
                (.leaf 2 3 (some Numerics.t_153) Numerics.t_157 Numerics.t_288))
              (.node
                (.node
                  (.node
                    (.leaf 18 0 (some Numerics.t_159) Numerics.t_160 Numerics.t_289)
                    (.leaf 18 1 (some Numerics.t_159) Numerics.t_161 Numerics.t_289))
                  (.leaf 18 2 (some Numerics.t_159) Numerics.t_162 Numerics.t_289))
                (.leaf 18 3 (some Numerics.t_159) Numerics.t_163 Numerics.t_289)))
            (.node
              (.node
                (.node
                  (.node
                    (.leaf 10 0 (some Numerics.t_164) Numerics.t_165 Numerics.t_290)
                    (.leaf 10 1 (some Numerics.t_164) Numerics.t_166 Numerics.t_290))
                  (.leaf 10 2 (some Numerics.t_164) Numerics.t_167 Numerics.t_290))
                (.leaf 10 3 (some Numerics.t_164) Numerics.t_168 Numerics.t_290))
              (.node
                (.node
                  (.node
                    (.leaf 26 0 (some Numerics.t_169) Numerics.t_170 Numerics.t_291)
                    (.leaf 26 1 (some Numerics.t_169) Numerics.t_171 Numerics.t_291))
                  (.leaf 26 2 (some Numerics.t_169) Numerics.t_172 Numerics.t_291))
                (.leaf 26 3 (some Numerics.t_169) Numerics.t_173 Numerics.t_291))))
          (.node
            (.node
              (.node
                (.node
                  (.node
                    (.leaf 6 0 (some Numerics.t_174) Numerics.t_175 Numerics.t_292)
                    (.leaf 6 1 (some Numerics.t_174) Numerics.t_176 Numerics.t_292))
                  (.leaf 6 2 (some Numerics.t_174) Numerics.t_177 Numerics.t_292))
                (.leaf 6 3 (some Numerics.t_174) Numerics.t_178 Numerics.t_292))
              (.node
                (.node
                  (.node
                    (.leaf 22 0 (some Numerics.t_180) Numerics.t_181 Numerics.t_293)
                    (.leaf 22 1 (some Numerics.t_180) Numerics.t_182 Numerics.t_293))
                  (.leaf 22 2 (some Numerics.t_180) Numerics.t_183 Numerics.t_293))
                (.leaf 22 3 (some Numerics.t_180) Numerics.t_184 Numerics.t_293)))
            (.node
              (.node
                (.node
                  (.node
                    (.leaf 14 0 (some Numerics.t_185) Numerics.t_186 Numerics.t_294)
                    (.leaf 14 1 (some Numerics.t_185) Numerics.t_187 Numerics.t_294))
                  (.leaf 14 2 (some Numerics.t_185) Numerics.t_188 Numerics.t_294))
                (.leaf 14 3 (some Numerics.t_185) Numerics.t_189 Numerics.t_294))
              (.node
                (.node
                  (.node
                    (.leaf 30 0 (some Numerics.t_190) Numerics.t_191 Numerics.t_295)
                    (.leaf 30 1 (some Numerics.t_190) Numerics.t_192 Numerics.t_295))
                  (.leaf 30 2 (some Numerics.t_190) Numerics.t_193 Numerics.t_295))
                (.leaf 30 3 (some Numerics.t_190) Numerics.t_194 Numerics.t_295))))))
      (.node
        (.node
          (.node
            (.node
              (.node
                (.node
                  (.node
                    (.leaf 1 0 (some Numerics.t_195) Numerics.t_196 Numerics.t_296)
                    (.leaf 1 1 (some Numerics.t_195) Numerics.t_197 Numerics.t_296))
                  (.leaf 1 2 (some Numerics.t_195) Numerics.t_198 Numerics.t_296))
                (.leaf 1 3 (some Numerics.t_195) Numerics.t_199 Numerics.t_296))
              (.node
                (.node
                  (.node
                    (.leaf 17 0 (some Numerics.t_201) Numerics.t_202 Numerics.t_297)
                    (.leaf 17 1 (some Numerics.t_201) Numerics.t_203 Numerics.t_297))
                  (.leaf 17 2 (some Numerics.t_201) Numerics.t_204 Numerics.t_297))
                (.leaf 17 3 (some Numerics.t_201) Numerics.t_205 Numerics.t_297)))
            (.node
              (.node
                (.node
                  (.node
                    (.leaf 9 0 (some Numerics.t_206) Numerics.t_207 Numerics.t_298)
                    (.leaf 9 1 (some Numerics.t_206) Numerics.t_208 Numerics.t_298))
                  (.leaf 9 2 (some Numerics.t_206) Numerics.t_209 Numerics.t_298))
                (.leaf 9 3 (some Numerics.t_206) Numerics.t_210 Numerics.t_298))
              (.node
                (.node
                  (.node
                    (.leaf 25 0 (some Numerics.t_211) Numerics.t_212 Numerics.t_299)
                    (.leaf 25 1 (some Numerics.t_211) Numerics.t_213 Numerics.t_299))
                  (.leaf 25 2 (some Numerics.t_211) Numerics.t_214 Numerics.t_299))
                (.leaf 25 3 (some Numerics.t_211) Numerics.t_215 Numerics.t_299))))
          (.node
            (.node
              (.node
                (.node
                  (.node
                    (.leaf 5 0 (some Numerics.t_216) Numerics.t_217 Numerics.t_300)
                    (.leaf 5 1 (some Numerics.t_216) Numerics.t_218 Numerics.t_300))
                  (.leaf 5 2 (some Numerics.t_216) Numerics.t_219 Numerics.t_300))
                (.leaf 5 3 (some Numerics.t_216) Numerics.t_220 Numerics.t_300))
              (.node
                (.node
                  (.node
                    (.leaf 21 0 (some Numerics.t_222) Numerics.t_223 Numerics.t_301)
                    (.leaf 21 1 (some Numerics.t_222) Numerics.t_224 Numerics.t_301))
                  (.leaf 21 2 (some Numerics.t_222) Numerics.t_225 Numerics.t_301))
                (.leaf 21 3 (some Numerics.t_222) Numerics.t_226 Numerics.t_301)))
            (.node
              (.node
                (.node
                  (.node
                    (.leaf 13 0 (some Numerics.t_227) Numerics.t_228 Numerics.t_302)
                    (.leaf 13 1 (some Numerics.t_227) Numerics.t_229 Numerics.t_302))
                  (.leaf 13 2 (some Numerics.t_227) Numerics.t_230 Numerics.t_302))
                (.leaf 13 3 (some Numerics.t_227) Numerics.t_231 Numerics.t_302))
              (.node
                (.node
                  (.node
                    (.leaf 29 0 (some Numerics.t_232) Numerics.t_233 Numerics.t_303)
                    (.leaf 29 1 (some Numerics.t_232) Numerics.t_234 Numerics.t_303))
                  (.leaf 29 2 (some Numerics.t_232) Numerics.t_235 Numerics.t_303))
                (.leaf 29 3 (some Numerics.t_232) Numerics.t_236 Numerics.t_303)))))
        (.node
          (.node
            (.node
              (.node
                (.node
                  (.node
                    (.leaf 3 0 (some Numerics.t_237) Numerics.t_238 Numerics.t_304)
                    (.leaf 3 1 (some Numerics.t_237) Numerics.t_239 Numerics.t_304))
                  (.leaf 3 2 (some Numerics.t_237) Numerics.t_240 Numerics.t_304))
                (.leaf 3 3 (some Numerics.t_237) Numerics.t_241 Numerics.t_304))
              (.node
                (.node
                  (.node
                    (.leaf 19 0 (some Numerics.t_243) Numerics.t_244 Numerics.t_305)
                    (.leaf 19 1 (some Numerics.t_243) Numerics.t_245 Numerics.t_305))
                  (.leaf 19 2 (some Numerics.t_243) Numerics.t_246 Numerics.t_305))
                (.leaf 19 3 (some Numerics.t_243) Numerics.t_247 Numerics.t_305)))
            (.node
              (.node
                (.node
                  (.node
                    (.leaf 11 0 (some Numerics.t_248) Numerics.t_249 Numerics.t_306)
                    (.leaf 11 1 (some Numerics.t_248) Numerics.t_250 Numerics.t_306))
                  (.leaf 11 2 (some Numerics.t_248) Numerics.t_251 Numerics.t_306))
                (.leaf 11 3 (some Numerics.t_248) Numerics.t_252 Numerics.t_306))
              (.node
                (.node
                  (.node
                    (.leaf 27 0 (some Numerics.t_253) Numerics.t_254 Numerics.t_307)
                    (.leaf 27 1 (some Numerics.t_253) Numerics.t_255 Numerics.t_307))
                  (.leaf 27 2 (some Numerics.t_253) Numerics.t_256 Numerics.t_307))
                (.leaf 27 3 (some Numerics.t_253) Numerics.t_257 Numerics.t_307))))
          (.node
            (.node
              (.node
                (.node
                  (.node
                    (.leaf 7 0 (some Numerics.t_258) Numerics.t_259 Numerics.t_308)
                    (.leaf 7 1 (some Numerics.t_258) Numerics.t_260 Numerics.t_308))
                  (.leaf 7 2 (some Numerics.t_258) Numerics.t_261 Numerics.t_308))
                (.leaf 7 3 (some Numerics.t_258) Numerics.t_262 Numerics.t_308))
              (.node
                (.node
                  (.node
                    (.leaf 23 0 (some Numerics.t_264) Numerics.t_265 Numerics.t_309)
                    (.leaf 23 1 (some Numerics.t_264) Numerics.t_266 Numerics.t_309))
                  (.leaf 23 2 (some Numerics.t_264) Numerics.t_267 Numerics.t_309))
                (.leaf 23 3 (some Numerics.t_264) Numerics.t_268 Numerics.t_309)))
            (.node
              (.node
                (.node
                  (.node
                    (.leaf 15 0 (some Numerics.t_269) Numerics.t_270 Numerics.t_310)
                    (.leaf 15 1 (some Numerics.t_269) Numerics.t_271 Numerics.t_310))
                  (.leaf 15 2 (some Numerics.t_269) Numerics.t_272 Numerics.t_310))
                (.leaf 15 3 (some Numerics.t_269) Numerics.t_273 Numerics.t_310))
              (.node
                (.node
                  (.node
                    (.leaf 31 0 (some Numerics.t_274) Numerics.t_275 Numerics.t_311)
                    (.leaf 31 1 (some Numerics.t_274) Numerics.t_276 Numerics.t_311))
                  (.leaf 31 2 (some Numerics.t_274) Numerics.t_277 Numerics.t_311))
                (.leaf 31 3 (some Numerics.t_274) Numerics.t_278 Numerics.t_311))))))

private theorem mainLeafSpec_max : mainLeafSpec.maxTerm = Numerics.t_279 := rfl
private theorem mainLeafSpec_sum : mainLeafSpec.sumTerm = Numerics.t_312 := rfl

private theorem mainLeafSpec_nmSafe : mainLeafSpec.NmSafe := by
  have hnm_t_117 : noMathOps Numerics.t_117 = true := by decide
  have hnm_t_122 : noMathOps Numerics.t_122 = true := by decide
  have hnm_t_127 : noMathOps Numerics.t_127 = true := by
    simp only [Numerics.t_127, noMathOps, hnm_t_122, Bool.and_self]
  have hnm_t_132 : noMathOps Numerics.t_132 = true := by decide
  have hnm_t_138 : noMathOps Numerics.t_138 = true := by
    simp only [Numerics.t_138, Numerics.t_137, noMathOps, hnm_t_132, Bool.and_self]
  have hnm_t_143 : noMathOps Numerics.t_143 = true := by
    simp only [Numerics.t_143, Numerics.t_137, noMathOps, hnm_t_132, Bool.and_self]
  have hnm_t_148 : noMathOps Numerics.t_148 = true := by
    simp only [Numerics.t_148, noMathOps, hnm_t_143, Bool.and_self]
  have hnm_t_153 : noMathOps Numerics.t_153 = true := by decide
  have hnm_t_159 : noMathOps Numerics.t_159 = true := by
    simp only [Numerics.t_159, Numerics.t_158, noMathOps, hnm_t_153, Bool.and_self]
  have hnm_t_164 : noMathOps Numerics.t_164 = true := by
    simp only [Numerics.t_164, Numerics.t_158, noMathOps, hnm_t_153, Bool.and_self]
  have hnm_t_169 : noMathOps Numerics.t_169 = true := by
    simp only [Numerics.t_169, noMathOps, hnm_t_164, Bool.and_self]
  have hnm_t_174 : noMathOps Numerics.t_174 = true := by
    simp only [Numerics.t_174, Numerics.t_158, noMathOps, hnm_t_153, Bool.and_self]
  have hnm_t_180 : noMathOps Numerics.t_180 = true := by
    simp only [Numerics.t_180, Numerics.t_179, noMathOps, hnm_t_174, Bool.and_self]
  have hnm_t_185 : noMathOps Numerics.t_185 = true := by
    simp only [Numerics.t_185, Numerics.t_179, noMathOps, hnm_t_174, Bool.and_self]
  have hnm_t_190 : noMathOps Numerics.t_190 = true := by
    simp only [Numerics.t_190, noMathOps, hnm_t_185, Bool.and_self]
  have hnm_t_195 : noMathOps Numerics.t_195 = true := by decide
  have hnm_t_201 : noMathOps Numerics.t_201 = true := by
    simp only [Numerics.t_201, Numerics.t_200, noMathOps, hnm_t_195, Bool.and_self]
  have hnm_t_206 : noMathOps Numerics.t_206 = true := by
    simp only [Numerics.t_206, Numerics.t_200, noMathOps, hnm_t_195, Bool.and_self]
  have hnm_t_211 : noMathOps Numerics.t_211 = true := by
    simp only [Numerics.t_211, noMathOps, hnm_t_206, Bool.and_self]
  have hnm_t_216 : noMathOps Numerics.t_216 = true := by
    simp only [Numerics.t_216, Numerics.t_200, noMathOps, hnm_t_195, Bool.and_self]
  have hnm_t_222 : noMathOps Numerics.t_222 = true := by
    simp only [Numerics.t_222, Numerics.t_221, noMathOps, hnm_t_216, Bool.and_self]
  have hnm_t_227 : noMathOps Numerics.t_227 = true := by
    simp only [Numerics.t_227, Numerics.t_221, noMathOps, hnm_t_216, Bool.and_self]
  have hnm_t_232 : noMathOps Numerics.t_232 = true := by
    simp only [Numerics.t_232, noMathOps, hnm_t_227, Bool.and_self]
  have hnm_t_237 : noMathOps Numerics.t_237 = true := by
    simp only [Numerics.t_237, Numerics.t_200, noMathOps, hnm_t_195, Bool.and_self]
  have hnm_t_243 : noMathOps Numerics.t_243 = true := by
    simp only [Numerics.t_243, Numerics.t_242, noMathOps, hnm_t_237, Bool.and_self]
  have hnm_t_248 : noMathOps Numerics.t_248 = true := by
    simp only [Numerics.t_248, Numerics.t_242, noMathOps, hnm_t_237, Bool.and_self]
  have hnm_t_253 : noMathOps Numerics.t_253 = true := by
    simp only [Numerics.t_253, noMathOps, hnm_t_248, Bool.and_self]
  have hnm_t_258 : noMathOps Numerics.t_258 = true := by
    simp only [Numerics.t_258, Numerics.t_242, noMathOps, hnm_t_237, Bool.and_self]
  have hnm_t_264 : noMathOps Numerics.t_264 = true := by
    simp only [Numerics.t_264, Numerics.t_263, noMathOps, hnm_t_258, Bool.and_self]
  have hnm_t_269 : noMathOps Numerics.t_269 = true := by
    simp only [Numerics.t_269, Numerics.t_263, noMathOps, hnm_t_258, Bool.and_self]
  have hnm_t_274 : noMathOps Numerics.t_274 = true := by
    simp only [Numerics.t_274, noMathOps, hnm_t_269, Bool.and_self]
  have hsf_t_117 : substTidSafe Numerics.t_117 = true := by decide
  have hsf_t_122 : substTidSafe Numerics.t_122 = true := by decide
  have hsf_t_127 : substTidSafe Numerics.t_127 = true := by
    simp only [Numerics.t_127, substTidSafe, hsf_t_122, Bool.and_self]
  have hsf_t_132 : substTidSafe Numerics.t_132 = true := by decide
  have hsf_t_138 : substTidSafe Numerics.t_138 = true := by
    simp only [Numerics.t_138, Numerics.t_137, substTidSafe, hsf_t_132, Bool.and_self]
  have hsf_t_143 : substTidSafe Numerics.t_143 = true := by
    simp only [Numerics.t_143, Numerics.t_137, substTidSafe, hsf_t_132, Bool.and_self]
  have hsf_t_148 : substTidSafe Numerics.t_148 = true := by
    simp only [Numerics.t_148, substTidSafe, hsf_t_143, Bool.and_self]
  have hsf_t_153 : substTidSafe Numerics.t_153 = true := by decide
  have hsf_t_159 : substTidSafe Numerics.t_159 = true := by
    simp only [Numerics.t_159, Numerics.t_158, substTidSafe, hsf_t_153, Bool.and_self]
  have hsf_t_164 : substTidSafe Numerics.t_164 = true := by
    simp only [Numerics.t_164, Numerics.t_158, substTidSafe, hsf_t_153, Bool.and_self]
  have hsf_t_169 : substTidSafe Numerics.t_169 = true := by
    simp only [Numerics.t_169, substTidSafe, hsf_t_164, Bool.and_self]
  have hsf_t_174 : substTidSafe Numerics.t_174 = true := by
    simp only [Numerics.t_174, Numerics.t_158, substTidSafe, hsf_t_153, Bool.and_self]
  have hsf_t_180 : substTidSafe Numerics.t_180 = true := by
    simp only [Numerics.t_180, Numerics.t_179, substTidSafe, hsf_t_174, Bool.and_self]
  have hsf_t_185 : substTidSafe Numerics.t_185 = true := by
    simp only [Numerics.t_185, Numerics.t_179, substTidSafe, hsf_t_174, Bool.and_self]
  have hsf_t_190 : substTidSafe Numerics.t_190 = true := by
    simp only [Numerics.t_190, substTidSafe, hsf_t_185, Bool.and_self]
  have hsf_t_195 : substTidSafe Numerics.t_195 = true := by decide
  have hsf_t_201 : substTidSafe Numerics.t_201 = true := by
    simp only [Numerics.t_201, Numerics.t_200, substTidSafe, hsf_t_195, Bool.and_self]
  have hsf_t_206 : substTidSafe Numerics.t_206 = true := by
    simp only [Numerics.t_206, Numerics.t_200, substTidSafe, hsf_t_195, Bool.and_self]
  have hsf_t_211 : substTidSafe Numerics.t_211 = true := by
    simp only [Numerics.t_211, substTidSafe, hsf_t_206, Bool.and_self]
  have hsf_t_216 : substTidSafe Numerics.t_216 = true := by
    simp only [Numerics.t_216, Numerics.t_200, substTidSafe, hsf_t_195, Bool.and_self]
  have hsf_t_222 : substTidSafe Numerics.t_222 = true := by
    simp only [Numerics.t_222, Numerics.t_221, substTidSafe, hsf_t_216, Bool.and_self]
  have hsf_t_227 : substTidSafe Numerics.t_227 = true := by
    simp only [Numerics.t_227, Numerics.t_221, substTidSafe, hsf_t_216, Bool.and_self]
  have hsf_t_232 : substTidSafe Numerics.t_232 = true := by
    simp only [Numerics.t_232, substTidSafe, hsf_t_227, Bool.and_self]
  have hsf_t_237 : substTidSafe Numerics.t_237 = true := by
    simp only [Numerics.t_237, Numerics.t_200, substTidSafe, hsf_t_195, Bool.and_self]
  have hsf_t_243 : substTidSafe Numerics.t_243 = true := by
    simp only [Numerics.t_243, Numerics.t_242, substTidSafe, hsf_t_237, Bool.and_self]
  have hsf_t_248 : substTidSafe Numerics.t_248 = true := by
    simp only [Numerics.t_248, Numerics.t_242, substTidSafe, hsf_t_237, Bool.and_self]
  have hsf_t_253 : substTidSafe Numerics.t_253 = true := by
    simp only [Numerics.t_253, substTidSafe, hsf_t_248, Bool.and_self]
  have hsf_t_258 : substTidSafe Numerics.t_258 = true := by
    simp only [Numerics.t_258, Numerics.t_242, substTidSafe, hsf_t_237, Bool.and_self]
  have hsf_t_264 : substTidSafe Numerics.t_264 = true := by
    simp only [Numerics.t_264, Numerics.t_263, substTidSafe, hsf_t_258, Bool.and_self]
  have hsf_t_269 : substTidSafe Numerics.t_269 = true := by
    simp only [Numerics.t_269, Numerics.t_263, substTidSafe, hsf_t_258, Bool.and_self]
  have hsf_t_274 : substTidSafe Numerics.t_274 = true := by
    simp only [Numerics.t_274, substTidSafe, hsf_t_269, Bool.and_self]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨by decide, by decide, rfl, rfl, rfl⟩, ⟨by decide, by decide, rfl, rfl, rfl⟩⟩, ⟨by decide, by decide, rfl, rfl, rfl⟩⟩, ⟨by decide, by decide, rfl, rfl, rfl⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_117, hsf_t_117, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_117, hsf_t_117, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_117, hsf_t_117, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_117, hsf_t_117, rfl, rfl⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, by decide, hnm_t_122, hsf_t_122, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_122, hsf_t_122, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_122, hsf_t_122, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_122, hsf_t_122, rfl, rfl⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_127, hsf_t_127, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_127, hsf_t_127, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_127, hsf_t_127, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_127, hsf_t_127, rfl, rfl⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨by decide, by decide, hnm_t_132, hsf_t_132, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_132, hsf_t_132, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_132, hsf_t_132, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_132, hsf_t_132, rfl, rfl⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_138, hsf_t_138, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_138, hsf_t_138, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_138, hsf_t_138, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_138, hsf_t_138, rfl, rfl⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, by decide, hnm_t_143, hsf_t_143, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_143, hsf_t_143, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_143, hsf_t_143, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_143, hsf_t_143, rfl, rfl⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_148, hsf_t_148, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_148, hsf_t_148, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_148, hsf_t_148, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_148, hsf_t_148, rfl, rfl⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨by decide, by decide, hnm_t_153, hsf_t_153, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_153, hsf_t_153, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_153, hsf_t_153, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_153, hsf_t_153, rfl, rfl⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_159, hsf_t_159, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_159, hsf_t_159, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_159, hsf_t_159, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_159, hsf_t_159, rfl, rfl⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, by decide, hnm_t_164, hsf_t_164, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_164, hsf_t_164, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_164, hsf_t_164, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_164, hsf_t_164, rfl, rfl⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_169, hsf_t_169, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_169, hsf_t_169, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_169, hsf_t_169, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_169, hsf_t_169, rfl, rfl⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨by decide, by decide, hnm_t_174, hsf_t_174, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_174, hsf_t_174, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_174, hsf_t_174, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_174, hsf_t_174, rfl, rfl⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_180, hsf_t_180, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_180, hsf_t_180, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_180, hsf_t_180, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_180, hsf_t_180, rfl, rfl⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, by decide, hnm_t_185, hsf_t_185, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_185, hsf_t_185, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_185, hsf_t_185, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_185, hsf_t_185, rfl, rfl⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_190, hsf_t_190, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_190, hsf_t_190, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_190, hsf_t_190, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_190, hsf_t_190, rfl, rfl⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨by decide, by decide, hnm_t_195, hsf_t_195, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_195, hsf_t_195, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_195, hsf_t_195, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_195, hsf_t_195, rfl, rfl⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_201, hsf_t_201, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_201, hsf_t_201, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_201, hsf_t_201, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_201, hsf_t_201, rfl, rfl⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, by decide, hnm_t_206, hsf_t_206, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_206, hsf_t_206, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_206, hsf_t_206, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_206, hsf_t_206, rfl, rfl⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_211, hsf_t_211, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_211, hsf_t_211, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_211, hsf_t_211, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_211, hsf_t_211, rfl, rfl⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨by decide, by decide, hnm_t_216, hsf_t_216, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_216, hsf_t_216, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_216, hsf_t_216, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_216, hsf_t_216, rfl, rfl⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_222, hsf_t_222, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_222, hsf_t_222, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_222, hsf_t_222, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_222, hsf_t_222, rfl, rfl⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, by decide, hnm_t_227, hsf_t_227, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_227, hsf_t_227, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_227, hsf_t_227, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_227, hsf_t_227, rfl, rfl⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_232, hsf_t_232, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_232, hsf_t_232, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_232, hsf_t_232, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_232, hsf_t_232, rfl, rfl⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨by decide, by decide, hnm_t_237, hsf_t_237, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_237, hsf_t_237, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_237, hsf_t_237, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_237, hsf_t_237, rfl, rfl⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_243, hsf_t_243, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_243, hsf_t_243, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_243, hsf_t_243, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_243, hsf_t_243, rfl, rfl⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, by decide, hnm_t_248, hsf_t_248, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_248, hsf_t_248, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_248, hsf_t_248, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_248, hsf_t_248, rfl, rfl⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_253, hsf_t_253, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_253, hsf_t_253, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_253, hsf_t_253, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_253, hsf_t_253, rfl, rfl⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨by decide, by decide, hnm_t_258, hsf_t_258, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_258, hsf_t_258, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_258, hsf_t_258, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_258, hsf_t_258, rfl, rfl⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_264, hsf_t_264, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_264, hsf_t_264, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_264, hsf_t_264, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_264, hsf_t_264, rfl, rfl⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, by decide, hnm_t_269, hsf_t_269, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_269, hsf_t_269, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_269, hsf_t_269, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_269, hsf_t_269, rfl, rfl⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_274, hsf_t_274, rfl, rfl⟩, ⟨by decide, by decide, hnm_t_274, hsf_t_274, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_274, hsf_t_274, rfl, rfl⟩⟩, ⟨by decide, by decide, hnm_t_274, hsf_t_274, rfl, rfl⟩⟩⟩⟩⟩⟩⟩

private theorem t_msafe_nm_safe : noMathOps Numerics.t_280 = true ∧ substTidSafe Numerics.t_280 = true := by
  have ⟨hmn, hms⟩ := mainLeafSpec.maxTerm_nm_safe mainLeafSpec_nmSafe
  rw [mainLeafSpec_max] at hmn hms
  exact ⟨by simp [Numerics.t_280, noMathOps, hmn], by simp [Numerics.t_280, substTidSafe, hms]⟩

private theorem LeafSpec.maxVal_eq_sup (g : Nat → ExtReal ℝ) (lane : Nat) :
    ∀ sp : LeafSpec, sp.maxVal g lane = (sp.splits lane).toFinset.sup g
  | .leaf mask part _ _ _ => by simp [LeafSpec.maxVal, LeafSpec.splits]
  | .node l r => by
    simp only [LeafSpec.maxVal, LeafSpec.splits, List.toFinset_append, Finset.sup_union,
      l.maxVal_eq_sup g lane, r.maxVal_eq_sup g lane]

private theorem LeafSpec.sumVal_eq_sum (h : Nat → ℝ) (lane : Nat) :
    ∀ sp : LeafSpec, (sp.splits lane).Nodup → sp.sumVal h lane = ∑ s ∈ (sp.splits lane).toFinset, h s
  | .leaf mask part _ _ _, _ => by simp [LeafSpec.sumVal, LeafSpec.splits]
  | .node l r, hnd => by
    simp only [LeafSpec.splits, List.nodup_append] at hnd
    have hdisj : Disjoint (l.splits lane).toFinset (r.splits lane).toFinset := by
      rw [Finset.disjoint_left]
      intro a hal har
      exact hnd.2.2 a (List.mem_toFinset.mp hal) a (List.mem_toFinset.mp har) rfl
    simp only [LeafSpec.sumVal, LeafSpec.splits, List.toFinset_append, Finset.sum_union hdisj,
      l.sumVal_eq_sum h lane hnd.1, r.sumVal_eq_sum h lane hnd.2.1]

private def LeafSpec.pairs : LeafSpec → List (Nat × Nat)
  | .leaf mask part _ _ _ => [(mask, part)]
  | .node l r => l.pairs ++ r.pairs

private theorem LeafSpec.splits_eq_map_pairs (lane : Nat) :
    ∀ sp : LeafSpec, sp.splits lane = sp.pairs.map (fun mp => mp.2 * 32 + (lane ^^^ mp.1))
  | .leaf _ _ _ _ _ => rfl
  | .node l r => by
    simp only [LeafSpec.splits, LeafSpec.pairs, List.map_append,
      l.splits_eq_map_pairs lane, r.splits_eq_map_pairs lane]

private theorem mainLeafSpec_splits_finset (lane : Nat) (hlane : lane < 32) :
    (mainLeafSpec.splits lane).toFinset = Finset.range 128 ∧ (mainLeafSpec.splits lane).Nodup := by
  have hchk : (mainLeafSpec.pairs.length == 128 &&
      mainLeafSpec.pairs.all (fun mp => decide (mp.1 < 32) && decide (mp.2 < 4)) &&
      (List.range 32).all fun m => (List.range 4).all fun p => mainLeafSpec.pairs.contains (m, p)) = true := by decide
  have hxor : ((List.range 32).all fun a => (List.range 32).all fun b =>
      decide (a ^^^ b < 32) && (a ^^^ (a ^^^ b) == b)) = true := by decide
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq, List.contains_eq_mem] at hchk hxor
  have hmap := mainLeafSpec.splits_eq_map_pairs lane
  have hfs : (mainLeafSpec.splits lane).toFinset = Finset.range 128 := by
    ext s; simp only [List.mem_toFinset, Finset.mem_range, hmap, List.mem_map]
    constructor
    · rintro ⟨⟨m, p⟩, hmp, rfl⟩
      have hbd := hchk.1.2 (m, p) hmp
      have hx := (hxor lane hlane m hbd.1).1
      dsimp only at hbd hx ⊢; omega
    · intro hs
      have hrem : s % 32 < 32 := Nat.mod_lt s (by decide)
      have hx := hxor lane hlane (s % 32) hrem
      refine ⟨(lane ^^^ (s % 32), s / 32), hchk.2 _ hx.1 (s / 32) (by omega), ?_⟩
      rw [hx.2]; omega
  have hlen : (mainLeafSpec.splits lane).length = 128 := by rw [hmap, List.length_map, hchk.1.1]
  have hnd : (mainLeafSpec.splits lane).Nodup :=
    List.dedup_eq_self.mp ((List.dedup_sublist _).eq_of_length (by
      rw [← List.card_toFinset, hfs, Finset.card_range, hlen]))
  exact ⟨hfs, hnd⟩

private theorem LeafSpec.eval_max {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {kv : ℤ}
    {g : Nat → ExtReal ℝ} {u : Nat}
    (hu : u < 128)
    (hleaf : ∀ (u' : Nat) (hu' : u' < 128), u' / 32 = u / 32 →
      ∀ (p : Nat), p < 4 →
        ∃ v : Val ℝ, exactVal (envAt env 0 (u' : ℤ) kv) M₀ (baseLeaf p) = some v ∧
          FP.ofVal .fp32 v = some (g (p * 32 + u' % 32))) :
    ∀ {sp : LeafSpec}, sp.Valid env M₀ kv →
      ∃ v : Val ℝ, exactVal (envAt env 0 (u : ℤ) kv) M₀ sp.maxTerm = some v ∧
        FP.ofVal .fp32 v = some (sp.maxVal g (u % 32))
  | .leaf mask part none lt _, h => by
    obtain ⟨hp, -, rfl, rfl, -⟩ := h
    obtain ⟨v, hv, hfp⟩ := hleaf u hu rfl part hp
    refine ⟨v, hv, ?_⟩; simpa [LeafSpec.maxVal] using hfp
  | .leaf mask part (some idxT) lt _, h => by
    obtain ⟨hp, hmk, hnm, rfl, -, hidx⟩ := h
    set u' := 32 * (u / 32) + ((u % 32) ^^^ mask)
    have hu'_xor : (u % 32) ^^^ mask < 32 :=
      Nat.xor_lt_two_pow (n := 5) (by have := Nat.mod_lt u (by decide : 0 < 32); omega) (by omega)
    have hu'_lt : u' < 128 := by omega
    have hu'_div : u' / 32 = u / 32 := by omega
    have hu'_mod : u' % 32 = (u % 32) ^^^ mask := by omega
    obtain ⟨v, hv, hfp⟩ := hleaf u' hu'_lt hu'_div part hp
    have ⟨hbn, hbs⟩ := baseLeaf_nm_safe part hp
    have hst : exactVal (envAt env 0 (u : ℤ) kv) M₀ (substTid idxT (baseLeaf part)) = some v := by
      rw [exactVal_substTid_noMath hnm hbn hbs (hidx u hu), envSetTid_envAt]; exact hv
    refine ⟨v, hst, ?_⟩; simpa [LeafSpec.maxVal, hu'_mod] using hfp
  | .node l r, ⟨hl, hr⟩ => by
    obtain ⟨vl, hvl, hfpl⟩ := l.eval_max hu hleaf hl
    obtain ⟨vr, hvr, hfpr⟩ := r.eval_max hu hleaf hr
    exact ⟨_, exactVal_fbin_max_f32 (m := fMod) rfl hvl hvr hfpl hfpr, rfl⟩

private theorem LeafSpec.eval_sum {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {kv : ℤ}
    {g : Nat → ExtReal ℝ} {hfn : Nat → ℝ} {m : ℝ} {u : Nat}
    (hu : u < 128)
    (hleaf : ∀ (u' : Nat) (hu' : u' < 128), u' / 32 = u / 32 →
      ∀ (p : Nat), p < 4 →
        ∃ v : Val ℝ, exactVal (envAt env 0 (u' : ℤ) kv) M₀ (baseLeaf p) = some v ∧
          FP.ofVal .fp32 v = some (g (p * 32 + u' % 32)))
    (hms : ∀ (u' : Nat) (hu' : u' < 128), u' / 32 = u / 32 →
      ∃ mVal : Val ℝ, exactVal (envAt env 0 (u' : ℤ) kv) M₀ Numerics.t_280 = some mVal ∧
        FP.ofVal .fp32 mVal = some (m : ExtReal ℝ))
    (hstep : ∀ s : Nat,
      (g s = ⊥ ∧ hfn s = 0) ∨ (∃ x : ℝ, g s = (x : ExtReal ℝ) ∧ hfn s = Real.exp (x - m))) :
    ∀ {sp : LeafSpec}, sp.Valid env M₀ kv →
      exactVal (envAt env 0 (u : ℤ) kv) M₀ sp.sumTerm = some (.num .fp32 ((sp.sumVal hfn (u % 32) : ℝ) : ExtReal ℝ))
  | .leaf mask part idxT? lt mt, h => by
    have hOne : ∀ (sIdx : Nat) (vl mVal : Val ℝ),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ lt = some vl →
        FP.ofVal .fp32 vl = some (g sIdx) →
        exactVal (envAt env 0 (u : ℤ) kv) M₀ mt = some mVal →
        FP.ofVal .fp32 mVal = some (m : ExtReal ℝ) →
        exactVal (envAt env 0 (u : ℤ) kv) M₀ (.app1 (.fun1 .ex2 exMod .f32) (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) lt mt) (.const 1069066811))) =
          some (.num .fp32 ((hfn sIdx : ℝ) : ExtReal ℝ)) := by
      intro sIdx vl mVal hvl hfpl hmt hmfp
      rcases hstep sIdx with ⟨hbot, hh0⟩ | ⟨x, hgx, hhx⟩
      · rw [hbot] at hfpl
        have hsub := exactVal_fbin_sub_f32_ext (m := fMod) rfl hvl hmt hfpl hmfp (FP.sub_bot_coe m)
        simpa [hh0, fp32Log2e] using exactVal_exp_f32_mulR_bot (m := exMod) (m' := fMod) hsub rfl
      · rw [hgx] at hfpl
        have hsub := exactVal_fbin_sub_f32 (m := fMod) rfl hvl hmt hfpl hmfp
        simpa [hhx, Spec.exp, fp32Log2e] using exactVal_exp_f32_mulR (m := exMod) (m' := fMod) hsub rfl
    cases idxT? with
    | none =>
      obtain ⟨hp, -, rfl, rfl, rfl⟩ := h
      obtain ⟨v, hv, hfp⟩ := hleaf u hu rfl part hp
      obtain ⟨mVal, hmt, hmfp⟩ := hms u hu rfl
      simpa [LeafSpec.sumTerm, LeafSpec.sumVal] using hOne (part * 32 + u % 32) v mVal hv hfp hmt hmfp
    | some idxT =>
      obtain ⟨hp, hmk, hnm, rfl, rfl, hidx⟩ := h
      set u' := 32 * (u / 32) + ((u % 32) ^^^ mask)
      have hu'_xor : (u % 32) ^^^ mask < 32 :=
        Nat.xor_lt_two_pow (n := 5) (by have := Nat.mod_lt u (by decide : 0 < 32); omega) (by omega)
      have hu'_lt : u' < 128 := by omega
      have hu'_div : u' / 32 = u / 32 := by omega
      have hu'_mod : u' % 32 = (u % 32) ^^^ mask := by omega
      obtain ⟨v, hv, hfp⟩ := hleaf u' hu'_lt hu'_div part hp
      obtain ⟨mVal, hmt', hmfp⟩ := hms u' hu'_lt hu'_div
      have ⟨hbn, hbs⟩ := baseLeaf_nm_safe part hp
      have hlt : exactVal (envAt env 0 (u : ℤ) kv) M₀ (substTid idxT (baseLeaf part)) = some v := by
        rw [exactVal_substTid_noMath hnm hbn hbs (hidx u hu), envSetTid_envAt]; exact hv
      have hmt : exactVal (envAt env 0 (u : ℤ) kv) M₀ (substTid idxT Numerics.t_280) = some mVal := by
        rw [exactVal_substTid_noMath hnm t_msafe_nm_safe.1 t_msafe_nm_safe.2 (hidx u hu), envSetTid_envAt]
        exact hmt'
      rw [hu'_mod] at hfp
      exact hOne (part * 32 + ((u % 32) ^^^ mask)) v mVal hlt hfp hmt hmfp
  | .node l r, ⟨hl, hr⟩ =>
    exactVal_fbin_add_f32 (m := fMod) rfl (l.eval_sum hu hleaf hms hstep hl) (r.eval_sum hu hleaf hms hstep hr) rfl rfl

private theorem LeafSpec.congr_max {env2 env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {sp : LeafSpec} (hcv : sp.CongrValid env M₀)
    (hbase_c : ∀ (u kv' : ℤ) (p : Nat), p < 4 →
      exactVal (envAt env2 0 u kv') M₀ (baseLeaf p) = exactVal (envAt env 0 u kv') M₀ (baseLeaf p))
    (hsubst_c : ∀ (u kv' : ℤ) (idxT x : SymTerm), noMathOps idxT = true → hasCallTerm idxT = false →
      (∃ z, exactVal (envAt env 0 u kv') M₀ idxT = some (.int z)) →
      noMathOps x = true → substTidSafe x = true →
      (∀ u' : ℤ, exactVal (envAt env2 0 u' kv') M₀ x = exactVal (envAt env 0 u' kv') M₀ x) →
      exactVal (envAt env2 0 u kv') M₀ (substTid idxT x) = exactVal (envAt env 0 u kv') M₀ (substTid idxT x))
    (u kv' : ℤ) :
    exactVal (envAt env2 0 u kv') M₀ sp.maxTerm = exactVal (envAt env 0 u kv') M₀ sp.maxTerm := by
  induction sp with
  | leaf mask part idxT? lt mt =>
    cases idxT? with
    | none => obtain ⟨hp, -, rfl, -⟩ := hcv; exact hbase_c u kv' part hp
    | some idxT =>
      obtain ⟨hp, hnm, hnc, rfl, -, htot⟩ := hcv
      have ⟨hbn, hbs⟩ := baseLeaf_nm_safe part hp
      exact hsubst_c u kv' idxT (baseLeaf part) hnm hnc (htot u kv') hbn hbs (fun u' => hbase_c u' kv' part hp)
  | node l r ihl ihr =>
    exact exactVal_congr_noMath_app2 (.fbin .max fMod .f32) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (ihl hcv.1) (ihr hcv.2)

private theorem LeafSpec.congr_sum {env2 env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {sp : LeafSpec} (hcv : sp.CongrValid env M₀)
    (hbase_c : ∀ (u kv' : ℤ) (p : Nat), p < 4 →
      exactVal (envAt env2 0 u kv') M₀ (baseLeaf p) = exactVal (envAt env 0 u kv') M₀ (baseLeaf p))
    (hms_c : ∀ u kv', exactVal (envAt env2 0 u kv') M₀ Numerics.t_280 = exactVal (envAt env 0 u kv') M₀ Numerics.t_280)
    (hsubst_c : ∀ (u kv' : ℤ) (idxT x : SymTerm), noMathOps idxT = true → hasCallTerm idxT = false →
      (∃ z, exactVal (envAt env 0 u kv') M₀ idxT = some (.int z)) →
      noMathOps x = true → substTidSafe x = true →
      (∀ u' : ℤ, exactVal (envAt env2 0 u' kv') M₀ x = exactVal (envAt env 0 u' kv') M₀ x) →
      exactVal (envAt env2 0 u kv') M₀ (substTid idxT x) = exactVal (envAt env 0 u kv') M₀ (substTid idxT x))
    (u kv' : ℤ) :
    exactVal (envAt env2 0 u kv') M₀ sp.sumTerm = exactVal (envAt env 0 u kv') M₀ sp.sumTerm := by
  induction sp with
  | leaf mask part idxT? lt mt =>
    cases idxT? with
    | none =>
      obtain ⟨hp, -, rfl, rfl⟩ := hcv
      exact exactVal_congr_ex2_sub (hbase_c u kv' part hp) (hms_c u kv')
    | some idxT =>
      obtain ⟨hp, hnm, hnc, rfl, rfl, htot⟩ := hcv
      have ⟨hbn, hbs⟩ := baseLeaf_nm_safe part hp
      exact exactVal_congr_ex2_sub
        (hsubst_c u kv' idxT (baseLeaf part) hnm hnc (htot u kv') hbn hbs (fun u' => hbase_c u' kv' part hp))
        (hsubst_c u kv' idxT Numerics.t_280 hnm hnc (htot u kv') t_msafe_nm_safe.1 t_msafe_nm_safe.2 (fun u' => hms_c u' kv'))
  | node l r ihl ihr =>
    exact exactVal_congr_noMath_app2 (.fbin .add fMod .f32) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (ihl hcv.1) (ihr hcv.2)

private theorem logsumexp_shifted_eq {N : Nat} (f : Fin N → WithBot ℝ)
    (keep : Finset (Fin N)) (hkeep : keep = Finset.univ.filter (fun s => f s ≠ ⊥))
    (hne : keep.Nonempty) (m : ℝ) :
    let S : ℝ := ∑ s ∈ keep, Real.exp (WithBot.unbotD 0 (f s) - m)
    0 < S ∧
    Real.log S + m = Real.log (∑ s ∈ keep, Real.exp (WithBot.unbotD 0 (f s))) ∧
    ∀ s : Fin N, f s ≠ ⊥ →
      Real.exp (WithBot.unbotD 0 (f s) - (Real.log S + m)) =
        Real.exp (WithBot.unbotD 0 (f s)) / ∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (f j)) := by
  intro S
  have hsum_pos : 0 < ∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (f j)) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) hne
  have hS_eq : S = (∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (f j))) * Real.exp (-m) := by
    simp only [S, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_eq_add_neg, Real.exp_add]
  have hS_pos : 0 < S := by rw [hS_eq]; exact mul_pos hsum_pos (Real.exp_pos _)
  have hlog : Real.log S + m = Real.log (∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (f j))) := by
    rw [hS_eq, Real.log_mul (ne_of_gt hsum_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp]; ring
  refine ⟨hS_pos, hlog, fun s _ => ?_⟩
  rw [hlog, Real.exp_sub, Real.exp_log hsum_pos]

private noncomputable def softmaxWeight {sz : Sizes} (i : (memSpec (𝕜 := ℝ)).In sz) (hB : sz.B = 1) (hH : sz.H = 1)
    (r : Fin sz.Lq) (s : Fin sz.Nsplit) : ℝ :=
  let keep : Finset (Fin sz.Nsplit) := Finset.univ.filter (fun j => i.softmax_lseaccum j ⟨0, by omega⟩ ⟨0, by omega⟩ r ≠ ⊥)
  if i.softmax_lseaccum s ⟨0, by omega⟩ ⟨0, by omega⟩ r = ⊥ then 0
  else Real.exp (WithBot.unbotD 0 (i.softmax_lseaccum s ⟨0, by omega⟩ ⟨0, by omega⟩ r)) /
       ∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (i.softmax_lseaccum j ⟨0, by omega⟩ ⟨0, by omega⟩ r))

private theorem softmaxWeight_eq_spec {sz : Sizes} (i : (memSpec (𝕜 := ℝ)).In sz) (hB : sz.B = 1) (hH : sz.H = 1)
    (r : Fin sz.Lq) (s : Fin sz.Nsplit) :
    let lse_s : Tensor (WithBot ℝ) [sz.B, sz.H, sz.Lq, sz.Nsplit] := fun b h q j => i.softmax_lseaccum j b h q
    softmaxWeight i hB hH r s = (Tensor.softmax lse_s) ⟨0, by omega⟩ ⟨0, by omega⟩ r s := by
  intro lse_s
  dsimp only [softmaxWeight, Tensor.softmax, Tensor.sum, Tensor.Rows.mapRows, Tensor.Rows.mapRowsWith,
    Tensor.Rows.reduceRows, Tensor.Logit.toBot, id_eq, Tensor.memo, Tensor.memoBox, Tensor.Memo.get,
    GetElem.getElem, Spec.exp, lse_s]
  have hden : (∑ j : Fin sz.Nsplit, if i.softmax_lseaccum j ⟨0, by omega⟩ ⟨0, by omega⟩ r = ⊥ then (0 : ℝ)
      else Real.exp (WithBot.unbotD 0 (i.softmax_lseaccum j ⟨0, by omega⟩ ⟨0, by omega⟩ r))) =
      ∑ j ∈ Finset.univ.filter (fun j => i.softmax_lseaccum j ⟨0, by omega⟩ ⟨0, by omega⟩ r ≠ ⊥),
        Real.exp (WithBot.unbotD 0 (i.softmax_lseaccum j ⟨0, by omega⟩ ⟨0, by omega⟩ r)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : i.softmax_lseaccum j ⟨0, by omega⟩ ⟨0, by omega⟩ r = ⊥ <;> simp [hj]
  by_cases hs : i.softmax_lseaccum s ⟨0, by omega⟩ ⟨0, by omega⟩ r = ⊥
  · simp [hs, hden]
  · simp [hs, hden]

private theorem extReal_sup_cases {α : Type} (s : Finset α) (g : α → ExtReal ℝ)
    (hfin : ∀ a ∈ s, g a = ⊥ ∨ ∃ x : ℝ, g a = (x : ExtReal ℝ)) :
    (s.sup g = ⊥ ∧ ∀ a ∈ s, g a = ⊥) ∨ (∃ m : ℝ, s.sup g = (m : ExtReal ℝ)) := by
  classical
  induction s using Finset.induction with
  | empty => exact Or.inl ⟨rfl, fun _ h => by cases h⟩
  | @insert a s ha ih =>
    have hfa := hfin a (Finset.mem_insert_self a s)
    have ih' := ih (fun b hb => hfin b (Finset.mem_insert_of_mem hb))
    rw [Finset.sup_insert]
    rcases hfa with hbot | ⟨xa, hxa⟩
    · rw [hbot, bot_sup_eq]
      rcases ih' with ⟨hsb, hall⟩ | ⟨m, hm⟩
      · exact Or.inl ⟨hsb, fun b hb => by rcases Finset.mem_insert.mp hb with rfl | hb'; exact hbot; exact hall b hb'⟩
      · exact Or.inr ⟨m, hm⟩
    · rw [hxa]
      rcases ih' with ⟨hsb, _⟩ | ⟨m, hm⟩
      · rw [hsb, sup_bot_eq]; exact Or.inr ⟨xa, rfl⟩
      · rw [hm]; exact Or.inr ⟨max xa m, by simp [WithTop.coe_max, WithBot.coe_max]⟩

set_option maxHeartbeats 8000000 in
private theorem eval_lse_and_scale
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : (memSpec (𝕜 := ℝ)).In sz}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t tv : Nat} {kv : ℤ}
    (cf : CoreFacts L sz) (hsafe : Structural.SafeCombineAll L M₀ sz)
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (hM : MemIntFits M₀)
    (hspec : (memSpec (𝕜 := ℝ)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀)
    (hcuts : Structural.summary.CutValSatisfies L M₀ cuts)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (htv : tv < 128)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀) :
    have hr : 4 * cid.x + tv / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    let r : Fin sz.Lq := ⟨4 * cid.x + tv / 32, hr⟩
    let keep : Finset (Fin sz.Nsplit) := Finset.univ.filter (fun j => i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r ≠ ⊥)
    let f (j : Fin sz.Nsplit) : WithBot ℝ := i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r
    (exactVal (envAt env 0 (tv : ℤ) kv) M₀ Numerics.t_313 =
      if keep.Nonempty then some (.num .fp32 ((Real.log (∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (f j))) : ℝ) : ExtReal ℝ))
      else some (.int 2139095040))
    ∧ (∀ hsp : 0 + tv % 32 < sz.Nsplit,
      exactVal (envAt env 0 (tv : ℤ) kv) M₀ Numerics.t_314 =
        some (.num .fp32 ((softmaxWeight i cf.hB cf.hH r ⟨0 + tv % 32, hsp⟩ : ℝ) : ExtReal ℝ)))
    ∧ (∀ hsp : 32 + tv % 32 < sz.Nsplit,
      exactVal (envAt env 0 (tv : ℤ) kv) M₀ Numerics.t_315 =
        some (.num .fp32 ((softmaxWeight i cf.hB cf.hH r ⟨32 + tv % 32, hsp⟩ : ℝ) : ExtReal ℝ)))
    ∧ (∀ hsp : 64 + tv % 32 < sz.Nsplit,
      exactVal (envAt env 0 (tv : ℤ) kv) M₀ Numerics.t_316 =
        some (.num .fp32 ((softmaxWeight i cf.hB cf.hH r ⟨64 + tv % 32, hsp⟩ : ℝ) : ExtReal ℝ)))
    ∧ (∀ hsp : 96 + tv % 32 < sz.Nsplit,
      exactVal (envAt env 0 (tv : ℤ) kv) M₀ Numerics.t_317 =
        some (.num .fp32 ((softmaxWeight i cf.hB cf.hH r ⟨96 + tv % 32, hsp⟩ : ℝ) : ExtReal ℝ))) := by
  intro hr r keep f
  have hvalid : mainLeafSpec.Valid env M₀ kv := by
    have hnm_t_117 : noMathOps Numerics.t_117 = true := by decide
    have hnm_t_122 : noMathOps Numerics.t_122 = true := by decide
    have hnm_t_127 : noMathOps Numerics.t_127 = true := by
      simp only [Numerics.t_127, noMathOps, hnm_t_122, Bool.and_self]
    have hnm_t_132 : noMathOps Numerics.t_132 = true := by decide
    have hnm_t_138 : noMathOps Numerics.t_138 = true := by
      simp only [Numerics.t_138, Numerics.t_137, noMathOps, hnm_t_132, Bool.and_self]
    have hnm_t_143 : noMathOps Numerics.t_143 = true := by
      simp only [Numerics.t_143, Numerics.t_137, noMathOps, hnm_t_132, Bool.and_self]
    have hnm_t_148 : noMathOps Numerics.t_148 = true := by
      simp only [Numerics.t_148, noMathOps, hnm_t_143, Bool.and_self]
    have hnm_t_153 : noMathOps Numerics.t_153 = true := by decide
    have hnm_t_159 : noMathOps Numerics.t_159 = true := by
      simp only [Numerics.t_159, Numerics.t_158, noMathOps, hnm_t_153, Bool.and_self]
    have hnm_t_164 : noMathOps Numerics.t_164 = true := by
      simp only [Numerics.t_164, Numerics.t_158, noMathOps, hnm_t_153, Bool.and_self]
    have hnm_t_169 : noMathOps Numerics.t_169 = true := by
      simp only [Numerics.t_169, noMathOps, hnm_t_164, Bool.and_self]
    have hnm_t_174 : noMathOps Numerics.t_174 = true := by
      simp only [Numerics.t_174, Numerics.t_158, noMathOps, hnm_t_153, Bool.and_self]
    have hnm_t_180 : noMathOps Numerics.t_180 = true := by
      simp only [Numerics.t_180, Numerics.t_179, noMathOps, hnm_t_174, Bool.and_self]
    have hnm_t_185 : noMathOps Numerics.t_185 = true := by
      simp only [Numerics.t_185, Numerics.t_179, noMathOps, hnm_t_174, Bool.and_self]
    have hnm_t_190 : noMathOps Numerics.t_190 = true := by
      simp only [Numerics.t_190, noMathOps, hnm_t_185, Bool.and_self]
    have hnm_t_195 : noMathOps Numerics.t_195 = true := by decide
    have hnm_t_201 : noMathOps Numerics.t_201 = true := by
      simp only [Numerics.t_201, Numerics.t_200, noMathOps, hnm_t_195, Bool.and_self]
    have hnm_t_206 : noMathOps Numerics.t_206 = true := by
      simp only [Numerics.t_206, Numerics.t_200, noMathOps, hnm_t_195, Bool.and_self]
    have hnm_t_211 : noMathOps Numerics.t_211 = true := by
      simp only [Numerics.t_211, noMathOps, hnm_t_206, Bool.and_self]
    have hnm_t_216 : noMathOps Numerics.t_216 = true := by
      simp only [Numerics.t_216, Numerics.t_200, noMathOps, hnm_t_195, Bool.and_self]
    have hnm_t_222 : noMathOps Numerics.t_222 = true := by
      simp only [Numerics.t_222, Numerics.t_221, noMathOps, hnm_t_216, Bool.and_self]
    have hnm_t_227 : noMathOps Numerics.t_227 = true := by
      simp only [Numerics.t_227, Numerics.t_221, noMathOps, hnm_t_216, Bool.and_self]
    have hnm_t_232 : noMathOps Numerics.t_232 = true := by
      simp only [Numerics.t_232, noMathOps, hnm_t_227, Bool.and_self]
    have hnm_t_237 : noMathOps Numerics.t_237 = true := by
      simp only [Numerics.t_237, Numerics.t_200, noMathOps, hnm_t_195, Bool.and_self]
    have hnm_t_243 : noMathOps Numerics.t_243 = true := by
      simp only [Numerics.t_243, Numerics.t_242, noMathOps, hnm_t_237, Bool.and_self]
    have hnm_t_248 : noMathOps Numerics.t_248 = true := by
      simp only [Numerics.t_248, Numerics.t_242, noMathOps, hnm_t_237, Bool.and_self]
    have hnm_t_253 : noMathOps Numerics.t_253 = true := by
      simp only [Numerics.t_253, noMathOps, hnm_t_248, Bool.and_self]
    have hnm_t_258 : noMathOps Numerics.t_258 = true := by
      simp only [Numerics.t_258, Numerics.t_242, noMathOps, hnm_t_237, Bool.and_self]
    have hnm_t_264 : noMathOps Numerics.t_264 = true := by
      simp only [Numerics.t_264, Numerics.t_263, noMathOps, hnm_t_258, Bool.and_self]
    have hnm_t_269 : noMathOps Numerics.t_269 = true := by
      simp only [Numerics.t_269, Numerics.t_263, noMathOps, hnm_t_258, Bool.and_self]
    have hnm_t_274 : noMathOps Numerics.t_274 = true := by
      simp only [Numerics.t_274, noMathOps, hnm_t_269, Bool.and_self]
    have hchk_t_117 : ((List.range 128).all fun u0 =>
        evalPureIntOver (fun v => if v == .tid then some (u0 : ℤ) else none) (fun _ => none) Numerics.t_117 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 16) : Nat) : ℤ))) = true := by decide
    have hev_t_117 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_117 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 16) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun v z hv' => by split_ifs at hv' with h1; cases hv'; rw [beq_iff_eq.mp h1]; simp [envAt])
        (fun _ _ h => by cases h) (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_117 u (List.mem_range.mpr hu)))
    have hchk_t_122 : ((List.range 128).all fun u0 =>
        evalPureIntOver (fun v => if v == .tid then some (u0 : ℤ) else none) (fun _ => none) Numerics.t_122 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 8) : Nat) : ℤ))) = true := by decide
    have hev_t_122 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_122 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 8) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun v z hv' => by split_ifs at hv' with h1; cases hv'; rw [beq_iff_eq.mp h1]; simp [envAt])
        (fun _ _ h => by cases h) (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_122 u (List.mem_range.mpr hu)))
    have hchk_t_127 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_122 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 8) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_127 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 24) : Nat) : ℤ))) = true := by decide
    have hev_t_127 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_127 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 24) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_122 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_127 u (List.mem_range.mpr hu)))
    have hchk_t_132 : ((List.range 128).all fun u0 =>
        evalPureIntOver (fun v => if v == .tid then some (u0 : ℤ) else none) (fun _ => none) Numerics.t_132 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 4) : Nat) : ℤ))) = true := by decide
    have hev_t_132 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_132 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 4) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun v z hv' => by split_ifs at hv' with h1; cases hv'; rw [beq_iff_eq.mp h1]; simp [envAt])
        (fun _ _ h => by cases h) (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_132 u (List.mem_range.mpr hu)))
    have hchk_t_138 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_132 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 4) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_138 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 20) : Nat) : ℤ))) = true := by decide
    have hev_t_138 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_138 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 20) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_132 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_138 u (List.mem_range.mpr hu)))
    have hchk_t_143 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_132 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 4) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_143 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 12) : Nat) : ℤ))) = true := by decide
    have hev_t_143 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_143 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 12) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_132 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_143 u (List.mem_range.mpr hu)))
    have hchk_t_148 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_143 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 12) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_148 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 28) : Nat) : ℤ))) = true := by decide
    have hev_t_148 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_148 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 28) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_143 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_148 u (List.mem_range.mpr hu)))
    have hchk_t_153 : ((List.range 128).all fun u0 =>
        evalPureIntOver (fun v => if v == .tid then some (u0 : ℤ) else none) (fun _ => none) Numerics.t_153 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 2) : Nat) : ℤ))) = true := by decide
    have hev_t_153 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_153 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 2) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun v z hv' => by split_ifs at hv' with h1; cases hv'; rw [beq_iff_eq.mp h1]; simp [envAt])
        (fun _ _ h => by cases h) (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_153 u (List.mem_range.mpr hu)))
    have hchk_t_159 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_153 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 2) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_159 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 18) : Nat) : ℤ))) = true := by decide
    have hev_t_159 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_159 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 18) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_153 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_159 u (List.mem_range.mpr hu)))
    have hchk_t_164 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_153 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 2) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_164 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 10) : Nat) : ℤ))) = true := by decide
    have hev_t_164 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_164 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 10) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_153 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_164 u (List.mem_range.mpr hu)))
    have hchk_t_169 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_164 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 10) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_169 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 26) : Nat) : ℤ))) = true := by decide
    have hev_t_169 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_169 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 26) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_164 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_169 u (List.mem_range.mpr hu)))
    have hchk_t_174 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_153 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 2) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_174 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 6) : Nat) : ℤ))) = true := by decide
    have hev_t_174 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_174 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 6) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_153 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_174 u (List.mem_range.mpr hu)))
    have hchk_t_180 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_174 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 6) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_180 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 22) : Nat) : ℤ))) = true := by decide
    have hev_t_180 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_180 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 22) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_174 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_180 u (List.mem_range.mpr hu)))
    have hchk_t_185 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_174 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 6) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_185 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 14) : Nat) : ℤ))) = true := by decide
    have hev_t_185 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_185 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 14) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_174 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_185 u (List.mem_range.mpr hu)))
    have hchk_t_190 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_185 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 14) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_190 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 30) : Nat) : ℤ))) = true := by decide
    have hev_t_190 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_190 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 30) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_185 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_190 u (List.mem_range.mpr hu)))
    have hchk_t_195 : ((List.range 128).all fun u0 =>
        evalPureIntOver (fun v => if v == .tid then some (u0 : ℤ) else none) (fun _ => none) Numerics.t_195 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 1) : Nat) : ℤ))) = true := by decide
    have hev_t_195 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_195 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 1) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun v z hv' => by split_ifs at hv' with h1; cases hv'; rw [beq_iff_eq.mp h1]; simp [envAt])
        (fun _ _ h => by cases h) (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_195 u (List.mem_range.mpr hu)))
    have hchk_t_201 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_195 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 1) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_201 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 17) : Nat) : ℤ))) = true := by decide
    have hev_t_201 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_201 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 17) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_195 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_201 u (List.mem_range.mpr hu)))
    have hchk_t_206 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_195 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 1) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_206 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 9) : Nat) : ℤ))) = true := by decide
    have hev_t_206 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_206 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 9) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_195 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_206 u (List.mem_range.mpr hu)))
    have hchk_t_211 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_206 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 9) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_211 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 25) : Nat) : ℤ))) = true := by decide
    have hev_t_211 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_211 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 25) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_206 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_211 u (List.mem_range.mpr hu)))
    have hchk_t_216 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_195 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 1) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_216 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 5) : Nat) : ℤ))) = true := by decide
    have hev_t_216 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_216 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 5) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_195 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_216 u (List.mem_range.mpr hu)))
    have hchk_t_222 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_216 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 5) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_222 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 21) : Nat) : ℤ))) = true := by decide
    have hev_t_222 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_222 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 21) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_216 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_222 u (List.mem_range.mpr hu)))
    have hchk_t_227 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_216 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 5) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_227 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 13) : Nat) : ℤ))) = true := by decide
    have hev_t_227 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_227 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 13) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_216 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_227 u (List.mem_range.mpr hu)))
    have hchk_t_232 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_227 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 13) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_232 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 29) : Nat) : ℤ))) = true := by decide
    have hev_t_232 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_232 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 29) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_227 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_232 u (List.mem_range.mpr hu)))
    have hchk_t_237 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_195 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 1) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_237 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 3) : Nat) : ℤ))) = true := by decide
    have hev_t_237 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_237 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 3) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_195 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_237 u (List.mem_range.mpr hu)))
    have hchk_t_243 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_237 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 3) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_243 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 19) : Nat) : ℤ))) = true := by decide
    have hev_t_243 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_243 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 19) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_237 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_243 u (List.mem_range.mpr hu)))
    have hchk_t_248 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_237 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 3) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_248 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 11) : Nat) : ℤ))) = true := by decide
    have hev_t_248 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_248 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 11) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_237 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_248 u (List.mem_range.mpr hu)))
    have hchk_t_253 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_248 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 11) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_253 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 27) : Nat) : ℤ))) = true := by decide
    have hev_t_253 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_253 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 27) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_248 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_253 u (List.mem_range.mpr hu)))
    have hchk_t_258 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_237 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 3) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_258 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 7) : Nat) : ℤ))) = true := by decide
    have hev_t_258 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_258 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 7) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_237 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_258 u (List.mem_range.mpr hu)))
    have hchk_t_264 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_258 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 7) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_264 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 23) : Nat) : ℤ))) = true := by decide
    have hev_t_264 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_264 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 23) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_258 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_264 u (List.mem_range.mpr hu)))
    have hchk_t_269 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_258 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 7) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_269 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 15) : Nat) : ℤ))) = true := by decide
    have hev_t_269 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_269 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 15) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_258 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_269 u (List.mem_range.mpr hu)))
    have hchk_t_274 : ((List.range 128).all fun u0 =>
        let ov (x : SymTerm) : Option ℤ := if symEq x Numerics.t_269 then some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 15) : Nat) : ℤ)) else none
        evalPureIntOver (fun _ => none) ov Numerics.t_274 ==
          some (((32 * (u0 / 32) + ((u0 % 32) ^^^ 31) : Nat) : ℤ))) = true := by decide
    have hev_t_274 : ∀ (u : Nat) (hu : u < 128),
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_274 = some (.int (((32 * (u / 32) + ((u % 32) ^^^ 31) : Nat) : ℤ))) :=
      fun u hu => exactVal_of_evalPureIntOver (env := envAt env 0 (u : ℤ) kv) (M₀ := M₀)
        (fun _ _ h => by cases h)
        (fun x z hx => by split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hev_t_269 u hu)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_t_274 u (List.mem_range.mpr hu)))
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨by decide, by decide, rfl, rfl, rfl⟩, ⟨by decide, by decide, rfl, rfl, rfl⟩⟩, ⟨by decide, by decide, rfl, rfl, rfl⟩⟩, ⟨by decide, by decide, rfl, rfl, rfl⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_117, rfl, rfl, hev_t_117⟩, ⟨by decide, by decide, hnm_t_117, rfl, rfl, hev_t_117⟩⟩, ⟨by decide, by decide, hnm_t_117, rfl, rfl, hev_t_117⟩⟩, ⟨by decide, by decide, hnm_t_117, rfl, rfl, hev_t_117⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, by decide, hnm_t_122, rfl, rfl, hev_t_122⟩, ⟨by decide, by decide, hnm_t_122, rfl, rfl, hev_t_122⟩⟩, ⟨by decide, by decide, hnm_t_122, rfl, rfl, hev_t_122⟩⟩, ⟨by decide, by decide, hnm_t_122, rfl, rfl, hev_t_122⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_127, rfl, rfl, hev_t_127⟩, ⟨by decide, by decide, hnm_t_127, rfl, rfl, hev_t_127⟩⟩, ⟨by decide, by decide, hnm_t_127, rfl, rfl, hev_t_127⟩⟩, ⟨by decide, by decide, hnm_t_127, rfl, rfl, hev_t_127⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨by decide, by decide, hnm_t_132, rfl, rfl, hev_t_132⟩, ⟨by decide, by decide, hnm_t_132, rfl, rfl, hev_t_132⟩⟩, ⟨by decide, by decide, hnm_t_132, rfl, rfl, hev_t_132⟩⟩, ⟨by decide, by decide, hnm_t_132, rfl, rfl, hev_t_132⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_138, rfl, rfl, hev_t_138⟩, ⟨by decide, by decide, hnm_t_138, rfl, rfl, hev_t_138⟩⟩, ⟨by decide, by decide, hnm_t_138, rfl, rfl, hev_t_138⟩⟩, ⟨by decide, by decide, hnm_t_138, rfl, rfl, hev_t_138⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, by decide, hnm_t_143, rfl, rfl, hev_t_143⟩, ⟨by decide, by decide, hnm_t_143, rfl, rfl, hev_t_143⟩⟩, ⟨by decide, by decide, hnm_t_143, rfl, rfl, hev_t_143⟩⟩, ⟨by decide, by decide, hnm_t_143, rfl, rfl, hev_t_143⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_148, rfl, rfl, hev_t_148⟩, ⟨by decide, by decide, hnm_t_148, rfl, rfl, hev_t_148⟩⟩, ⟨by decide, by decide, hnm_t_148, rfl, rfl, hev_t_148⟩⟩, ⟨by decide, by decide, hnm_t_148, rfl, rfl, hev_t_148⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨by decide, by decide, hnm_t_153, rfl, rfl, hev_t_153⟩, ⟨by decide, by decide, hnm_t_153, rfl, rfl, hev_t_153⟩⟩, ⟨by decide, by decide, hnm_t_153, rfl, rfl, hev_t_153⟩⟩, ⟨by decide, by decide, hnm_t_153, rfl, rfl, hev_t_153⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_159, rfl, rfl, hev_t_159⟩, ⟨by decide, by decide, hnm_t_159, rfl, rfl, hev_t_159⟩⟩, ⟨by decide, by decide, hnm_t_159, rfl, rfl, hev_t_159⟩⟩, ⟨by decide, by decide, hnm_t_159, rfl, rfl, hev_t_159⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, by decide, hnm_t_164, rfl, rfl, hev_t_164⟩, ⟨by decide, by decide, hnm_t_164, rfl, rfl, hev_t_164⟩⟩, ⟨by decide, by decide, hnm_t_164, rfl, rfl, hev_t_164⟩⟩, ⟨by decide, by decide, hnm_t_164, rfl, rfl, hev_t_164⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_169, rfl, rfl, hev_t_169⟩, ⟨by decide, by decide, hnm_t_169, rfl, rfl, hev_t_169⟩⟩, ⟨by decide, by decide, hnm_t_169, rfl, rfl, hev_t_169⟩⟩, ⟨by decide, by decide, hnm_t_169, rfl, rfl, hev_t_169⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨by decide, by decide, hnm_t_174, rfl, rfl, hev_t_174⟩, ⟨by decide, by decide, hnm_t_174, rfl, rfl, hev_t_174⟩⟩, ⟨by decide, by decide, hnm_t_174, rfl, rfl, hev_t_174⟩⟩, ⟨by decide, by decide, hnm_t_174, rfl, rfl, hev_t_174⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_180, rfl, rfl, hev_t_180⟩, ⟨by decide, by decide, hnm_t_180, rfl, rfl, hev_t_180⟩⟩, ⟨by decide, by decide, hnm_t_180, rfl, rfl, hev_t_180⟩⟩, ⟨by decide, by decide, hnm_t_180, rfl, rfl, hev_t_180⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, by decide, hnm_t_185, rfl, rfl, hev_t_185⟩, ⟨by decide, by decide, hnm_t_185, rfl, rfl, hev_t_185⟩⟩, ⟨by decide, by decide, hnm_t_185, rfl, rfl, hev_t_185⟩⟩, ⟨by decide, by decide, hnm_t_185, rfl, rfl, hev_t_185⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_190, rfl, rfl, hev_t_190⟩, ⟨by decide, by decide, hnm_t_190, rfl, rfl, hev_t_190⟩⟩, ⟨by decide, by decide, hnm_t_190, rfl, rfl, hev_t_190⟩⟩, ⟨by decide, by decide, hnm_t_190, rfl, rfl, hev_t_190⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨by decide, by decide, hnm_t_195, rfl, rfl, hev_t_195⟩, ⟨by decide, by decide, hnm_t_195, rfl, rfl, hev_t_195⟩⟩, ⟨by decide, by decide, hnm_t_195, rfl, rfl, hev_t_195⟩⟩, ⟨by decide, by decide, hnm_t_195, rfl, rfl, hev_t_195⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_201, rfl, rfl, hev_t_201⟩, ⟨by decide, by decide, hnm_t_201, rfl, rfl, hev_t_201⟩⟩, ⟨by decide, by decide, hnm_t_201, rfl, rfl, hev_t_201⟩⟩, ⟨by decide, by decide, hnm_t_201, rfl, rfl, hev_t_201⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, by decide, hnm_t_206, rfl, rfl, hev_t_206⟩, ⟨by decide, by decide, hnm_t_206, rfl, rfl, hev_t_206⟩⟩, ⟨by decide, by decide, hnm_t_206, rfl, rfl, hev_t_206⟩⟩, ⟨by decide, by decide, hnm_t_206, rfl, rfl, hev_t_206⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_211, rfl, rfl, hev_t_211⟩, ⟨by decide, by decide, hnm_t_211, rfl, rfl, hev_t_211⟩⟩, ⟨by decide, by decide, hnm_t_211, rfl, rfl, hev_t_211⟩⟩, ⟨by decide, by decide, hnm_t_211, rfl, rfl, hev_t_211⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨by decide, by decide, hnm_t_216, rfl, rfl, hev_t_216⟩, ⟨by decide, by decide, hnm_t_216, rfl, rfl, hev_t_216⟩⟩, ⟨by decide, by decide, hnm_t_216, rfl, rfl, hev_t_216⟩⟩, ⟨by decide, by decide, hnm_t_216, rfl, rfl, hev_t_216⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_222, rfl, rfl, hev_t_222⟩, ⟨by decide, by decide, hnm_t_222, rfl, rfl, hev_t_222⟩⟩, ⟨by decide, by decide, hnm_t_222, rfl, rfl, hev_t_222⟩⟩, ⟨by decide, by decide, hnm_t_222, rfl, rfl, hev_t_222⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, by decide, hnm_t_227, rfl, rfl, hev_t_227⟩, ⟨by decide, by decide, hnm_t_227, rfl, rfl, hev_t_227⟩⟩, ⟨by decide, by decide, hnm_t_227, rfl, rfl, hev_t_227⟩⟩, ⟨by decide, by decide, hnm_t_227, rfl, rfl, hev_t_227⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_232, rfl, rfl, hev_t_232⟩, ⟨by decide, by decide, hnm_t_232, rfl, rfl, hev_t_232⟩⟩, ⟨by decide, by decide, hnm_t_232, rfl, rfl, hev_t_232⟩⟩, ⟨by decide, by decide, hnm_t_232, rfl, rfl, hev_t_232⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨by decide, by decide, hnm_t_237, rfl, rfl, hev_t_237⟩, ⟨by decide, by decide, hnm_t_237, rfl, rfl, hev_t_237⟩⟩, ⟨by decide, by decide, hnm_t_237, rfl, rfl, hev_t_237⟩⟩, ⟨by decide, by decide, hnm_t_237, rfl, rfl, hev_t_237⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_243, rfl, rfl, hev_t_243⟩, ⟨by decide, by decide, hnm_t_243, rfl, rfl, hev_t_243⟩⟩, ⟨by decide, by decide, hnm_t_243, rfl, rfl, hev_t_243⟩⟩, ⟨by decide, by decide, hnm_t_243, rfl, rfl, hev_t_243⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, by decide, hnm_t_248, rfl, rfl, hev_t_248⟩, ⟨by decide, by decide, hnm_t_248, rfl, rfl, hev_t_248⟩⟩, ⟨by decide, by decide, hnm_t_248, rfl, rfl, hev_t_248⟩⟩, ⟨by decide, by decide, hnm_t_248, rfl, rfl, hev_t_248⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_253, rfl, rfl, hev_t_253⟩, ⟨by decide, by decide, hnm_t_253, rfl, rfl, hev_t_253⟩⟩, ⟨by decide, by decide, hnm_t_253, rfl, rfl, hev_t_253⟩⟩, ⟨by decide, by decide, hnm_t_253, rfl, rfl, hev_t_253⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨by decide, by decide, hnm_t_258, rfl, rfl, hev_t_258⟩, ⟨by decide, by decide, hnm_t_258, rfl, rfl, hev_t_258⟩⟩, ⟨by decide, by decide, hnm_t_258, rfl, rfl, hev_t_258⟩⟩, ⟨by decide, by decide, hnm_t_258, rfl, rfl, hev_t_258⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_264, rfl, rfl, hev_t_264⟩, ⟨by decide, by decide, hnm_t_264, rfl, rfl, hev_t_264⟩⟩, ⟨by decide, by decide, hnm_t_264, rfl, rfl, hev_t_264⟩⟩, ⟨by decide, by decide, hnm_t_264, rfl, rfl, hev_t_264⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, by decide, hnm_t_269, rfl, rfl, hev_t_269⟩, ⟨by decide, by decide, hnm_t_269, rfl, rfl, hev_t_269⟩⟩, ⟨by decide, by decide, hnm_t_269, rfl, rfl, hev_t_269⟩⟩, ⟨by decide, by decide, hnm_t_269, rfl, rfl, hev_t_269⟩⟩, ⟨⟨⟨⟨by decide, by decide, hnm_t_274, rfl, rfl, hev_t_274⟩, ⟨by decide, by decide, hnm_t_274, rfl, rfl, hev_t_274⟩⟩, ⟨by decide, by decide, hnm_t_274, rfl, rfl, hev_t_274⟩⟩, ⟨by decide, by decide, hnm_t_274, rfl, rfl, hev_t_274⟩⟩⟩⟩⟩⟩⟩
  let g (sIdx : Nat) : ExtReal ℝ := toExt (rowLse i cf.hB cf.hH r sIdx)
  have hleaf : ∀ (u : Nat) (hu : u < 128), u / 32 = tv / 32 →
      ∀ (p : Nat), p < 4 →
        ∃ v : Val ℝ, exactVal (envAt env 0 (u : ℤ) kv) M₀ (baseLeaf p) = some v ∧
          FP.ofVal .fp32 v = some (g (p * 32 + u % 32)) := by
    intro u hu hdiv p hp
    obtain ⟨v, hv, hfp⟩ := eval_baseLeaf cf hsafe hL hM hspec hpre hcuts hcx hcy hcz hu hp hbase hruns
    refine ⟨v, hv, ?_⟩; simpa [g, r, hdiv] using hfp
  have hmax_at : ∀ (u : Nat) (hu : u < 128), u / 32 = tv / 32 →
      ∃ v : Val ℝ, exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_279 = some v ∧
        FP.ofVal .fp32 v = some ((Finset.range 128).sup g) := by
    intro u hu hdiv
    obtain ⟨v, hv, hfp⟩ := mainLeafSpec.eval_max hu (fun u' hu' hdiv' p hp => hleaf u' hu' (hdiv'.trans hdiv) p hp) hvalid
    rw [mainLeafSpec_max] at hv
    rw [mainLeafSpec.maxVal_eq_sup, (mainLeafSpec_splits_finset (u % 32) (Nat.mod_lt u (by decide))).1] at hfp
    exact ⟨v, hv, hfp⟩
  have hg_cases : ∀ sIdx ∈ Finset.range 128, g sIdx = ⊥ ∨ ∃ x : ℝ, g sIdx = (x : ExtReal ℝ) := by
    intro sIdx _; dsimp only [g, rowLse]
    split_ifs with hlt
    · cases i.softmax_lseaccum ⟨sIdx, hlt⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r with
      | none => exact Or.inl rfl
      | some x => exact Or.inr ⟨x, rfl⟩
    · exact Or.inl rfl
  by_cases hne : keep.Nonempty
  · -- Case A: at least one split in `r` is finite!
    have hm_ex : ∃ m : ℝ, (Finset.range 128).sup g = (m : ExtReal ℝ) := by
      rcases extReal_sup_cases (Finset.range 128) g hg_cases with ⟨_, hall⟩ | ⟨m, hm⟩
      · exfalso
        obtain ⟨j, hj⟩ := hne
        simp only [keep, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hgj := hall j.val (Finset.mem_range.mpr (by have := cf.hNsplit; omega))
        simp only [g, rowLse, j.isLt, ↓reduceDIte] at hgj
        cases hfj : i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r with
        | none => exact hj hfj
        | some x => rw [hfj] at hgj; cases hgj
      · exact ⟨m, hm⟩
    obtain ⟨m, hm_eq⟩ := hm_ex
    have hms_at : ∀ (u : Nat) (hu : u < 128), u / 32 = tv / 32 →
        ∃ vm : Val ℝ, exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_280 = some vm ∧
          FP.ofVal .fp32 vm = some (m : ExtReal ℝ) := by
      intro u hu hdiv
      obtain ⟨vm, hvm, hfpm⟩ := hmax_at u hu hdiv
      rw [hm_eq] at hfpm
      have hcmp := exactVal_fsetp_f32 .eq false hvm (exactVal_const _ _ 4286578688) hfpm FP.ofVal_fp32_neginf
      simp only [Cmp.eval, decide_eq_true_eq, show ((m : ℝ) : ExtReal ℝ) ≠ ⊥ by simp, ↓reduceIte] at hcmp
      refine ⟨vm, ?_, hfpm⟩
      change exactVal _ M₀ (.app3 .selp _ (.const 0) Numerics.t_279) = _
      rw [exactVal_selp_false hcmp (by decide), hvm]
    let hfn (sIdx : Nat) : ℝ :=
      if hs : sIdx < sz.Nsplit then
        if f ⟨sIdx, hs⟩ = ⊥ then 0 else Real.exp (WithBot.unbotD 0 (f ⟨sIdx, hs⟩) - m)
      else 0
    have hstep : ∀ sIdx : Nat,
        (g sIdx = ⊥ ∧ hfn sIdx = 0) ∨ (∃ x : ℝ, g sIdx = (x : ExtReal ℝ) ∧ hfn sIdx = Real.exp (x - m)) := by
      intro sIdx
      dsimp only [g, rowLse, hfn]
      by_cases hs : sIdx < sz.Nsplit
      · simp only [hs, ↓reduceDIte]
        cases hfj : f ⟨sIdx, hs⟩ with
        | bot =>
          have hfj' : i.softmax_lseaccum ⟨sIdx, hs⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = ⊥ := hfj
          left; exact ⟨by rw [hfj']; rfl, by simp⟩
        | coe x =>
          have hfj' : i.softmax_lseaccum ⟨sIdx, hs⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = (x : WithBot ℝ) := hfj
          right; exact ⟨x, by rw [hfj']; rfl, by simp⟩
      · left; simp [hs]
    have hsum := mainLeafSpec.eval_sum htv (fun u' hu' hdiv' p hp => hleaf u' hu' hdiv' p hp) hms_at hstep hvalid
    rw [mainLeafSpec_sum, mainLeafSpec.sumVal_eq_sum hfn (tv % 32) (mainLeafSpec_splits_finset (tv % 32) (Nat.mod_lt tv (by decide))).2,
        (mainLeafSpec_splits_finset (tv % 32) (Nat.mod_lt tv (by decide))).1] at hsum
    have hS_sum : (∑ sIdx ∈ Finset.range 128, hfn sIdx) = ∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (f j) - m) := by
      have hsub : (∑ sIdx ∈ Finset.range 128, hfn sIdx) = ∑ sIdx ∈ Finset.range sz.Nsplit, hfn sIdx := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by have := cf.hNsplit; omega)) ?_
        intro sIdx _ hns
        simp only [Finset.mem_range, not_lt] at hns
        simp [hfn, show ¬ (sIdx < sz.Nsplit) by omega]
      rw [hsub, Finset.sum_filter, Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hlt := Finset.mem_range.mp hk
      simp only [hfn, hlt, ↓reduceDIte, f]
      by_cases hbot : i.softmax_lseaccum ⟨k, hlt⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = ⊥ <;> simp [hbot]
    rw [hS_sum] at hsum
    obtain ⟨hS_pos, hlog_eq, hscale_eq⟩ := logsumexp_shifted_eq f keep rfl hne m
    have hcmp0 := exactVal_fsetp_f32 .eq true hsum (exactVal_const _ _ 0) rfl FP.ofVal_fp32_int_zero
    simp only [Cmp.eval, decide_eq_true_eq, show (((∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (f j) - m) : ℝ) : ExtReal ℝ) ≠ ((0 : ℝ) : ExtReal ℝ)) by
      intro h; have := WithBot.coe_eq_coe.mp (WithTop.coe_eq_coe.mp h); linarith, ↓reduceIte] at hcmp0
    obtain ⟨vm_tv, hvm_tv, hfpm_tv⟩ := hms_at tv htv rfl
    have hffma := exactVal_ffma_lg2_ln2_f32 (m := fMod) (m' := exMod) rfl hS_pos hsum rfl hvm_tv hfpm_tv
    have ht_lse : exactVal (envAt env 0 (tv : ℤ) kv) M₀ Numerics.t_313 =
        some (.num .fp32 ((Real.log (∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (f j))) : ℝ) : ExtReal ℝ)) := by
      change exactVal _ M₀ (.app3 .selp _ (.const 2139095040) _) = _
      rw [exactVal_selp_false hcmp0 (by decide)]
      simpa [fp32Ln2, Spec.log, hlog_eq] using hffma
    refine ⟨by simp only [hne, ↓reduceIte]; exact ht_lse, ?_, ?_, ?_, ?_⟩
    · intro hsp
      obtain ⟨vp, hvp, hfpp⟩ := hleaf tv htv rfl 0 (by decide)
      have hrl_s : rowLse i cf.hB cf.hH r (0 * 32 + tv % 32) = f ⟨0 + tv % 32, hsp⟩ := by
        simp only [rowLse, f, hsp, ↓reduceDIte]
      rw [show g (0 * 32 + tv % 32) = toExt (f ⟨0 + tv % 32, hsp⟩) by simp only [g, hrl_s]] at hfpp
      change exactVal _ M₀ (.app1 (.fun1 .ex2 exMod .f32)
        (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) (baseLeaf 0) Numerics.t_313) (.const 1069066811))) = _
      cases hfs : f ⟨0 + tv % 32, hsp⟩ with
      | bot =>
        have hfs_bot : i.softmax_lseaccum ⟨0 + tv % 32, hsp⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = ⊥ := hfs
        rw [show toExt (f ⟨0 + tv % 32, hsp⟩) = ⊥ by rw [hfs]; rfl] at hfpp
        have hsub := exactVal_fbin_sub_f32_ext (m := fMod) rfl hvp ht_lse hfpp rfl (FP.sub_bot_coe _)
        have hex := exactVal_exp_f32_mulR_bot (m := exMod) (m' := fMod) hsub rfl
        simpa only [softmaxWeight, hfs_bot, ↓reduceIte, fp32Log2e] using hex
      | coe x =>
        have hfs_coe : f ⟨0 + tv % 32, hsp⟩ = (x : WithBot ℝ) := hfs
        have hfs_coe' : i.softmax_lseaccum ⟨0 + tv % 32, hsp⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = (x : WithBot ℝ) := hfs
        rw [show toExt (f ⟨0 + tv % 32, hsp⟩) = (x : ExtReal ℝ) by rw [hfs_coe]; rfl] at hfpp
        have hsub := exactVal_fbin_sub_f32 (m := fMod) rfl hvp ht_lse hfpp rfl
        have hex := exactVal_exp_f32_mulR (m := exMod) (m' := fMod) hsub rfl
        have hsc := hscale_eq ⟨0 + tv % 32, hsp⟩ (by rw [hfs_coe]; simp)
        rw [hfs_coe, hlog_eq] at hsc
        simp only [WithBot.unbotD_coe] at hsc
        rw [show Spec.exp = Real.exp from rfl, hsc] at hex
        simpa only [softmaxWeight, hfs_coe', WithBot.coe_ne_bot, ↓reduceIte, WithBot.unbotD_coe, keep, f, fp32Log2e] using hex
    · intro hsp
      obtain ⟨vp, hvp, hfpp⟩ := hleaf tv htv rfl 1 (by decide)
      have hrl_s : rowLse i cf.hB cf.hH r (1 * 32 + tv % 32) = f ⟨32 + tv % 32, hsp⟩ := by
        simp only [rowLse, f, hsp, ↓reduceDIte]
      rw [show g (1 * 32 + tv % 32) = toExt (f ⟨32 + tv % 32, hsp⟩) by simp only [g, hrl_s]] at hfpp
      change exactVal _ M₀ (.app1 (.fun1 .ex2 exMod .f32)
        (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) (baseLeaf 1) Numerics.t_313) (.const 1069066811))) = _
      cases hfs : f ⟨32 + tv % 32, hsp⟩ with
      | bot =>
        have hfs_bot : i.softmax_lseaccum ⟨32 + tv % 32, hsp⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = ⊥ := hfs
        rw [show toExt (f ⟨32 + tv % 32, hsp⟩) = ⊥ by rw [hfs]; rfl] at hfpp
        have hsub := exactVal_fbin_sub_f32_ext (m := fMod) rfl hvp ht_lse hfpp rfl (FP.sub_bot_coe _)
        have hex := exactVal_exp_f32_mulR_bot (m := exMod) (m' := fMod) hsub rfl
        simpa only [softmaxWeight, hfs_bot, ↓reduceIte, fp32Log2e] using hex
      | coe x =>
        have hfs_coe : f ⟨32 + tv % 32, hsp⟩ = (x : WithBot ℝ) := hfs
        have hfs_coe' : i.softmax_lseaccum ⟨32 + tv % 32, hsp⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = (x : WithBot ℝ) := hfs
        rw [show toExt (f ⟨32 + tv % 32, hsp⟩) = (x : ExtReal ℝ) by rw [hfs_coe]; rfl] at hfpp
        have hsub := exactVal_fbin_sub_f32 (m := fMod) rfl hvp ht_lse hfpp rfl
        have hex := exactVal_exp_f32_mulR (m := exMod) (m' := fMod) hsub rfl
        have hsc := hscale_eq ⟨32 + tv % 32, hsp⟩ (by rw [hfs_coe]; simp)
        rw [hfs_coe, hlog_eq] at hsc
        simp only [WithBot.unbotD_coe] at hsc
        rw [show Spec.exp = Real.exp from rfl, hsc] at hex
        simpa only [softmaxWeight, hfs_coe', WithBot.coe_ne_bot, ↓reduceIte, WithBot.unbotD_coe, keep, f, fp32Log2e] using hex
    · intro hsp
      obtain ⟨vp, hvp, hfpp⟩ := hleaf tv htv rfl 2 (by decide)
      have hrl_s : rowLse i cf.hB cf.hH r (2 * 32 + tv % 32) = f ⟨64 + tv % 32, hsp⟩ := by
        simp only [rowLse, f, hsp, ↓reduceDIte]
      rw [show g (2 * 32 + tv % 32) = toExt (f ⟨64 + tv % 32, hsp⟩) by simp only [g, hrl_s]] at hfpp
      change exactVal _ M₀ (.app1 (.fun1 .ex2 exMod .f32)
        (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) (baseLeaf 2) Numerics.t_313) (.const 1069066811))) = _
      cases hfs : f ⟨64 + tv % 32, hsp⟩ with
      | bot =>
        have hfs_bot : i.softmax_lseaccum ⟨64 + tv % 32, hsp⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = ⊥ := hfs
        rw [show toExt (f ⟨64 + tv % 32, hsp⟩) = ⊥ by rw [hfs]; rfl] at hfpp
        have hsub := exactVal_fbin_sub_f32_ext (m := fMod) rfl hvp ht_lse hfpp rfl (FP.sub_bot_coe _)
        have hex := exactVal_exp_f32_mulR_bot (m := exMod) (m' := fMod) hsub rfl
        simpa only [softmaxWeight, hfs_bot, ↓reduceIte, fp32Log2e] using hex
      | coe x =>
        have hfs_coe : f ⟨64 + tv % 32, hsp⟩ = (x : WithBot ℝ) := hfs
        have hfs_coe' : i.softmax_lseaccum ⟨64 + tv % 32, hsp⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = (x : WithBot ℝ) := hfs
        rw [show toExt (f ⟨64 + tv % 32, hsp⟩) = (x : ExtReal ℝ) by rw [hfs_coe]; rfl] at hfpp
        have hsub := exactVal_fbin_sub_f32 (m := fMod) rfl hvp ht_lse hfpp rfl
        have hex := exactVal_exp_f32_mulR (m := exMod) (m' := fMod) hsub rfl
        have hsc := hscale_eq ⟨64 + tv % 32, hsp⟩ (by rw [hfs_coe]; simp)
        rw [hfs_coe, hlog_eq] at hsc
        simp only [WithBot.unbotD_coe] at hsc
        rw [show Spec.exp = Real.exp from rfl, hsc] at hex
        simpa only [softmaxWeight, hfs_coe', WithBot.coe_ne_bot, ↓reduceIte, WithBot.unbotD_coe, keep, f, fp32Log2e] using hex
    · intro hsp
      obtain ⟨vp, hvp, hfpp⟩ := hleaf tv htv rfl 3 (by decide)
      have hrl_s : rowLse i cf.hB cf.hH r (3 * 32 + tv % 32) = f ⟨96 + tv % 32, hsp⟩ := by
        simp only [rowLse, f, hsp, ↓reduceDIte]
      rw [show g (3 * 32 + tv % 32) = toExt (f ⟨96 + tv % 32, hsp⟩) by simp only [g, hrl_s]] at hfpp
      change exactVal _ M₀ (.app1 (.fun1 .ex2 exMod .f32)
        (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) (baseLeaf 3) Numerics.t_313) (.const 1069066811))) = _
      cases hfs : f ⟨96 + tv % 32, hsp⟩ with
      | bot =>
        have hfs_bot : i.softmax_lseaccum ⟨96 + tv % 32, hsp⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = ⊥ := hfs
        rw [show toExt (f ⟨96 + tv % 32, hsp⟩) = ⊥ by rw [hfs]; rfl] at hfpp
        have hsub := exactVal_fbin_sub_f32_ext (m := fMod) rfl hvp ht_lse hfpp rfl (FP.sub_bot_coe _)
        have hex := exactVal_exp_f32_mulR_bot (m := exMod) (m' := fMod) hsub rfl
        simpa only [softmaxWeight, hfs_bot, ↓reduceIte, fp32Log2e] using hex
      | coe x =>
        have hfs_coe : f ⟨96 + tv % 32, hsp⟩ = (x : WithBot ℝ) := hfs
        have hfs_coe' : i.softmax_lseaccum ⟨96 + tv % 32, hsp⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = (x : WithBot ℝ) := hfs
        rw [show toExt (f ⟨96 + tv % 32, hsp⟩) = (x : ExtReal ℝ) by rw [hfs_coe]; rfl] at hfpp
        have hsub := exactVal_fbin_sub_f32 (m := fMod) rfl hvp ht_lse hfpp rfl
        have hex := exactVal_exp_f32_mulR (m := exMod) (m' := fMod) hsub rfl
        have hsc := hscale_eq ⟨96 + tv % 32, hsp⟩ (by rw [hfs_coe]; simp)
        rw [hfs_coe, hlog_eq] at hsc
        simp only [WithBot.unbotD_coe] at hsc
        rw [show Spec.exp = Real.exp from rfl, hsc] at hex
        simpa only [softmaxWeight, hfs_coe', WithBot.coe_ne_bot, ↓reduceIte, WithBot.unbotD_coe, keep, f, fp32Log2e] using hex
  · -- Case B: all splits in `r` are `-∞` (`keep = ∅`)!
    have hall_bot : ∀ j : Fin sz.Nsplit, i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = ⊥ := by
      intro j; by_contra hne_j; exact hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩⟩
    have hsup_bot : (Finset.range 128).sup g = ⊥ := by
      rw [Finset.sup_eq_bot_iff]
      intro sIdx _
      dsimp only [g, rowLse]
      split_ifs with hs
      · rw [hall_bot ⟨sIdx, hs⟩]; rfl
      · rfl
    have hms_at : ∀ (u : Nat) (hu : u < 128), u / 32 = tv / 32 →
        ∃ vm : Val ℝ, exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_280 = some vm ∧
          FP.ofVal .fp32 vm = some ((0 : ℝ) : ExtReal ℝ) := by
      intro u hu hdiv
      obtain ⟨vm, hvm, hfpm⟩ := hmax_at u hu hdiv
      rw [hsup_bot] at hfpm
      have hcmp := exactVal_fsetp_f32 .eq false hvm (exactVal_const _ _ 4286578688) hfpm FP.ofVal_fp32_neginf
      simp only [Cmp.eval, decide_eq_true_eq, ↓reduceIte] at hcmp
      refine ⟨.int 0, ?_, FP.ofVal_fp32_int_zero⟩
      change exactVal _ M₀ (.app3 .selp _ (.const 0) Numerics.t_279) = _
      rw [exactVal_selp_true hcmp, exactVal_const]
    have hstep0 : ∀ sIdx : Nat,
        (g sIdx = ⊥ ∧ (0 : ℝ) = 0) ∨ (∃ x : ℝ, g sIdx = (x : ExtReal ℝ) ∧ (0 : ℝ) = Real.exp (x - 0)) := by
      intro sIdx; left; refine ⟨?_, rfl⟩
      dsimp only [g, rowLse]; split_ifs with hs
      · rw [hall_bot ⟨sIdx, hs⟩]; rfl
      · rfl
    have hsum := mainLeafSpec.eval_sum (hfn := fun _ => (0 : ℝ)) (m := 0) htv
      (fun u' hu' hdiv' p hp => hleaf u' hu' hdiv' p hp) hms_at hstep0 hvalid
    rw [mainLeafSpec_sum, mainLeafSpec.sumVal_eq_sum _ (tv % 32) (mainLeafSpec_splits_finset (tv % 32) (Nat.mod_lt tv (by decide))).2,
        Finset.sum_const_zero] at hsum
    have ht_lse : exactVal (envAt env 0 (tv : ℤ) kv) M₀ Numerics.t_313 = some (.int 2139095040) := by
      have hcmp := exactVal_fsetp_f32 .eq true hsum (exactVal_const _ _ 0) rfl FP.ofVal_fp32_int_zero
      simp only [Cmp.eval, decide_eq_true_eq, ↓reduceIte] at hcmp
      change exactVal _ M₀ (.app3 .selp _ (.const 2139095040) _) = _
      rw [exactVal_selp_true hcmp, exactVal_const]
    refine ⟨by simp only [hne, ↓reduceIte]; exact ht_lse, ?_, ?_, ?_, ?_⟩
    · intro hsp
      obtain ⟨vp, hvp, hfpp⟩ := hleaf tv htv rfl 0 (by decide)
      have hfb : i.softmax_lseaccum ⟨0 + tv % 32, hsp⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = ⊥ :=
        hall_bot ⟨0 + tv % 32, hsp⟩
      have hbotp : FP.ofVal .fp32 vp = some (⊥ : ExtReal ℝ) := by
        have : rowLse i cf.hB cf.hH r (0 * 32 + tv % 32) = ⊥ := by
          simp only [rowLse, hsp, ↓reduceDIte, hfb]
        simpa only [g, this, toExt_bot] using hfpp
      change exactVal _ M₀ (.app1 (.fun1 .ex2 exMod .f32)
        (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) (baseLeaf 0) Numerics.t_313) (.const 1069066811))) = _
      have hsub := exactVal_fbin_sub_f32_ext (m := fMod) rfl hvp ht_lse hbotp FP.ofVal_fp32_posinf FP.sub_bot_top
      have hex := exactVal_exp_f32_mulR_bot (m := exMod) (m' := fMod) hsub rfl
      simpa only [softmaxWeight, hfb, ↓reduceIte, fp32Log2e] using hex
    · intro hsp
      obtain ⟨vp, hvp, hfpp⟩ := hleaf tv htv rfl 1 (by decide)
      have hfb : i.softmax_lseaccum ⟨32 + tv % 32, hsp⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = ⊥ :=
        hall_bot ⟨32 + tv % 32, hsp⟩
      have hbotp : FP.ofVal .fp32 vp = some (⊥ : ExtReal ℝ) := by
        have : rowLse i cf.hB cf.hH r (1 * 32 + tv % 32) = ⊥ := by
          simp only [rowLse, hsp, ↓reduceDIte, hfb]
        simpa only [g, this, toExt_bot] using hfpp
      change exactVal _ M₀ (.app1 (.fun1 .ex2 exMod .f32)
        (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) (baseLeaf 1) Numerics.t_313) (.const 1069066811))) = _
      have hsub := exactVal_fbin_sub_f32_ext (m := fMod) rfl hvp ht_lse hbotp FP.ofVal_fp32_posinf FP.sub_bot_top
      have hex := exactVal_exp_f32_mulR_bot (m := exMod) (m' := fMod) hsub rfl
      simpa only [softmaxWeight, hfb, ↓reduceIte, fp32Log2e] using hex
    · intro hsp
      obtain ⟨vp, hvp, hfpp⟩ := hleaf tv htv rfl 2 (by decide)
      have hfb : i.softmax_lseaccum ⟨64 + tv % 32, hsp⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = ⊥ :=
        hall_bot ⟨64 + tv % 32, hsp⟩
      have hbotp : FP.ofVal .fp32 vp = some (⊥ : ExtReal ℝ) := by
        have : rowLse i cf.hB cf.hH r (2 * 32 + tv % 32) = ⊥ := by
          simp only [rowLse, hsp, ↓reduceDIte, hfb]
        simpa only [g, this, toExt_bot] using hfpp
      change exactVal _ M₀ (.app1 (.fun1 .ex2 exMod .f32)
        (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) (baseLeaf 2) Numerics.t_313) (.const 1069066811))) = _
      have hsub := exactVal_fbin_sub_f32_ext (m := fMod) rfl hvp ht_lse hbotp FP.ofVal_fp32_posinf FP.sub_bot_top
      have hex := exactVal_exp_f32_mulR_bot (m := exMod) (m' := fMod) hsub rfl
      simpa only [softmaxWeight, hfb, ↓reduceIte, fp32Log2e] using hex
    · intro hsp
      obtain ⟨vp, hvp, hfpp⟩ := hleaf tv htv rfl 3 (by decide)
      have hfb : i.softmax_lseaccum ⟨96 + tv % 32, hsp⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = ⊥ :=
        hall_bot ⟨96 + tv % 32, hsp⟩
      have hbotp : FP.ofVal .fp32 vp = some (⊥ : ExtReal ℝ) := by
        have : rowLse i cf.hB cf.hH r (3 * 32 + tv % 32) = ⊥ := by
          simp only [rowLse, hsp, ↓reduceDIte, hfb]
        simpa only [g, this, toExt_bot] using hfpp
      change exactVal _ M₀ (.app1 (.fun1 .ex2 exMod .f32)
        (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) (baseLeaf 3) Numerics.t_313) (.const 1069066811))) = _
      have hsub := exactVal_fbin_sub_f32_ext (m := fMod) rfl hvp ht_lse hbotp FP.ofVal_fp32_posinf FP.sub_bot_top
      have hex := exactVal_exp_f32_mulR_bot (m := exMod) (m' := fMod) hsub rfl
      simpa only [softmaxWeight, hfb, ↓reduceIte, fp32Log2e] using hex

private def rd0Sub (w0 k0 q : Nat) : Nat :=
  (4 * w0 + 20 * k0 + (2 ^ 32 - 640 * q)) % 2 ^ 32

private def rd0ULse (w0 k0 q : Nat) : ℤ :=
  let sub := rd0Sub w0 k0 q
  (((sub % 20) / 4 + (sub / 20) * 4) % 2 ^ 32 : ℤ)

private def rd0USc (w0 k0 q : Nat) : ℤ :=
  let sub := rd0Sub w0 k0 q
  (((sub % 20) / 4 * 32 + (sub / 20)) % 2 ^ 32 : ℤ)

private def rd0SpVal (w0 k0 q : Nat) : ℤ :=
  let u := (rd0USc w0 k0 q).toNat
  ((u % 32 + 32 * q : Nat) : ℤ)

private theorem rd0ULse_bounds (w0 k0 q : Nat) (hw : w0 < 4) (hk : k0 < 128) (hq : q < 4) :
    0 ≤ rd0ULse w0 k0 q ∧ rd0ULse w0 k0 q < 2 ^ 63 := by
  dsimp only [rd0ULse]; omega

private theorem rd0USc_bounds (w0 k0 q : Nat) (hw : w0 < 4) (hk : k0 < 128) (hq : q < 4) :
    0 ≤ rd0USc w0 k0 q ∧ rd0USc w0 k0 q < 2 ^ 63 := by
  dsimp only [rd0USc]; omega

private theorem rd0SpVal_bounds (w0 k0 q : Nat) (hw : w0 < 4) (hk : k0 < 128) (hq : q < 4) :
    0 ≤ rd0SpVal w0 k0 q ∧ rd0SpVal w0 k0 q < 2 ^ 31 := by
  dsimp only [rd0SpVal]; omega

private theorem rd0SpVal_eq_self (w0 k0 q : Nat) (hw : w0 < 4) (hk : k0 < 128) (hq : k0 / 32 = q) :
    rd0SpVal w0 k0 q = (k0 : ℤ) := by
  have hchk : ((List.range 4).all fun w => (List.range 128).all fun k =>
      rd0SpVal w k (k / 32) == (k : ℤ)) = true := by decide
  subst hq
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk w0 (List.mem_range.mpr hw)) k0 (List.mem_range.mpr hk))

private theorem rd0USc_eq_self (w0 k0 q : Nat) (hw : w0 < 4) (hk : k0 < 128) (hq : k0 / 32 = q) :
    rd0USc w0 k0 q = ((32 * w0 + k0 % 32 : Nat) : ℤ) := by
  have hchk : ((List.range 4).all fun w => (List.range 128).all fun k =>
      rd0USc w k (k / 32) == ((32 * w + k % 32 : Nat) : ℤ)) = true := by decide
  subst hq
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk w0 (List.mem_range.mpr hw)) k0 (List.mem_range.mpr hk))

private def rd0OvL_0 (w0 k0 : Nat) (x : SymTerm) : Option ℤ :=
  if symEq x Numerics.t_8 then some (rd0ULse w0 k0 0)
  else if symEq x Numerics.t_4 then some ((4 * w0 + 20 * k0 : Nat) : ℤ)
  else none

set_option maxHeartbeats 2000000 in
private theorem rd0_lse_hit_chk_0 : ((List.range 4).all fun w0 => (List.range 128).all fun k0 =>
    evalPureIntOver (fun _ => none) (rd0OvL_0 w0 k0) Numerics.t_10 == some (if k0 / 32 == 0 then 1 else 0)) = true := by decide

private def rd0OvS_0 (w0 k0 : Nat) (x : SymTerm) : Option ℤ :=
  if symEq x Numerics.t_40 then some (rd0USc w0 k0 0)
  else if symEq x Numerics.t_4 then some ((4 * w0 + 20 * k0 : Nat) : ℤ)
  else none

set_option maxHeartbeats 2000000 in
private theorem rd0_sc_rec_chk_0 : ((List.range 4).all fun w0 => (List.range 128).all fun k0 =>
    match evalPureIntOver (fun _ => none) (rd0OvS_0 w0 k0) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (Numerics.t_42) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (Numerics.t_41) (SymTerm.const 5)) (SymTerm.const 2))) (Numerics.t_4)) with
    | some vr => (if decide (rd0USc w0 k0 0 < 128) && (vr == 1) then (1 : ℤ) else 0) == (if k0 / 32 == 0 then 1 else 0)
    | none => false) = true := by decide
private def rd0OvL_1 (w0 k0 : Nat) (x : SymTerm) : Option ℤ :=
  if symEq x Numerics.t_16 then some (rd0ULse w0 k0 1)
  else if symEq x Numerics.t_4 then some ((4 * w0 + 20 * k0 : Nat) : ℤ)
  else none

set_option maxHeartbeats 2000000 in
private theorem rd0_lse_hit_chk_1 : ((List.range 4).all fun w0 => (List.range 128).all fun k0 =>
    evalPureIntOver (fun _ => none) (rd0OvL_1 w0 k0) Numerics.t_18 == some (if k0 / 32 == 1 then 1 else 0)) = true := by decide

private def rd0OvS_1 (w0 k0 : Nat) (x : SymTerm) : Option ℤ :=
  if symEq x Numerics.t_47 then some (rd0USc w0 k0 1)
  else if symEq x Numerics.t_4 then some ((4 * w0 + 20 * k0 : Nat) : ℤ)
  else none

set_option maxHeartbeats 2000000 in
private theorem rd0_sc_rec_chk_1 : ((List.range 4).all fun w0 => (List.range 128).all fun k0 =>
    match evalPureIntOver (fun _ => none) (rd0OvS_1 w0 k0) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (Numerics.t_49) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (Numerics.t_48) (SymTerm.const 5)) (SymTerm.const 2))) (SymTerm.const 640)) (Numerics.t_4)) with
    | some vr => (if decide (rd0USc w0 k0 1 < 128) && (vr == 1) then (1 : ℤ) else 0) == (if k0 / 32 == 1 then 1 else 0)
    | none => false) = true := by decide
private def rd0OvL_2 (w0 k0 : Nat) (x : SymTerm) : Option ℤ :=
  if symEq x Numerics.t_25 then some (rd0ULse w0 k0 2)
  else if symEq x Numerics.t_4 then some ((4 * w0 + 20 * k0 : Nat) : ℤ)
  else none

set_option maxHeartbeats 2000000 in
private theorem rd0_lse_hit_chk_2 : ((List.range 4).all fun w0 => (List.range 128).all fun k0 =>
    evalPureIntOver (fun _ => none) (rd0OvL_2 w0 k0) Numerics.t_27 == some (if k0 / 32 == 2 then 1 else 0)) = true := by decide

private def rd0OvS_2 (w0 k0 : Nat) (x : SymTerm) : Option ℤ :=
  if symEq x Numerics.t_54 then some (rd0USc w0 k0 2)
  else if symEq x Numerics.t_4 then some ((4 * w0 + 20 * k0 : Nat) : ℤ)
  else none

set_option maxHeartbeats 2000000 in
private theorem rd0_sc_rec_chk_2 : ((List.range 4).all fun w0 => (List.range 128).all fun k0 =>
    match evalPureIntOver (fun _ => none) (rd0OvS_2 w0 k0) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (Numerics.t_56) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (Numerics.t_55) (SymTerm.const 5)) (SymTerm.const 2))) (SymTerm.const 1280)) (Numerics.t_4)) with
    | some vr => (if decide (rd0USc w0 k0 2 < 128) && (vr == 1) then (1 : ℤ) else 0) == (if k0 / 32 == 2 then 1 else 0)
    | none => false) = true := by decide
private def rd0OvL_3 (w0 k0 : Nat) (x : SymTerm) : Option ℤ :=
  if symEq x Numerics.t_34 then some (rd0ULse w0 k0 3)
  else if symEq x Numerics.t_4 then some ((4 * w0 + 20 * k0 : Nat) : ℤ)
  else none

set_option maxHeartbeats 2000000 in
private theorem rd0_lse_hit_chk_3 : ((List.range 4).all fun w0 => (List.range 128).all fun k0 =>
    evalPureIntOver (fun _ => none) (rd0OvL_3 w0 k0) Numerics.t_36 == some (if k0 / 32 == 3 then 1 else 0)) = true := by decide

private def rd0OvS_3 (w0 k0 : Nat) (x : SymTerm) : Option ℤ :=
  if symEq x Numerics.t_61 then some (rd0USc w0 k0 3)
  else if symEq x Numerics.t_4 then some ((4 * w0 + 20 * k0 : Nat) : ℤ)
  else none

set_option maxHeartbeats 2000000 in
private theorem rd0_sc_rec_chk_3 : ((List.range 4).all fun w0 => (List.range 128).all fun k0 =>
    match evalPureIntOver (fun _ => none) (rd0OvS_3 w0 k0) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (Numerics.t_63) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (Numerics.t_62) (SymTerm.const 5)) (SymTerm.const 2))) (SymTerm.const 1920)) (Numerics.t_4)) with
    | some vr => (if decide (rd0USc w0 k0 3 < 128) && (vr == 1) then (1 : ℤ) else 0) == (if k0 / 32 == 3 then 1 else 0)
    | none => false) = true := by decide

set_option maxHeartbeats 8000000 in
private theorem eval_rd0_scale
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : (memSpec (𝕜 := ℝ)).In sz}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t k : Nat}
    (cf : CoreFacts L sz) (hsafe : Structural.SafeCombineAll L M₀ sz)
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (hM : MemIntFits M₀)
    (hspec : (memSpec (𝕜 := ℝ)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀)
    (hcuts : Structural.summary.CutValSatisfies L M₀ cuts)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (ht : t < 128) (hk : k < sz.Nsplit)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀) :
    have hr : 4 * cid.x + t / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ Numerics.t_365 =
      some (.num .fp32 ((softmaxWeight i cf.hB cf.hH ⟨4 * cid.x + t / 32, hr⟩ ⟨k, hk⟩ : ℝ) : ExtReal ℝ)) := by
  intro hr
  set envK := envAt env 0 (t : ℤ) (k : ℤ)
  have hkM : k < 128 := by have := cf.hNsplit; omega
  have hrd0 := exactVal_readOf (d := Numerics.rd_0) (tTerm := .var .tid) (kTerm := .var (.iter 0)) (tv := (t : ℤ)) (kv := (k : ℤ))
    hruns ((EnvGlobalAgree.refl env).envAt 0 t k)
    (List.mem_of_getElem? (i := 0) rfl)
    (by rw [exactVal_var]; simp [envK, envAt])
    (by rw [exactVal_var]; simp [envK, envAt])
  dsimp only [Numerics.rd_0] at hrd0
  change exactVal envK M₀ (.app2 (.readOf 0 549 0) (.var .tid) (.var (.iter 0))) = _
  rw [hrd0]
  have hchk_t2 : ((List.range 128).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_2 == some ((t0 / 32 : Nat) : ℤ)) = true := by decide
  have ht2 := exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀)
    (fun v z hv' => by split_ifs at hv' with h1; cases hv'; rw [beq_iff_eq.mp h1]; simp [envK, envAt])
    (fun _ _ h => by cases h)
    (beq_iff_eq.mp (List.all_eq_true.mp hchk_t2 t (List.mem_range.mpr ht)))
  have hw_lt : t / 32 < 4 := by omega
  let ovW (w0 : Nat) (x : SymTerm) : Option ℤ := if symEq x Numerics.t_2 then some (w0 : ℤ) else none
  let vk (k0 : Nat) (v : Var) : Option ℤ := if v == .iter 0 then some (k0 : ℤ) else none
  have hchk_step1 : ((List.range 4).all fun w0 => (List.range 128).all fun k0 =>
      evalPureIntOver (vk k0) (ovW w0) Numerics.t_4 == some ((4 * w0 + 20 * k0 : Nat) : ℤ)) = true := by decide
  have hovW_ok : ∀ x z, ovW (t / 32) x = some z → exactVal envK M₀ x = some (.int z) := by
    intro x z hx; dsimp only [ovW] at hx; split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact ht2
  have hvk_ok : ∀ v z, vk k v = some z → envK v = some (.int z) := by
    intro v z hv'; dsimp only [vk] at hv'; split_ifs at hv' with h1; cases hv'; rw [beq_iff_eq.mp h1]; simp [envK, envAt]
  have ht_addr := exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) hvk_ok hovW_ok
    (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk_step1 (t / 32) (List.mem_range.mpr hw_lt)) k (List.mem_range.mpr hkM)))
  let ovA (w0 k0 : Nat) (x : SymTerm) : Option ℤ := if symEq x Numerics.t_4 then some ((4 * w0 + 20 * k0 : Nat) : ℤ) else none
  have hovA_ok : ∀ x z, ovA (t / 32) k x = some z → exactVal envK M₀ x = some (.int z) := by
    intro x z hx; dsimp only [ovA] at hx; split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact ht_addr
  have hchk_step2 : ((List.range 4).all fun w0 => (List.range 128).all fun k0 =>
      evalPureIntOver (fun _ => none) (ovA w0 k0) Numerics.t_8 == some (rd0ULse w0 k0 0) && evalPureIntOver (fun _ => none) (ovA w0 k0) Numerics.t_16 == some (rd0ULse w0 k0 1) && evalPureIntOver (fun _ => none) (ovA w0 k0) Numerics.t_25 == some (rd0ULse w0 k0 2) && evalPureIntOver (fun _ => none) (ovA w0 k0) Numerics.t_34 == some (rd0ULse w0 k0 3) && evalPureIntOver (fun _ => none) (ovA w0 k0) Numerics.t_40 == some (rd0USc w0 k0 0) && evalPureIntOver (fun _ => none) (ovA w0 k0) Numerics.t_47 == some (rd0USc w0 k0 1) && evalPureIntOver (fun _ => none) (ovA w0 k0) Numerics.t_54 == some (rd0USc w0 k0 2) && evalPureIntOver (fun _ => none) (ovA w0 k0) Numerics.t_61 == some (rd0USc w0 k0 3)) = true := by decide
  have hc2 := List.all_eq_true.mp (List.all_eq_true.mp hchk_step2 (t / 32) (List.mem_range.mpr hw_lt)) k (List.mem_range.mpr hkM)
  simp only [Bool.and_eq_true] at hc2
  obtain ⟨⟨⟨⟨⟨⟨⟨hu_lse_0_ev, hu_lse_1_ev⟩, hu_lse_2_ev⟩, hu_lse_3_ev⟩, hu_sc_0_ev⟩, hu_sc_1_ev⟩, hu_sc_2_ev⟩, hu_sc_3_ev⟩ := hc2
  have hu_lse_0 := exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) (fun _ _ h => by cases h) hovA_ok (beq_iff_eq.mp hu_lse_0_ev)
  have hu_lse_1 := exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) (fun _ _ h => by cases h) hovA_ok (beq_iff_eq.mp hu_lse_1_ev)
  have hu_lse_2 := exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) (fun _ _ h => by cases h) hovA_ok (beq_iff_eq.mp hu_lse_2_ev)
  have hu_lse_3 := exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) (fun _ _ h => by cases h) hovA_ok (beq_iff_eq.mp hu_lse_3_ev)
  have hu_sc_0 := exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) (fun _ _ h => by cases h) hovA_ok (beq_iff_eq.mp hu_sc_0_ev)
  have hu_sc_1 := exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) (fun _ _ h => by cases h) hovA_ok (beq_iff_eq.mp hu_sc_1_ev)
  have hu_sc_2 := exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) (fun _ _ h => by cases h) hovA_ok (beq_iff_eq.mp hu_sc_2_ev)
  have hu_sc_3 := exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) (fun _ _ h => by cases h) hovA_ok (beq_iff_eq.mp hu_sc_3_ev)
  have h444 : exactVal envK M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)) := by
    rw [exactVal_var]; simp only [envK, envAt, reduceCtorEq, ↓reduceIte]
    rw [hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_444]
  have htid_ex : exactVal envK M₀ (.var .tid) = some (.int (t : ℤ)) := by rw [exactVal_var]; simp [envK, envAt]
  have hsp_0 : exactVal envK M₀ (Numerics.t_42) = some (.int (rd0SpVal (t / 32) k 0)) := by
    let ovU1 (w0 k0 : Nat) (x : SymTerm) : Option ℤ :=
      if symEq x Numerics.t_40 then some (rd0USc w0 k0 0) else none
    have hchk : ((List.range 4).all fun w0 => (List.range 128).all fun k0 =>
        evalPureIntOver (fun _ => none) (ovU1 w0 k0) (Numerics.t_42) == some (rd0SpVal w0 k0 0)) = true := by decide
    exact exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) (fun _ _ h => by cases h)
      (fun x z hx => by dsimp only [ovU1] at hx; split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hu_sc_0)
      (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk (t / 32) (List.mem_range.mpr hw_lt)) k (List.mem_range.mpr hkM)))
  have hhit_lse_0 : exactVal envK M₀ Numerics.t_10 = some (.int (if k / 32 == 0 then 1 else 0)) := by
    exact exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) (fun _ _ h => by cases h)
      (fun x z hx => by
        dsimp only [rd0OvL_0] at hx
        by_cases h1 : symEq x Numerics.t_8 = true
        · simp only [h1, ↓reduceIte, Option.some.injEq] at hx; subst hx; rw [symEq_eq h1]; exact hu_lse_0
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
          split_ifs at hx with h2; cases hx; rw [symEq_eq h2]; exact ht_addr)
      (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp rd0_lse_hit_chk_0 (t / 32) (List.mem_range.mpr hw_lt)) k (List.mem_range.mpr hkM)))
  have hcmp_sc_0 : exactVal envK M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) (Numerics.t_42) (.var (.param 444 .w32))) = some (.int (if (sz.Nsplit : ℤ) ≤ rd0SpVal (t / 32) k 0 then 1 else 0)) := by
    have hsp_b := rd0SpVal_bounds (t / 32) k 0 hw_lt hkM (by decide)
    have h := exactVal_setp_s32 (c := .ge) hsp_0 h444 hsp_b.1 hsp_b.2 (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
    simpa only [Cmp.eval, decide_eq_true_eq] using h
  have hhit_sc_0 : exactVal envK M₀ Numerics.t_43 = some (.int (if k / 32 == 0 then 1 else 0)) := by
    have hu_lt : exactVal envK M₀ (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (Numerics.t_40) (SymTerm.const 128)) = some (.int (if rd0USc (t / 32) k 0 < 128 then 1 else 0)) := by
      refine exactVal_app2_int rfl hu_sc_0 (exactVal_const envK M₀ 128) ?_
      simp only [Fn2.eval, ITy.read, reduceCtorEq, ↓reduceIte, Cmp.eval, decide_eq_true_eq]
    have hcs := List.all_eq_true.mp (List.all_eq_true.mp rd0_sc_rec_chk_0 (t / 32) (List.mem_range.mpr hw_lt)) k (List.mem_range.mpr hkM)
    cases hrec_ev : evalPureIntOver (fun _ => none) (rd0OvS_0 (t / 32) k) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (Numerics.t_42) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (Numerics.t_41) (SymTerm.const 5)) (SymTerm.const 2))) (Numerics.t_4)) with
    | none => simp [hrec_ev] at hcs
    | some vr =>
      rw [hrec_ev] at hcs
      have hcs_eq := beq_iff_eq.mp hcs
      have hrec := exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) (fun _ _ h => by cases h)
        (fun x z hx => by
          dsimp only [rd0OvS_0] at hx
          by_cases h1 : symEq x Numerics.t_40 = true
          · simp only [h1, ↓reduceIte, Option.some.injEq] at hx; subst hx; rw [symEq_eq h1]; exact hu_sc_0
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
            split_ifs at hx with h2; cases hx; rw [symEq_eq h2]; exact ht_addr)
        hrec_ev
      have hur : exactVal envK M₀ (.app2 (.pbin .and) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (Numerics.t_40) (SymTerm.const 128)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (Numerics.t_42) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (Numerics.t_41) (SymTerm.const 5)) (SymTerm.const 2))) (Numerics.t_4))) = some (.int (if k / 32 == 0 then 1 else 0)) := by
        refine exactVal_app2_int rfl hu_lt hrec ?_
        rw [← hcs_eq]
        by_cases h1 : rd0USc (t / 32) k 0 < 128 <;> cases h2 : (vr == 1) <;> simp [h1, h2, Fn2.eval]
      by_cases hq : k / 32 = 0
      · have hq_b : (k / 32 == 0) = true := beq_iff_eq.mpr hq
        simp only [hq_b, ↓reduceIte] at hur ⊢
        obtain ⟨hu_lt1, hrec_eq1⟩ := exactVal_pbin_and_eq_one hur
        have hu_eq : rd0USc (t / 32) k 0 = ((32 * (t / 32) + k % 32 : Nat) : ℤ) := rd0USc_eq_self (t / 32) k 0 hw_lt hkM hq
        have hu_gt : exactVal envK M₀ (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (Numerics.t_40) (SymTerm.const 127)) = some (.int 0) := by
          have h := exactVal_setp_s32 (c := .gt) (by rw [hu_eq] at hu_sc_0; exact hu_sc_0) (exactVal_const envK M₀ 127)
            (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
          simpa only [Cmp.eval, decide_eq_true_eq, show ¬ ((127 : ℤ) < ((32 * (t / 32) + k % 32 : Nat) : ℤ)) by omega, ↓reduceIte] using h
        have hsp_eq : rd0SpVal (t / 32) k 0 = (k : ℤ) := rd0SpVal_eq_self (t / 32) k 0 hw_lt hkM hq
        have hcmp0 : exactVal envK M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) (Numerics.t_42) (.var (.param 444 .w32))) = some (.int 0) := by
          rw [hsp_eq] at hcmp_sc_0; simpa [show ¬ ((sz.Nsplit : ℤ) ≤ (k : ℤ)) by omega] using hcmp_sc_0
        exact exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_app1_int rfl (exactVal_pbin_or_00 hu_gt hcmp0) rfl) hu_lt1) hrec_eq1
      · have hq_b : (k / 32 == 0) = false := beq_eq_false_iff_ne.mpr hq
        simp only [hq_b, Bool.false_eq_true, ↓reduceIte] at hur ⊢
        exact exactVal_sc_hit_zero
          (isIntVal_pnot (isIntVal_pbin (isIntVal_setp ⟨_, hu_sc_0⟩ ⟨_, exactVal_const envK M₀ 127⟩) ⟨_, hcmp_sc_0⟩))
          ⟨_, hu_lt⟩ ⟨_, hrec⟩ hur
  have heq_lse_0 : exactVal envK M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) Numerics.t_8 (.var .tid)) =
      some (.int (if rd0ULse (t / 32) k 0 = (t : ℤ) then 1 else 0)) := by
    have hb := rd0ULse_bounds (t / 32) k 0 hw_lt hkM (by decide)
    have h := exactVal_setp_s64 (c := .eq) hu_lse_0 htid_ex hb.1 hb.2 (Nat.cast_nonneg _) (by omega)
    simpa only [Cmp.eval, decide_eq_true_eq] using h
  have h_lse_eqt_0 : exactVal envK M₀ Numerics.t_11 =
      some (.int (if (rd0ULse (t / 32) k 0 = (t : ℤ)) ∧ (k / 32 == 0) = true then 1 else 0)) := by
    refine exactVal_app2_int rfl heq_lse_0 hhit_lse_0 ?_
    by_cases h1 : rd0ULse (t / 32) k 0 = (t : ℤ) <;> cases h2 : (k / 32 == 0) <;> simp [h1, h2, Fn2.eval]
  have h_lse_or_0 : exactVal envK M₀ Numerics.t_12 = some (.int (if k / 32 == 0 then 1 else 0)) := by
    refine exactVal_app2_int rfl hhit_lse_0 h_lse_eqt_0 ?_
    by_cases h1 : rd0ULse (t / 32) k 0 = (t : ℤ) <;> cases h2 : (k / 32 == 0) <;> simp [h1, h2, Fn2.eval]
  have h_lse_pnot_0 : exactVal envK M₀ Numerics.t_69 = some (.int (if k / 32 == 0 then 0 else 1)) := by
    refine exactVal_app1_int rfl h_lse_or_0 ?_; cases (k / 32 == 0) <;> rfl
  have h_lse_oeq_0 : exactVal envK M₀ Numerics.t_73 = some (.int 0) := by
    refine exactVal_app2_int rfl h_lse_eqt_0 (exactVal_app1_int rfl hhit_lse_0 (r := if k / 32 == 0 then 0 else 1) (by cases (k / 32 == 0) <;> rfl)) ?_
    by_cases h1 : rd0ULse (t / 32) k 0 = (t : ℤ) <;> cases h2 : (k / 32 == 0) <;> simp [h1, h2, Fn2.eval]
  have heq_sc_0 : exactVal envK M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) Numerics.t_40 (.var .tid)) =
      some (.int (if rd0USc (t / 32) k 0 = (t : ℤ) then 1 else 0)) := by
    have hb := rd0USc_bounds (t / 32) k 0 hw_lt hkM (by decide)
    have h := exactVal_setp_s64 (c := .eq) hu_sc_0 htid_ex hb.1 hb.2 (Nat.cast_nonneg _) (by omega)
    simpa only [Cmp.eval, decide_eq_true_eq] using h
  have h_sc_eqt_0 : exactVal envK M₀ Numerics.t_44 =
      some (.int (if (rd0USc (t / 32) k 0 = (t : ℤ)) ∧ (k / 32 == 0) = true then 1 else 0)) := by
    refine exactVal_app2_int rfl heq_sc_0 hhit_sc_0 ?_
    by_cases h1 : rd0USc (t / 32) k 0 = (t : ℤ) <;> cases h2 : (k / 32 == 0) <;> simp [h1, h2, Fn2.eval]
  have h_sc_or_0 : exactVal envK M₀ Numerics.t_45 = some (.int (if k / 32 == 0 then 1 else 0)) := by
    refine exactVal_app2_int rfl hhit_sc_0 h_sc_eqt_0 ?_
    by_cases h1 : rd0USc (t / 32) k 0 = (t : ℤ) <;> cases h2 : (k / 32 == 0) <;> simp [h1, h2, Fn2.eval]
  have h_sc_pnot_0 : exactVal envK M₀ Numerics.t_46 = some (.int (if k / 32 == 0 then 0 else 1)) := by
    refine exactVal_app1_int rfl h_sc_or_0 ?_; cases (k / 32 == 0) <;> rfl
  have h_sc_or2_0 : exactVal envK M₀ Numerics.t_74 = some (.int (if k / 32 == 0 then 1 else 0)) := by
    have h_and : exactVal envK M₀ (.app2 (.pbin .and) Numerics.t_44 (.app1 .pnot Numerics.t_43)) = some (.int 0) := by
      refine exactVal_app2_int rfl h_sc_eqt_0 (exactVal_app1_int rfl hhit_sc_0 (r := if k / 32 == 0 then 0 else 1) (by cases (k / 32 == 0) <;> rfl)) ?_
      by_cases h1 : rd0USc (t / 32) k 0 = (t : ℤ) <;> cases h2 : (k / 32 == 0) <;> simp [h1, h2, Fn2.eval]
    refine exactVal_app2_int rfl h_and hhit_sc_0 ?_
    cases (k / 32 == 0) <;> rfl
  have hsp_1 : exactVal envK M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_49) (SymTerm.const 32)) = some (.int (rd0SpVal (t / 32) k 1)) := by
    let ovU1 (w0 k0 : Nat) (x : SymTerm) : Option ℤ :=
      if symEq x Numerics.t_47 then some (rd0USc w0 k0 1) else none
    have hchk : ((List.range 4).all fun w0 => (List.range 128).all fun k0 =>
        evalPureIntOver (fun _ => none) (ovU1 w0 k0) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_49) (SymTerm.const 32)) == some (rd0SpVal w0 k0 1)) = true := by decide
    exact exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) (fun _ _ h => by cases h)
      (fun x z hx => by dsimp only [ovU1] at hx; split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hu_sc_1)
      (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk (t / 32) (List.mem_range.mpr hw_lt)) k (List.mem_range.mpr hkM)))
  have hhit_lse_1 : exactVal envK M₀ Numerics.t_18 = some (.int (if k / 32 == 1 then 1 else 0)) := by
    exact exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) (fun _ _ h => by cases h)
      (fun x z hx => by
        dsimp only [rd0OvL_1] at hx
        by_cases h1 : symEq x Numerics.t_16 = true
        · simp only [h1, ↓reduceIte, Option.some.injEq] at hx; subst hx; rw [symEq_eq h1]; exact hu_lse_1
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
          split_ifs at hx with h2; cases hx; rw [symEq_eq h2]; exact ht_addr)
      (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp rd0_lse_hit_chk_1 (t / 32) (List.mem_range.mpr hw_lt)) k (List.mem_range.mpr hkM)))
  have hcmp_sc_1 : exactVal envK M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_49) (SymTerm.const 32)) (.var (.param 444 .w32))) = some (.int (if (sz.Nsplit : ℤ) ≤ rd0SpVal (t / 32) k 1 then 1 else 0)) := by
    have hsp_b := rd0SpVal_bounds (t / 32) k 1 hw_lt hkM (by decide)
    have h := exactVal_setp_s32 (c := .ge) hsp_1 h444 hsp_b.1 hsp_b.2 (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
    simpa only [Cmp.eval, decide_eq_true_eq] using h
  have hhit_sc_1 : exactVal envK M₀ Numerics.t_50 = some (.int (if k / 32 == 1 then 1 else 0)) := by
    have hu_lt : exactVal envK M₀ (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (Numerics.t_47) (SymTerm.const 128)) = some (.int (if rd0USc (t / 32) k 1 < 128 then 1 else 0)) := by
      refine exactVal_app2_int rfl hu_sc_1 (exactVal_const envK M₀ 128) ?_
      simp only [Fn2.eval, ITy.read, reduceCtorEq, ↓reduceIte, Cmp.eval, decide_eq_true_eq]
    have hcs := List.all_eq_true.mp (List.all_eq_true.mp rd0_sc_rec_chk_1 (t / 32) (List.mem_range.mpr hw_lt)) k (List.mem_range.mpr hkM)
    cases hrec_ev : evalPureIntOver (fun _ => none) (rd0OvS_1 (t / 32) k) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (Numerics.t_49) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (Numerics.t_48) (SymTerm.const 5)) (SymTerm.const 2))) (SymTerm.const 640)) (Numerics.t_4)) with
    | none => simp [hrec_ev] at hcs
    | some vr =>
      rw [hrec_ev] at hcs
      have hcs_eq := beq_iff_eq.mp hcs
      have hrec := exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) (fun _ _ h => by cases h)
        (fun x z hx => by
          dsimp only [rd0OvS_1] at hx
          by_cases h1 : symEq x Numerics.t_47 = true
          · simp only [h1, ↓reduceIte, Option.some.injEq] at hx; subst hx; rw [symEq_eq h1]; exact hu_sc_1
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
            split_ifs at hx with h2; cases hx; rw [symEq_eq h2]; exact ht_addr)
        hrec_ev
      have hur : exactVal envK M₀ (.app2 (.pbin .and) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (Numerics.t_47) (SymTerm.const 128)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (Numerics.t_49) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (Numerics.t_48) (SymTerm.const 5)) (SymTerm.const 2))) (SymTerm.const 640)) (Numerics.t_4))) = some (.int (if k / 32 == 1 then 1 else 0)) := by
        refine exactVal_app2_int rfl hu_lt hrec ?_
        rw [← hcs_eq]
        by_cases h1 : rd0USc (t / 32) k 1 < 128 <;> cases h2 : (vr == 1) <;> simp [h1, h2, Fn2.eval]
      by_cases hq : k / 32 = 1
      · have hq_b : (k / 32 == 1) = true := beq_iff_eq.mpr hq
        simp only [hq_b, ↓reduceIte] at hur ⊢
        obtain ⟨hu_lt1, hrec_eq1⟩ := exactVal_pbin_and_eq_one hur
        have hu_eq : rd0USc (t / 32) k 1 = ((32 * (t / 32) + k % 32 : Nat) : ℤ) := rd0USc_eq_self (t / 32) k 1 hw_lt hkM hq
        have hu_gt : exactVal envK M₀ (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (Numerics.t_47) (SymTerm.const 127)) = some (.int 0) := by
          have h := exactVal_setp_s32 (c := .gt) (by rw [hu_eq] at hu_sc_1; exact hu_sc_1) (exactVal_const envK M₀ 127)
            (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
          simpa only [Cmp.eval, decide_eq_true_eq, show ¬ ((127 : ℤ) < ((32 * (t / 32) + k % 32 : Nat) : ℤ)) by omega, ↓reduceIte] using h
        have hsp_eq : rd0SpVal (t / 32) k 1 = (k : ℤ) := rd0SpVal_eq_self (t / 32) k 1 hw_lt hkM hq
        have hcmp0 : exactVal envK M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_49) (SymTerm.const 32)) (.var (.param 444 .w32))) = some (.int 0) := by
          rw [hsp_eq] at hcmp_sc_1; simpa [show ¬ ((sz.Nsplit : ℤ) ≤ (k : ℤ)) by omega] using hcmp_sc_1
        exact exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_app1_int rfl (exactVal_pbin_or_00 hu_gt hcmp0) rfl) hu_lt1) hrec_eq1
      · have hq_b : (k / 32 == 1) = false := beq_eq_false_iff_ne.mpr hq
        simp only [hq_b, Bool.false_eq_true, ↓reduceIte] at hur ⊢
        exact exactVal_sc_hit_zero
          (isIntVal_pnot (isIntVal_pbin (isIntVal_setp ⟨_, hu_sc_1⟩ ⟨_, exactVal_const envK M₀ 127⟩) ⟨_, hcmp_sc_1⟩))
          ⟨_, hu_lt⟩ ⟨_, hrec⟩ hur
  have heq_lse_1 : exactVal envK M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) Numerics.t_16 (.var .tid)) =
      some (.int (if rd0ULse (t / 32) k 1 = (t : ℤ) then 1 else 0)) := by
    have hb := rd0ULse_bounds (t / 32) k 1 hw_lt hkM (by decide)
    have h := exactVal_setp_s64 (c := .eq) hu_lse_1 htid_ex hb.1 hb.2 (Nat.cast_nonneg _) (by omega)
    simpa only [Cmp.eval, decide_eq_true_eq] using h
  have h_lse_eqt_1 : exactVal envK M₀ Numerics.t_19 =
      some (.int (if (rd0ULse (t / 32) k 1 = (t : ℤ)) ∧ (k / 32 == 1) = true then 1 else 0)) := by
    refine exactVal_app2_int rfl heq_lse_1 hhit_lse_1 ?_
    by_cases h1 : rd0ULse (t / 32) k 1 = (t : ℤ) <;> cases h2 : (k / 32 == 1) <;> simp [h1, h2, Fn2.eval]
  have h_lse_or_1 : exactVal envK M₀ Numerics.t_20 = some (.int (if k / 32 == 1 then 1 else 0)) := by
    refine exactVal_app2_int rfl hhit_lse_1 h_lse_eqt_1 ?_
    by_cases h1 : rd0ULse (t / 32) k 1 = (t : ℤ) <;> cases h2 : (k / 32 == 1) <;> simp [h1, h2, Fn2.eval]
  have h_lse_pnot_1 : exactVal envK M₀ Numerics.t_21 = some (.int (if k / 32 == 1 then 0 else 1)) := by
    refine exactVal_app1_int rfl h_lse_or_1 ?_; cases (k / 32 == 1) <;> rfl
  have h_lse_oeq_1 : exactVal envK M₀ Numerics.t_75 = some (.int 0) := by
    refine exactVal_app2_int rfl h_lse_eqt_1 (exactVal_app1_int rfl hhit_lse_1 (r := if k / 32 == 1 then 0 else 1) (by cases (k / 32 == 1) <;> rfl)) ?_
    by_cases h1 : rd0ULse (t / 32) k 1 = (t : ℤ) <;> cases h2 : (k / 32 == 1) <;> simp [h1, h2, Fn2.eval]
  have heq_sc_1 : exactVal envK M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) Numerics.t_47 (.var .tid)) =
      some (.int (if rd0USc (t / 32) k 1 = (t : ℤ) then 1 else 0)) := by
    have hb := rd0USc_bounds (t / 32) k 1 hw_lt hkM (by decide)
    have h := exactVal_setp_s64 (c := .eq) hu_sc_1 htid_ex hb.1 hb.2 (Nat.cast_nonneg _) (by omega)
    simpa only [Cmp.eval, decide_eq_true_eq] using h
  have h_sc_eqt_1 : exactVal envK M₀ Numerics.t_51 =
      some (.int (if (rd0USc (t / 32) k 1 = (t : ℤ)) ∧ (k / 32 == 1) = true then 1 else 0)) := by
    refine exactVal_app2_int rfl heq_sc_1 hhit_sc_1 ?_
    by_cases h1 : rd0USc (t / 32) k 1 = (t : ℤ) <;> cases h2 : (k / 32 == 1) <;> simp [h1, h2, Fn2.eval]
  have h_sc_or_1 : exactVal envK M₀ Numerics.t_52 = some (.int (if k / 32 == 1 then 1 else 0)) := by
    refine exactVal_app2_int rfl hhit_sc_1 h_sc_eqt_1 ?_
    by_cases h1 : rd0USc (t / 32) k 1 = (t : ℤ) <;> cases h2 : (k / 32 == 1) <;> simp [h1, h2, Fn2.eval]
  have h_sc_pnot_1 : exactVal envK M₀ Numerics.t_53 = some (.int (if k / 32 == 1 then 0 else 1)) := by
    refine exactVal_app1_int rfl h_sc_or_1 ?_; cases (k / 32 == 1) <;> rfl
  have h_sc_or2_1 : exactVal envK M₀ Numerics.t_80 = some (.int (if k / 32 == 1 then 1 else 0)) := by
    have h_and : exactVal envK M₀ (.app2 (.pbin .and) Numerics.t_51 (.app1 .pnot Numerics.t_50)) = some (.int 0) := by
      refine exactVal_app2_int rfl h_sc_eqt_1 (exactVal_app1_int rfl hhit_sc_1 (r := if k / 32 == 1 then 0 else 1) (by cases (k / 32 == 1) <;> rfl)) ?_
      by_cases h1 : rd0USc (t / 32) k 1 = (t : ℤ) <;> cases h2 : (k / 32 == 1) <;> simp [h1, h2, Fn2.eval]
    refine exactVal_app2_int rfl h_and hhit_sc_1 ?_
    cases (k / 32 == 1) <;> rfl
  have hsp_2 : exactVal envK M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_56) (SymTerm.const 64)) = some (.int (rd0SpVal (t / 32) k 2)) := by
    let ovU1 (w0 k0 : Nat) (x : SymTerm) : Option ℤ :=
      if symEq x Numerics.t_54 then some (rd0USc w0 k0 2) else none
    have hchk : ((List.range 4).all fun w0 => (List.range 128).all fun k0 =>
        evalPureIntOver (fun _ => none) (ovU1 w0 k0) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_56) (SymTerm.const 64)) == some (rd0SpVal w0 k0 2)) = true := by decide
    exact exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) (fun _ _ h => by cases h)
      (fun x z hx => by dsimp only [ovU1] at hx; split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hu_sc_2)
      (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk (t / 32) (List.mem_range.mpr hw_lt)) k (List.mem_range.mpr hkM)))
  have hhit_lse_2 : exactVal envK M₀ Numerics.t_27 = some (.int (if k / 32 == 2 then 1 else 0)) := by
    exact exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) (fun _ _ h => by cases h)
      (fun x z hx => by
        dsimp only [rd0OvL_2] at hx
        by_cases h1 : symEq x Numerics.t_25 = true
        · simp only [h1, ↓reduceIte, Option.some.injEq] at hx; subst hx; rw [symEq_eq h1]; exact hu_lse_2
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
          split_ifs at hx with h2; cases hx; rw [symEq_eq h2]; exact ht_addr)
      (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp rd0_lse_hit_chk_2 (t / 32) (List.mem_range.mpr hw_lt)) k (List.mem_range.mpr hkM)))
  have hcmp_sc_2 : exactVal envK M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_56) (SymTerm.const 64)) (.var (.param 444 .w32))) = some (.int (if (sz.Nsplit : ℤ) ≤ rd0SpVal (t / 32) k 2 then 1 else 0)) := by
    have hsp_b := rd0SpVal_bounds (t / 32) k 2 hw_lt hkM (by decide)
    have h := exactVal_setp_s32 (c := .ge) hsp_2 h444 hsp_b.1 hsp_b.2 (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
    simpa only [Cmp.eval, decide_eq_true_eq] using h
  have hhit_sc_2 : exactVal envK M₀ Numerics.t_57 = some (.int (if k / 32 == 2 then 1 else 0)) := by
    have hu_lt : exactVal envK M₀ (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (Numerics.t_54) (SymTerm.const 128)) = some (.int (if rd0USc (t / 32) k 2 < 128 then 1 else 0)) := by
      refine exactVal_app2_int rfl hu_sc_2 (exactVal_const envK M₀ 128) ?_
      simp only [Fn2.eval, ITy.read, reduceCtorEq, ↓reduceIte, Cmp.eval, decide_eq_true_eq]
    have hcs := List.all_eq_true.mp (List.all_eq_true.mp rd0_sc_rec_chk_2 (t / 32) (List.mem_range.mpr hw_lt)) k (List.mem_range.mpr hkM)
    cases hrec_ev : evalPureIntOver (fun _ => none) (rd0OvS_2 (t / 32) k) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (Numerics.t_56) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (Numerics.t_55) (SymTerm.const 5)) (SymTerm.const 2))) (SymTerm.const 1280)) (Numerics.t_4)) with
    | none => simp [hrec_ev] at hcs
    | some vr =>
      rw [hrec_ev] at hcs
      have hcs_eq := beq_iff_eq.mp hcs
      have hrec := exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) (fun _ _ h => by cases h)
        (fun x z hx => by
          dsimp only [rd0OvS_2] at hx
          by_cases h1 : symEq x Numerics.t_54 = true
          · simp only [h1, ↓reduceIte, Option.some.injEq] at hx; subst hx; rw [symEq_eq h1]; exact hu_sc_2
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
            split_ifs at hx with h2; cases hx; rw [symEq_eq h2]; exact ht_addr)
        hrec_ev
      have hur : exactVal envK M₀ (.app2 (.pbin .and) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (Numerics.t_54) (SymTerm.const 128)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (Numerics.t_56) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (Numerics.t_55) (SymTerm.const 5)) (SymTerm.const 2))) (SymTerm.const 1280)) (Numerics.t_4))) = some (.int (if k / 32 == 2 then 1 else 0)) := by
        refine exactVal_app2_int rfl hu_lt hrec ?_
        rw [← hcs_eq]
        by_cases h1 : rd0USc (t / 32) k 2 < 128 <;> cases h2 : (vr == 1) <;> simp [h1, h2, Fn2.eval]
      by_cases hq : k / 32 = 2
      · have hq_b : (k / 32 == 2) = true := beq_iff_eq.mpr hq
        simp only [hq_b, ↓reduceIte] at hur ⊢
        obtain ⟨hu_lt1, hrec_eq1⟩ := exactVal_pbin_and_eq_one hur
        have hu_eq : rd0USc (t / 32) k 2 = ((32 * (t / 32) + k % 32 : Nat) : ℤ) := rd0USc_eq_self (t / 32) k 2 hw_lt hkM hq
        have hu_gt : exactVal envK M₀ (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (Numerics.t_54) (SymTerm.const 127)) = some (.int 0) := by
          have h := exactVal_setp_s32 (c := .gt) (by rw [hu_eq] at hu_sc_2; exact hu_sc_2) (exactVal_const envK M₀ 127)
            (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
          simpa only [Cmp.eval, decide_eq_true_eq, show ¬ ((127 : ℤ) < ((32 * (t / 32) + k % 32 : Nat) : ℤ)) by omega, ↓reduceIte] using h
        have hsp_eq : rd0SpVal (t / 32) k 2 = (k : ℤ) := rd0SpVal_eq_self (t / 32) k 2 hw_lt hkM hq
        have hcmp0 : exactVal envK M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_56) (SymTerm.const 64)) (.var (.param 444 .w32))) = some (.int 0) := by
          rw [hsp_eq] at hcmp_sc_2; simpa [show ¬ ((sz.Nsplit : ℤ) ≤ (k : ℤ)) by omega] using hcmp_sc_2
        exact exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_app1_int rfl (exactVal_pbin_or_00 hu_gt hcmp0) rfl) hu_lt1) hrec_eq1
      · have hq_b : (k / 32 == 2) = false := beq_eq_false_iff_ne.mpr hq
        simp only [hq_b, Bool.false_eq_true, ↓reduceIte] at hur ⊢
        exact exactVal_sc_hit_zero
          (isIntVal_pnot (isIntVal_pbin (isIntVal_setp ⟨_, hu_sc_2⟩ ⟨_, exactVal_const envK M₀ 127⟩) ⟨_, hcmp_sc_2⟩))
          ⟨_, hu_lt⟩ ⟨_, hrec⟩ hur
  have heq_lse_2 : exactVal envK M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) Numerics.t_25 (.var .tid)) =
      some (.int (if rd0ULse (t / 32) k 2 = (t : ℤ) then 1 else 0)) := by
    have hb := rd0ULse_bounds (t / 32) k 2 hw_lt hkM (by decide)
    have h := exactVal_setp_s64 (c := .eq) hu_lse_2 htid_ex hb.1 hb.2 (Nat.cast_nonneg _) (by omega)
    simpa only [Cmp.eval, decide_eq_true_eq] using h
  have h_lse_eqt_2 : exactVal envK M₀ Numerics.t_28 =
      some (.int (if (rd0ULse (t / 32) k 2 = (t : ℤ)) ∧ (k / 32 == 2) = true then 1 else 0)) := by
    refine exactVal_app2_int rfl heq_lse_2 hhit_lse_2 ?_
    by_cases h1 : rd0ULse (t / 32) k 2 = (t : ℤ) <;> cases h2 : (k / 32 == 2) <;> simp [h1, h2, Fn2.eval]
  have h_lse_or_2 : exactVal envK M₀ Numerics.t_29 = some (.int (if k / 32 == 2 then 1 else 0)) := by
    refine exactVal_app2_int rfl hhit_lse_2 h_lse_eqt_2 ?_
    by_cases h1 : rd0ULse (t / 32) k 2 = (t : ℤ) <;> cases h2 : (k / 32 == 2) <;> simp [h1, h2, Fn2.eval]
  have h_lse_pnot_2 : exactVal envK M₀ Numerics.t_30 = some (.int (if k / 32 == 2 then 0 else 1)) := by
    refine exactVal_app1_int rfl h_lse_or_2 ?_; cases (k / 32 == 2) <;> rfl
  have h_lse_oeq_2 : exactVal envK M₀ Numerics.t_76 = some (.int 0) := by
    refine exactVal_app2_int rfl h_lse_eqt_2 (exactVal_app1_int rfl hhit_lse_2 (r := if k / 32 == 2 then 0 else 1) (by cases (k / 32 == 2) <;> rfl)) ?_
    by_cases h1 : rd0ULse (t / 32) k 2 = (t : ℤ) <;> cases h2 : (k / 32 == 2) <;> simp [h1, h2, Fn2.eval]
  have heq_sc_2 : exactVal envK M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) Numerics.t_54 (.var .tid)) =
      some (.int (if rd0USc (t / 32) k 2 = (t : ℤ) then 1 else 0)) := by
    have hb := rd0USc_bounds (t / 32) k 2 hw_lt hkM (by decide)
    have h := exactVal_setp_s64 (c := .eq) hu_sc_2 htid_ex hb.1 hb.2 (Nat.cast_nonneg _) (by omega)
    simpa only [Cmp.eval, decide_eq_true_eq] using h
  have h_sc_eqt_2 : exactVal envK M₀ Numerics.t_58 =
      some (.int (if (rd0USc (t / 32) k 2 = (t : ℤ)) ∧ (k / 32 == 2) = true then 1 else 0)) := by
    refine exactVal_app2_int rfl heq_sc_2 hhit_sc_2 ?_
    by_cases h1 : rd0USc (t / 32) k 2 = (t : ℤ) <;> cases h2 : (k / 32 == 2) <;> simp [h1, h2, Fn2.eval]
  have h_sc_or_2 : exactVal envK M₀ Numerics.t_59 = some (.int (if k / 32 == 2 then 1 else 0)) := by
    refine exactVal_app2_int rfl hhit_sc_2 h_sc_eqt_2 ?_
    by_cases h1 : rd0USc (t / 32) k 2 = (t : ℤ) <;> cases h2 : (k / 32 == 2) <;> simp [h1, h2, Fn2.eval]
  have h_sc_pnot_2 : exactVal envK M₀ Numerics.t_60 = some (.int (if k / 32 == 2 then 0 else 1)) := by
    refine exactVal_app1_int rfl h_sc_or_2 ?_; cases (k / 32 == 2) <;> rfl
  have h_sc_or2_2 : exactVal envK M₀ Numerics.t_83 = some (.int (if k / 32 == 2 then 1 else 0)) := by
    have h_and : exactVal envK M₀ (.app2 (.pbin .and) Numerics.t_58 (.app1 .pnot Numerics.t_57)) = some (.int 0) := by
      refine exactVal_app2_int rfl h_sc_eqt_2 (exactVal_app1_int rfl hhit_sc_2 (r := if k / 32 == 2 then 0 else 1) (by cases (k / 32 == 2) <;> rfl)) ?_
      by_cases h1 : rd0USc (t / 32) k 2 = (t : ℤ) <;> cases h2 : (k / 32 == 2) <;> simp [h1, h2, Fn2.eval]
    refine exactVal_app2_int rfl h_and hhit_sc_2 ?_
    cases (k / 32 == 2) <;> rfl
  have hsp_3 : exactVal envK M₀ (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_63) (SymTerm.const 96)) = some (.int (rd0SpVal (t / 32) k 3)) := by
    let ovU1 (w0 k0 : Nat) (x : SymTerm) : Option ℤ :=
      if symEq x Numerics.t_61 then some (rd0USc w0 k0 3) else none
    have hchk : ((List.range 4).all fun w0 => (List.range 128).all fun k0 =>
        evalPureIntOver (fun _ => none) (ovU1 w0 k0) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_63) (SymTerm.const 96)) == some (rd0SpVal w0 k0 3)) = true := by decide
    exact exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) (fun _ _ h => by cases h)
      (fun x z hx => by dsimp only [ovU1] at hx; split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact hu_sc_3)
      (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk (t / 32) (List.mem_range.mpr hw_lt)) k (List.mem_range.mpr hkM)))
  have hhit_lse_3 : exactVal envK M₀ Numerics.t_36 = some (.int (if k / 32 == 3 then 1 else 0)) := by
    exact exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) (fun _ _ h => by cases h)
      (fun x z hx => by
        dsimp only [rd0OvL_3] at hx
        by_cases h1 : symEq x Numerics.t_34 = true
        · simp only [h1, ↓reduceIte, Option.some.injEq] at hx; subst hx; rw [symEq_eq h1]; exact hu_lse_3
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
          split_ifs at hx with h2; cases hx; rw [symEq_eq h2]; exact ht_addr)
      (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp rd0_lse_hit_chk_3 (t / 32) (List.mem_range.mpr hw_lt)) k (List.mem_range.mpr hkM)))
  have hcmp_sc_3 : exactVal envK M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_63) (SymTerm.const 96)) (.var (.param 444 .w32))) = some (.int (if (sz.Nsplit : ℤ) ≤ rd0SpVal (t / 32) k 3 then 1 else 0)) := by
    have hsp_b := rd0SpVal_bounds (t / 32) k 3 hw_lt hkM (by decide)
    have h := exactVal_setp_s32 (c := .ge) hsp_3 h444 hsp_b.1 hsp_b.2 (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
    simpa only [Cmp.eval, decide_eq_true_eq] using h
  have hhit_sc_3 : exactVal envK M₀ Numerics.t_64 = some (.int (if k / 32 == 3 then 1 else 0)) := by
    have hu_lt : exactVal envK M₀ (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (Numerics.t_61) (SymTerm.const 128)) = some (.int (if rd0USc (t / 32) k 3 < 128 then 1 else 0)) := by
      refine exactVal_app2_int rfl hu_sc_3 (exactVal_const envK M₀ 128) ?_
      simp only [Fn2.eval, ITy.read, reduceCtorEq, ↓reduceIte, Cmp.eval, decide_eq_true_eq]
    have hcs := List.all_eq_true.mp (List.all_eq_true.mp rd0_sc_rec_chk_3 (t / 32) (List.mem_range.mpr hw_lt)) k (List.mem_range.mpr hkM)
    cases hrec_ev : evalPureIntOver (fun _ => none) (rd0OvS_3 (t / 32) k) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (Numerics.t_63) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (Numerics.t_62) (SymTerm.const 5)) (SymTerm.const 2))) (SymTerm.const 1920)) (Numerics.t_4)) with
    | none => simp [hrec_ev] at hcs
    | some vr =>
      rw [hrec_ev] at hcs
      have hcs_eq := beq_iff_eq.mp hcs
      have hrec := exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) (fun _ _ h => by cases h)
        (fun x z hx => by
          dsimp only [rd0OvS_3] at hx
          by_cases h1 : symEq x Numerics.t_61 = true
          · simp only [h1, ↓reduceIte, Option.some.injEq] at hx; subst hx; rw [symEq_eq h1]; exact hu_sc_3
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hx
            split_ifs at hx with h2; cases hx; rw [symEq_eq h2]; exact ht_addr)
        hrec_ev
      have hur : exactVal envK M₀ (.app2 (.pbin .and) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (Numerics.t_61) (SymTerm.const 128)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (Numerics.t_63) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (Numerics.t_62) (SymTerm.const 5)) (SymTerm.const 2))) (SymTerm.const 1920)) (Numerics.t_4))) = some (.int (if k / 32 == 3 then 1 else 0)) := by
        refine exactVal_app2_int rfl hu_lt hrec ?_
        rw [← hcs_eq]
        by_cases h1 : rd0USc (t / 32) k 3 < 128 <;> cases h2 : (vr == 1) <;> simp [h1, h2, Fn2.eval]
      by_cases hq : k / 32 = 3
      · have hq_b : (k / 32 == 3) = true := beq_iff_eq.mpr hq
        simp only [hq_b, ↓reduceIte] at hur ⊢
        obtain ⟨hu_lt1, hrec_eq1⟩ := exactVal_pbin_and_eq_one hur
        have hu_eq : rd0USc (t / 32) k 3 = ((32 * (t / 32) + k % 32 : Nat) : ℤ) := rd0USc_eq_self (t / 32) k 3 hw_lt hkM hq
        have hu_gt : exactVal envK M₀ (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (Numerics.t_61) (SymTerm.const 127)) = some (.int 0) := by
          have h := exactVal_setp_s32 (c := .gt) (by rw [hu_eq] at hu_sc_3; exact hu_sc_3) (exactVal_const envK M₀ 127)
            (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
          simpa only [Cmp.eval, decide_eq_true_eq, show ¬ ((127 : ℤ) < ((32 * (t / 32) + k % 32 : Nat) : ℤ)) by omega, ↓reduceIte] using h
        have hsp_eq : rd0SpVal (t / 32) k 3 = (k : ℤ) := rd0SpVal_eq_self (t / 32) k 3 hw_lt hkM hq
        have hcmp0 : exactVal envK M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_63) (SymTerm.const 96)) (.var (.param 444 .w32))) = some (.int 0) := by
          rw [hsp_eq] at hcmp_sc_3; simpa [show ¬ ((sz.Nsplit : ℤ) ≤ (k : ℤ)) by omega] using hcmp_sc_3
        exact exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_app1_int rfl (exactVal_pbin_or_00 hu_gt hcmp0) rfl) hu_lt1) hrec_eq1
      · have hq_b : (k / 32 == 3) = false := beq_eq_false_iff_ne.mpr hq
        simp only [hq_b, Bool.false_eq_true, ↓reduceIte] at hur ⊢
        exact exactVal_sc_hit_zero
          (isIntVal_pnot (isIntVal_pbin (isIntVal_setp ⟨_, hu_sc_3⟩ ⟨_, exactVal_const envK M₀ 127⟩) ⟨_, hcmp_sc_3⟩))
          ⟨_, hu_lt⟩ ⟨_, hrec⟩ hur
  have heq_lse_3 : exactVal envK M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) Numerics.t_34 (.var .tid)) =
      some (.int (if rd0ULse (t / 32) k 3 = (t : ℤ) then 1 else 0)) := by
    have hb := rd0ULse_bounds (t / 32) k 3 hw_lt hkM (by decide)
    have h := exactVal_setp_s64 (c := .eq) hu_lse_3 htid_ex hb.1 hb.2 (Nat.cast_nonneg _) (by omega)
    simpa only [Cmp.eval, decide_eq_true_eq] using h
  have h_lse_eqt_3 : exactVal envK M₀ Numerics.t_37 =
      some (.int (if (rd0ULse (t / 32) k 3 = (t : ℤ)) ∧ (k / 32 == 3) = true then 1 else 0)) := by
    refine exactVal_app2_int rfl heq_lse_3 hhit_lse_3 ?_
    by_cases h1 : rd0ULse (t / 32) k 3 = (t : ℤ) <;> cases h2 : (k / 32 == 3) <;> simp [h1, h2, Fn2.eval]
  have h_lse_or_3 : exactVal envK M₀ Numerics.t_38 = some (.int (if k / 32 == 3 then 1 else 0)) := by
    refine exactVal_app2_int rfl hhit_lse_3 h_lse_eqt_3 ?_
    by_cases h1 : rd0ULse (t / 32) k 3 = (t : ℤ) <;> cases h2 : (k / 32 == 3) <;> simp [h1, h2, Fn2.eval]
  have h_lse_pnot_3 : exactVal envK M₀ Numerics.t_39 = some (.int (if k / 32 == 3 then 0 else 1)) := by
    refine exactVal_app1_int rfl h_lse_or_3 ?_; cases (k / 32 == 3) <;> rfl
  have h_lse_oeq_3 : exactVal envK M₀ Numerics.t_77 = some (.int 0) := by
    refine exactVal_app2_int rfl h_lse_eqt_3 (exactVal_app1_int rfl hhit_lse_3 (r := if k / 32 == 3 then 0 else 1) (by cases (k / 32 == 3) <;> rfl)) ?_
    by_cases h1 : rd0ULse (t / 32) k 3 = (t : ℤ) <;> cases h2 : (k / 32 == 3) <;> simp [h1, h2, Fn2.eval]
  have heq_sc_3 : exactVal envK M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) Numerics.t_61 (.var .tid)) =
      some (.int (if rd0USc (t / 32) k 3 = (t : ℤ) then 1 else 0)) := by
    have hb := rd0USc_bounds (t / 32) k 3 hw_lt hkM (by decide)
    have h := exactVal_setp_s64 (c := .eq) hu_sc_3 htid_ex hb.1 hb.2 (Nat.cast_nonneg _) (by omega)
    simpa only [Cmp.eval, decide_eq_true_eq] using h
  have h_sc_eqt_3 : exactVal envK M₀ Numerics.t_65 =
      some (.int (if (rd0USc (t / 32) k 3 = (t : ℤ)) ∧ (k / 32 == 3) = true then 1 else 0)) := by
    refine exactVal_app2_int rfl heq_sc_3 hhit_sc_3 ?_
    by_cases h1 : rd0USc (t / 32) k 3 = (t : ℤ) <;> cases h2 : (k / 32 == 3) <;> simp [h1, h2, Fn2.eval]
  have h_sc_or_3 : exactVal envK M₀ Numerics.t_66 = some (.int (if k / 32 == 3 then 1 else 0)) := by
    refine exactVal_app2_int rfl hhit_sc_3 h_sc_eqt_3 ?_
    by_cases h1 : rd0USc (t / 32) k 3 = (t : ℤ) <;> cases h2 : (k / 32 == 3) <;> simp [h1, h2, Fn2.eval]
  have h_sc_pnot_3 : exactVal envK M₀ Numerics.t_67 = some (.int (if k / 32 == 3 then 0 else 1)) := by
    refine exactVal_app1_int rfl h_sc_or_3 ?_; cases (k / 32 == 3) <;> rfl
  have h_sc_or2_3 : exactVal envK M₀ Numerics.t_86 = some (.int (if k / 32 == 3 then 1 else 0)) := by
    have h_and : exactVal envK M₀ (.app2 (.pbin .and) Numerics.t_65 (.app1 .pnot Numerics.t_64)) = some (.int 0) := by
      refine exactVal_app2_int rfl h_sc_eqt_3 (exactVal_app1_int rfl hhit_sc_3 (r := if k / 32 == 3 then 0 else 1) (by cases (k / 32 == 3) <;> rfl)) ?_
      by_cases h1 : rd0USc (t / 32) k 3 = (t : ℤ) <;> cases h2 : (k / 32 == 3) <;> simp [h1, h2, Fn2.eval]
    refine exactVal_app2_int rfl h_and hhit_sc_3 ?_
    cases (k / 32 == 3) <;> rfl
  change exactVal envK M₀ (.app3 .selp Numerics.t_68 _ (.app3 .selp Numerics.t_70 _ (.app3 .selp Numerics.t_71 _ (.app3 .selp Numerics.t_72 _ (.app3 .selp Numerics.t_78 Numerics.t_79 (.app3 .selp Numerics.t_81 Numerics.t_82 (.app3 .selp Numerics.t_84 Numerics.t_85 (.app3 .selp Numerics.t_87 Numerics.t_88 _)))))))) = _
  rcases (show k / 32 = 0 ∨ k / 32 = 1 ∨ k / 32 = 2 ∨ k / 32 = 3 by omega) with hq | hq | hq | hq
  · -- k / 32 = 0
    have hq : k / 32 = 0 := hq
    have hlh_0 : exactVal envK M₀ Numerics.t_10 = some (.int 1) := by simpa [hq] using hhit_lse_0
    have hlo_0 : exactVal envK M₀ Numerics.t_12 = some (.int 1) := by simpa [hq] using h_lse_or_0
    have hlp_0 : exactVal envK M₀ Numerics.t_69 = some (.int 0) := by simpa [hq] using h_lse_pnot_0
    have hsh_0 : exactVal envK M₀ Numerics.t_43 = some (.int 1) := by simpa [hq] using hhit_sc_0
    have hso_0 : exactVal envK M₀ Numerics.t_45 = some (.int 1) := by simpa [hq] using h_sc_or_0
    have hspn_0 : exactVal envK M₀ Numerics.t_46 = some (.int 0) := by simpa [hq] using h_sc_pnot_0
    have hso2_0 : exactVal envK M₀ Numerics.t_74 = some (.int 1) := by simpa [hq] using h_sc_or2_0
    have hlh_1 : exactVal envK M₀ Numerics.t_18 = some (.int 0) := by simpa [hq] using hhit_lse_1
    have hlo_1 : exactVal envK M₀ Numerics.t_20 = some (.int 0) := by simpa [hq] using h_lse_or_1
    have hlp_1 : exactVal envK M₀ Numerics.t_21 = some (.int 1) := by simpa [hq] using h_lse_pnot_1
    have hsh_1 : exactVal envK M₀ Numerics.t_50 = some (.int 0) := by simpa [hq] using hhit_sc_1
    have hso_1 : exactVal envK M₀ Numerics.t_52 = some (.int 0) := by simpa [hq] using h_sc_or_1
    have hspn_1 : exactVal envK M₀ Numerics.t_53 = some (.int 1) := by simpa [hq] using h_sc_pnot_1
    have hso2_1 : exactVal envK M₀ Numerics.t_80 = some (.int 0) := by simpa [hq] using h_sc_or2_1
    have hlh_2 : exactVal envK M₀ Numerics.t_27 = some (.int 0) := by simpa [hq] using hhit_lse_2
    have hlo_2 : exactVal envK M₀ Numerics.t_29 = some (.int 0) := by simpa [hq] using h_lse_or_2
    have hlp_2 : exactVal envK M₀ Numerics.t_30 = some (.int 1) := by simpa [hq] using h_lse_pnot_2
    have hsh_2 : exactVal envK M₀ Numerics.t_57 = some (.int 0) := by simpa [hq] using hhit_sc_2
    have hso_2 : exactVal envK M₀ Numerics.t_59 = some (.int 0) := by simpa [hq] using h_sc_or_2
    have hspn_2 : exactVal envK M₀ Numerics.t_60 = some (.int 1) := by simpa [hq] using h_sc_pnot_2
    have hso2_2 : exactVal envK M₀ Numerics.t_83 = some (.int 0) := by simpa [hq] using h_sc_or2_2
    have hlh_3 : exactVal envK M₀ Numerics.t_36 = some (.int 0) := by simpa [hq] using hhit_lse_3
    have hlo_3 : exactVal envK M₀ Numerics.t_38 = some (.int 0) := by simpa [hq] using h_lse_or_3
    have hlp_3 : exactVal envK M₀ Numerics.t_39 = some (.int 1) := by simpa [hq] using h_lse_pnot_3
    have hsh_3 : exactVal envK M₀ Numerics.t_64 = some (.int 0) := by simpa [hq] using hhit_sc_3
    have hso_3 : exactVal envK M₀ Numerics.t_66 = some (.int 0) := by simpa [hq] using h_sc_or_3
    have hspn_3 : exactVal envK M₀ Numerics.t_67 = some (.int 1) := by simpa [hq] using h_sc_pnot_3
    have hso2_3 : exactVal envK M₀ Numerics.t_86 = some (.int 0) := by simpa [hq] using h_sc_or2_3
    have hgd_lse_0 : exactVal envK M₀ Numerics.t_68 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0r (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, hlo_0⟩ ⟨_, hlp_1⟩) ⟨_, hlp_2⟩) ⟨_, hlp_3⟩) hspn_0) ⟨_, hspn_1⟩) ⟨_, hspn_2⟩) ⟨_, hspn_3⟩)
    have hgd_lse_1 : exactVal envK M₀ Numerics.t_70 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hlo_1 (isIntVal_pbin ⟨_, hlp_0⟩ (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_lse_1⟩))) ⟨_, hlp_2⟩) ⟨_, hlp_3⟩) ⟨_, hspn_0⟩) ⟨_, hspn_1⟩) ⟨_, hspn_2⟩) ⟨_, hspn_3⟩)
    have hgd_lse_2 : exactVal envK M₀ Numerics.t_71 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hlo_2 (isIntVal_pbin ⟨_, hlp_0⟩ (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_lse_2⟩))) (isIntVal_pbin ⟨_, hlp_1⟩ (isIntVal_setp ⟨_, hu_lse_1⟩ ⟨_, hu_lse_2⟩))) ⟨_, hlp_3⟩) ⟨_, hspn_0⟩) ⟨_, hspn_1⟩) ⟨_, hspn_2⟩) ⟨_, hspn_3⟩)
    have hgd_lse_3 : exactVal envK M₀ Numerics.t_72 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hlo_3 (isIntVal_pbin ⟨_, hlp_0⟩ (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_lse_3⟩))) (isIntVal_pbin ⟨_, hlp_1⟩ (isIntVal_setp ⟨_, hu_lse_1⟩ ⟨_, hu_lse_3⟩))) (isIntVal_pbin ⟨_, hlp_2⟩ (isIntVal_setp ⟨_, hu_lse_2⟩ ⟨_, hu_lse_3⟩))) ⟨_, hspn_0⟩) ⟨_, hspn_1⟩) ⟨_, hspn_2⟩) ⟨_, hspn_3⟩)
    have hgd_sc_0 : exactVal envK M₀ Numerics.t_78 = some (.int 1) := (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 hso_0 (exactVal_pbin_or_1r ⟨_, hlp_0⟩ (exactVal_pbin_or_1l (exactVal_pbin_or_1r (isIntVal_pbin ⟨_, h_lse_oeq_0⟩ ⟨_, hso2_0⟩) (exactVal_pbin_and_11 hlh_0 hso2_0)) (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_sc_0⟩)))) (exactVal_pbin_or_1l hlp_1 (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_1⟩ ⟨_, hso2_0⟩) (isIntVal_pbin ⟨_, hlh_1⟩ ⟨_, hso2_0⟩)) (isIntVal_setp ⟨_, hu_lse_1⟩ ⟨_, hu_sc_0⟩)))) (exactVal_pbin_or_1l hlp_2 (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_2⟩ ⟨_, hso2_0⟩) (isIntVal_pbin ⟨_, hlh_2⟩ ⟨_, hso2_0⟩)) (isIntVal_setp ⟨_, hu_lse_2⟩ ⟨_, hu_sc_0⟩)))) (exactVal_pbin_or_1l hlp_3 (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_3⟩ ⟨_, hso2_0⟩) (isIntVal_pbin ⟨_, hlh_3⟩ ⟨_, hso2_0⟩)) (isIntVal_setp ⟨_, hu_lse_3⟩ ⟨_, hu_sc_0⟩)))) hspn_1) hspn_2) hspn_3)
    rw [exactVal_selp_false hgd_lse_0 (by decide)]; rw [exactVal_selp_false hgd_lse_1 (by decide)]; rw [exactVal_selp_false hgd_lse_2 (by decide)]; rw [exactVal_selp_false hgd_lse_3 (by decide)]; rw [exactVal_selp_true hgd_sc_0]
    have hu_eq : rd0USc (t / 32) k 0 = ((32 * (t / 32) + k % 32 : Nat) : ℤ) := rd0USc_eq_self (t / 32) k 0 hw_lt hkM hq
    rw [hu_eq] at hu_sc_0
    have hrd := exactVal_readOf (d := Numerics.rd_9) (tTerm := Numerics.t_40) (kTerm := .var (.iter 0))
      (tv := ((32 * (t / 32) + k % 32 : Nat) : ℤ)) (kv := (k : ℤ))
      hruns ((EnvGlobalAgree.refl env).envAt 0 t k)
      (List.mem_of_getElem? (i := 9) rfl) hu_sc_0 (by rw [exactVal_var]; simp [envK, envAt])
    dsimp only [Numerics.rd_9] at hrd
    change exactVal envK M₀ (.app2 (.readOf 0 480 0) Numerics.t_40 (.var (.iter 0))) = _
    rw [hrd]
    have htv_lt : 32 * (t / 32) + k % 32 < 128 := by omega
    have hdiv : (32 * (t / 32) + k % 32) / 32 = t / 32 := by omega
    have hmod : (32 * (t / 32) + k % 32) % 32 = k % 32 := by omega
    have hev := (eval_lse_and_scale (tv := 32 * (t / 32) + k % 32) (kv := k) cf hsafe hL hM hspec hpre hcuts hcx hcy hcz htv_lt hbase hruns).2.1 (by omega)
    change exactVal _ M₀ Numerics.t_314 = _
    rw [hev]
    refine congrArg (fun x : ℝ => some (Val.num .fp32 (x : ExtReal ℝ))) ?_
    congr 1
    · exact Fin.ext (by dsimp only; omega)
    · exact Fin.ext (by dsimp only; omega)
  · -- k / 32 = 1
    have hq : k / 32 = 1 := hq
    have hlh_0 : exactVal envK M₀ Numerics.t_10 = some (.int 0) := by simpa [hq] using hhit_lse_0
    have hlo_0 : exactVal envK M₀ Numerics.t_12 = some (.int 0) := by simpa [hq] using h_lse_or_0
    have hlp_0 : exactVal envK M₀ Numerics.t_69 = some (.int 1) := by simpa [hq] using h_lse_pnot_0
    have hsh_0 : exactVal envK M₀ Numerics.t_43 = some (.int 0) := by simpa [hq] using hhit_sc_0
    have hso_0 : exactVal envK M₀ Numerics.t_45 = some (.int 0) := by simpa [hq] using h_sc_or_0
    have hspn_0 : exactVal envK M₀ Numerics.t_46 = some (.int 1) := by simpa [hq] using h_sc_pnot_0
    have hso2_0 : exactVal envK M₀ Numerics.t_74 = some (.int 0) := by simpa [hq] using h_sc_or2_0
    have hlh_1 : exactVal envK M₀ Numerics.t_18 = some (.int 1) := by simpa [hq] using hhit_lse_1
    have hlo_1 : exactVal envK M₀ Numerics.t_20 = some (.int 1) := by simpa [hq] using h_lse_or_1
    have hlp_1 : exactVal envK M₀ Numerics.t_21 = some (.int 0) := by simpa [hq] using h_lse_pnot_1
    have hsh_1 : exactVal envK M₀ Numerics.t_50 = some (.int 1) := by simpa [hq] using hhit_sc_1
    have hso_1 : exactVal envK M₀ Numerics.t_52 = some (.int 1) := by simpa [hq] using h_sc_or_1
    have hspn_1 : exactVal envK M₀ Numerics.t_53 = some (.int 0) := by simpa [hq] using h_sc_pnot_1
    have hso2_1 : exactVal envK M₀ Numerics.t_80 = some (.int 1) := by simpa [hq] using h_sc_or2_1
    have hlh_2 : exactVal envK M₀ Numerics.t_27 = some (.int 0) := by simpa [hq] using hhit_lse_2
    have hlo_2 : exactVal envK M₀ Numerics.t_29 = some (.int 0) := by simpa [hq] using h_lse_or_2
    have hlp_2 : exactVal envK M₀ Numerics.t_30 = some (.int 1) := by simpa [hq] using h_lse_pnot_2
    have hsh_2 : exactVal envK M₀ Numerics.t_57 = some (.int 0) := by simpa [hq] using hhit_sc_2
    have hso_2 : exactVal envK M₀ Numerics.t_59 = some (.int 0) := by simpa [hq] using h_sc_or_2
    have hspn_2 : exactVal envK M₀ Numerics.t_60 = some (.int 1) := by simpa [hq] using h_sc_pnot_2
    have hso2_2 : exactVal envK M₀ Numerics.t_83 = some (.int 0) := by simpa [hq] using h_sc_or2_2
    have hlh_3 : exactVal envK M₀ Numerics.t_36 = some (.int 0) := by simpa [hq] using hhit_lse_3
    have hlo_3 : exactVal envK M₀ Numerics.t_38 = some (.int 0) := by simpa [hq] using h_lse_or_3
    have hlp_3 : exactVal envK M₀ Numerics.t_39 = some (.int 1) := by simpa [hq] using h_lse_pnot_3
    have hsh_3 : exactVal envK M₀ Numerics.t_64 = some (.int 0) := by simpa [hq] using hhit_sc_3
    have hso_3 : exactVal envK M₀ Numerics.t_66 = some (.int 0) := by simpa [hq] using h_sc_or_3
    have hspn_3 : exactVal envK M₀ Numerics.t_67 = some (.int 1) := by simpa [hq] using h_sc_pnot_3
    have hso2_3 : exactVal envK M₀ Numerics.t_86 = some (.int 0) := by simpa [hq] using h_sc_or2_3
    have hgd_lse_0 : exactVal envK M₀ Numerics.t_68 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hlo_0 ⟨_, hlp_1⟩) ⟨_, hlp_2⟩) ⟨_, hlp_3⟩) ⟨_, hspn_0⟩) ⟨_, hspn_1⟩) ⟨_, hspn_2⟩) ⟨_, hspn_3⟩)
    have hgd_lse_1 : exactVal envK M₀ Numerics.t_70 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0r (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, hlo_1⟩ (isIntVal_pbin ⟨_, hlp_0⟩ (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_lse_1⟩))) ⟨_, hlp_2⟩) ⟨_, hlp_3⟩) ⟨_, hspn_0⟩) hspn_1) ⟨_, hspn_2⟩) ⟨_, hspn_3⟩)
    have hgd_lse_2 : exactVal envK M₀ Numerics.t_71 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hlo_2 (isIntVal_pbin ⟨_, hlp_0⟩ (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_lse_2⟩))) (isIntVal_pbin ⟨_, hlp_1⟩ (isIntVal_setp ⟨_, hu_lse_1⟩ ⟨_, hu_lse_2⟩))) ⟨_, hlp_3⟩) ⟨_, hspn_0⟩) ⟨_, hspn_1⟩) ⟨_, hspn_2⟩) ⟨_, hspn_3⟩)
    have hgd_lse_3 : exactVal envK M₀ Numerics.t_72 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hlo_3 (isIntVal_pbin ⟨_, hlp_0⟩ (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_lse_3⟩))) (isIntVal_pbin ⟨_, hlp_1⟩ (isIntVal_setp ⟨_, hu_lse_1⟩ ⟨_, hu_lse_3⟩))) (isIntVal_pbin ⟨_, hlp_2⟩ (isIntVal_setp ⟨_, hu_lse_2⟩ ⟨_, hu_lse_3⟩))) ⟨_, hspn_0⟩) ⟨_, hspn_1⟩) ⟨_, hspn_2⟩) ⟨_, hspn_3⟩)
    have hgd_sc_0 : exactVal envK M₀ Numerics.t_78 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hso_0 (isIntVal_pbin ⟨_, hlp_0⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_0⟩ ⟨_, hso2_0⟩) (isIntVal_pbin ⟨_, hlh_0⟩ ⟨_, hso2_0⟩)) (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_sc_0⟩)))) (isIntVal_pbin ⟨_, hlp_1⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_1⟩ ⟨_, hso2_0⟩) (isIntVal_pbin ⟨_, hlh_1⟩ ⟨_, hso2_0⟩)) (isIntVal_setp ⟨_, hu_lse_1⟩ ⟨_, hu_sc_0⟩)))) (isIntVal_pbin ⟨_, hlp_2⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_2⟩ ⟨_, hso2_0⟩) (isIntVal_pbin ⟨_, hlh_2⟩ ⟨_, hso2_0⟩)) (isIntVal_setp ⟨_, hu_lse_2⟩ ⟨_, hu_sc_0⟩)))) (isIntVal_pbin ⟨_, hlp_3⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_3⟩ ⟨_, hso2_0⟩) (isIntVal_pbin ⟨_, hlh_3⟩ ⟨_, hso2_0⟩)) (isIntVal_setp ⟨_, hu_lse_3⟩ ⟨_, hu_sc_0⟩)))) ⟨_, hspn_1⟩) ⟨_, hspn_2⟩) ⟨_, hspn_3⟩)
    have hgd_sc_1 : exactVal envK M₀ Numerics.t_81 = some (.int 1) := (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 hso_1 (exactVal_pbin_or_1l hlp_0 (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_0⟩ ⟨_, hso2_1⟩) (isIntVal_pbin ⟨_, hlh_0⟩ ⟨_, hso2_1⟩)) (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_sc_1⟩)))) (exactVal_pbin_or_1r ⟨_, hlp_1⟩ (exactVal_pbin_or_1l (exactVal_pbin_or_1r (isIntVal_pbin ⟨_, h_lse_oeq_1⟩ ⟨_, hso2_1⟩) (exactVal_pbin_and_11 hlh_1 hso2_1)) (isIntVal_setp ⟨_, hu_lse_1⟩ ⟨_, hu_sc_1⟩)))) (exactVal_pbin_or_1l hlp_2 (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_2⟩ ⟨_, hso2_1⟩) (isIntVal_pbin ⟨_, hlh_2⟩ ⟨_, hso2_1⟩)) (isIntVal_setp ⟨_, hu_lse_2⟩ ⟨_, hu_sc_1⟩)))) (exactVal_pbin_or_1l hlp_3 (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_3⟩ ⟨_, hso2_1⟩) (isIntVal_pbin ⟨_, hlh_3⟩ ⟨_, hso2_1⟩)) (isIntVal_setp ⟨_, hu_lse_3⟩ ⟨_, hu_sc_1⟩)))) (exactVal_pbin_or_1l hspn_0 (isIntVal_setp ⟨_, hu_sc_0⟩ ⟨_, hu_sc_1⟩))) hspn_2) hspn_3)
    rw [exactVal_selp_false hgd_lse_0 (by decide)]; rw [exactVal_selp_false hgd_lse_1 (by decide)]; rw [exactVal_selp_false hgd_lse_2 (by decide)]; rw [exactVal_selp_false hgd_lse_3 (by decide)]; rw [exactVal_selp_false hgd_sc_0 (by decide)]; rw [exactVal_selp_true hgd_sc_1]
    have hu_eq : rd0USc (t / 32) k 1 = ((32 * (t / 32) + k % 32 : Nat) : ℤ) := rd0USc_eq_self (t / 32) k 1 hw_lt hkM hq
    rw [hu_eq] at hu_sc_1
    have hrd := exactVal_readOf (d := Numerics.rd_10) (tTerm := Numerics.t_47) (kTerm := .var (.iter 0))
      (tv := ((32 * (t / 32) + k % 32 : Nat) : ℤ)) (kv := (k : ℤ))
      hruns ((EnvGlobalAgree.refl env).envAt 0 t k)
      (List.mem_of_getElem? (i := 10) rfl) hu_sc_1 (by rw [exactVal_var]; simp [envK, envAt])
    dsimp only [Numerics.rd_10] at hrd
    change exactVal envK M₀ (.app2 (.readOf 0 488 0) Numerics.t_47 (.var (.iter 0))) = _
    rw [hrd]
    have htv_lt : 32 * (t / 32) + k % 32 < 128 := by omega
    have hdiv : (32 * (t / 32) + k % 32) / 32 = t / 32 := by omega
    have hmod : (32 * (t / 32) + k % 32) % 32 = k % 32 := by omega
    have hev := (eval_lse_and_scale (tv := 32 * (t / 32) + k % 32) (kv := k) cf hsafe hL hM hspec hpre hcuts hcx hcy hcz htv_lt hbase hruns).2.2.1 (by omega)
    change exactVal _ M₀ Numerics.t_315 = _
    rw [hev]
    refine congrArg (fun x : ℝ => some (Val.num .fp32 (x : ExtReal ℝ))) ?_
    congr 1
    · exact Fin.ext (by dsimp only; omega)
    · exact Fin.ext (by dsimp only; omega)
  · -- k / 32 = 2
    have hq : k / 32 = 2 := hq
    have hlh_0 : exactVal envK M₀ Numerics.t_10 = some (.int 0) := by simpa [hq] using hhit_lse_0
    have hlo_0 : exactVal envK M₀ Numerics.t_12 = some (.int 0) := by simpa [hq] using h_lse_or_0
    have hlp_0 : exactVal envK M₀ Numerics.t_69 = some (.int 1) := by simpa [hq] using h_lse_pnot_0
    have hsh_0 : exactVal envK M₀ Numerics.t_43 = some (.int 0) := by simpa [hq] using hhit_sc_0
    have hso_0 : exactVal envK M₀ Numerics.t_45 = some (.int 0) := by simpa [hq] using h_sc_or_0
    have hspn_0 : exactVal envK M₀ Numerics.t_46 = some (.int 1) := by simpa [hq] using h_sc_pnot_0
    have hso2_0 : exactVal envK M₀ Numerics.t_74 = some (.int 0) := by simpa [hq] using h_sc_or2_0
    have hlh_1 : exactVal envK M₀ Numerics.t_18 = some (.int 0) := by simpa [hq] using hhit_lse_1
    have hlo_1 : exactVal envK M₀ Numerics.t_20 = some (.int 0) := by simpa [hq] using h_lse_or_1
    have hlp_1 : exactVal envK M₀ Numerics.t_21 = some (.int 1) := by simpa [hq] using h_lse_pnot_1
    have hsh_1 : exactVal envK M₀ Numerics.t_50 = some (.int 0) := by simpa [hq] using hhit_sc_1
    have hso_1 : exactVal envK M₀ Numerics.t_52 = some (.int 0) := by simpa [hq] using h_sc_or_1
    have hspn_1 : exactVal envK M₀ Numerics.t_53 = some (.int 1) := by simpa [hq] using h_sc_pnot_1
    have hso2_1 : exactVal envK M₀ Numerics.t_80 = some (.int 0) := by simpa [hq] using h_sc_or2_1
    have hlh_2 : exactVal envK M₀ Numerics.t_27 = some (.int 1) := by simpa [hq] using hhit_lse_2
    have hlo_2 : exactVal envK M₀ Numerics.t_29 = some (.int 1) := by simpa [hq] using h_lse_or_2
    have hlp_2 : exactVal envK M₀ Numerics.t_30 = some (.int 0) := by simpa [hq] using h_lse_pnot_2
    have hsh_2 : exactVal envK M₀ Numerics.t_57 = some (.int 1) := by simpa [hq] using hhit_sc_2
    have hso_2 : exactVal envK M₀ Numerics.t_59 = some (.int 1) := by simpa [hq] using h_sc_or_2
    have hspn_2 : exactVal envK M₀ Numerics.t_60 = some (.int 0) := by simpa [hq] using h_sc_pnot_2
    have hso2_2 : exactVal envK M₀ Numerics.t_83 = some (.int 1) := by simpa [hq] using h_sc_or2_2
    have hlh_3 : exactVal envK M₀ Numerics.t_36 = some (.int 0) := by simpa [hq] using hhit_lse_3
    have hlo_3 : exactVal envK M₀ Numerics.t_38 = some (.int 0) := by simpa [hq] using h_lse_or_3
    have hlp_3 : exactVal envK M₀ Numerics.t_39 = some (.int 1) := by simpa [hq] using h_lse_pnot_3
    have hsh_3 : exactVal envK M₀ Numerics.t_64 = some (.int 0) := by simpa [hq] using hhit_sc_3
    have hso_3 : exactVal envK M₀ Numerics.t_66 = some (.int 0) := by simpa [hq] using h_sc_or_3
    have hspn_3 : exactVal envK M₀ Numerics.t_67 = some (.int 1) := by simpa [hq] using h_sc_pnot_3
    have hso2_3 : exactVal envK M₀ Numerics.t_86 = some (.int 0) := by simpa [hq] using h_sc_or2_3
    have hgd_lse_0 : exactVal envK M₀ Numerics.t_68 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hlo_0 ⟨_, hlp_1⟩) ⟨_, hlp_2⟩) ⟨_, hlp_3⟩) ⟨_, hspn_0⟩) ⟨_, hspn_1⟩) ⟨_, hspn_2⟩) ⟨_, hspn_3⟩)
    have hgd_lse_1 : exactVal envK M₀ Numerics.t_70 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hlo_1 (isIntVal_pbin ⟨_, hlp_0⟩ (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_lse_1⟩))) ⟨_, hlp_2⟩) ⟨_, hlp_3⟩) ⟨_, hspn_0⟩) ⟨_, hspn_1⟩) ⟨_, hspn_2⟩) ⟨_, hspn_3⟩)
    have hgd_lse_2 : exactVal envK M₀ Numerics.t_71 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0r (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, hlo_2⟩ (isIntVal_pbin ⟨_, hlp_0⟩ (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_lse_2⟩))) (isIntVal_pbin ⟨_, hlp_1⟩ (isIntVal_setp ⟨_, hu_lse_1⟩ ⟨_, hu_lse_2⟩))) ⟨_, hlp_3⟩) ⟨_, hspn_0⟩) ⟨_, hspn_1⟩) hspn_2) ⟨_, hspn_3⟩)
    have hgd_lse_3 : exactVal envK M₀ Numerics.t_72 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hlo_3 (isIntVal_pbin ⟨_, hlp_0⟩ (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_lse_3⟩))) (isIntVal_pbin ⟨_, hlp_1⟩ (isIntVal_setp ⟨_, hu_lse_1⟩ ⟨_, hu_lse_3⟩))) (isIntVal_pbin ⟨_, hlp_2⟩ (isIntVal_setp ⟨_, hu_lse_2⟩ ⟨_, hu_lse_3⟩))) ⟨_, hspn_0⟩) ⟨_, hspn_1⟩) ⟨_, hspn_2⟩) ⟨_, hspn_3⟩)
    have hgd_sc_0 : exactVal envK M₀ Numerics.t_78 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hso_0 (isIntVal_pbin ⟨_, hlp_0⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_0⟩ ⟨_, hso2_0⟩) (isIntVal_pbin ⟨_, hlh_0⟩ ⟨_, hso2_0⟩)) (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_sc_0⟩)))) (isIntVal_pbin ⟨_, hlp_1⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_1⟩ ⟨_, hso2_0⟩) (isIntVal_pbin ⟨_, hlh_1⟩ ⟨_, hso2_0⟩)) (isIntVal_setp ⟨_, hu_lse_1⟩ ⟨_, hu_sc_0⟩)))) (isIntVal_pbin ⟨_, hlp_2⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_2⟩ ⟨_, hso2_0⟩) (isIntVal_pbin ⟨_, hlh_2⟩ ⟨_, hso2_0⟩)) (isIntVal_setp ⟨_, hu_lse_2⟩ ⟨_, hu_sc_0⟩)))) (isIntVal_pbin ⟨_, hlp_3⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_3⟩ ⟨_, hso2_0⟩) (isIntVal_pbin ⟨_, hlh_3⟩ ⟨_, hso2_0⟩)) (isIntVal_setp ⟨_, hu_lse_3⟩ ⟨_, hu_sc_0⟩)))) ⟨_, hspn_1⟩) ⟨_, hspn_2⟩) ⟨_, hspn_3⟩)
    have hgd_sc_1 : exactVal envK M₀ Numerics.t_81 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hso_1 (isIntVal_pbin ⟨_, hlp_0⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_0⟩ ⟨_, hso2_1⟩) (isIntVal_pbin ⟨_, hlh_0⟩ ⟨_, hso2_1⟩)) (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_sc_1⟩)))) (isIntVal_pbin ⟨_, hlp_1⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_1⟩ ⟨_, hso2_1⟩) (isIntVal_pbin ⟨_, hlh_1⟩ ⟨_, hso2_1⟩)) (isIntVal_setp ⟨_, hu_lse_1⟩ ⟨_, hu_sc_1⟩)))) (isIntVal_pbin ⟨_, hlp_2⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_2⟩ ⟨_, hso2_1⟩) (isIntVal_pbin ⟨_, hlh_2⟩ ⟨_, hso2_1⟩)) (isIntVal_setp ⟨_, hu_lse_2⟩ ⟨_, hu_sc_1⟩)))) (isIntVal_pbin ⟨_, hlp_3⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_3⟩ ⟨_, hso2_1⟩) (isIntVal_pbin ⟨_, hlh_3⟩ ⟨_, hso2_1⟩)) (isIntVal_setp ⟨_, hu_lse_3⟩ ⟨_, hu_sc_1⟩)))) (isIntVal_pbin ⟨_, hspn_0⟩ (isIntVal_setp ⟨_, hu_sc_0⟩ ⟨_, hu_sc_1⟩))) ⟨_, hspn_2⟩) ⟨_, hspn_3⟩)
    have hgd_sc_2 : exactVal envK M₀ Numerics.t_84 = some (.int 1) := (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 hso_2 (exactVal_pbin_or_1l hlp_0 (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_0⟩ ⟨_, hso2_2⟩) (isIntVal_pbin ⟨_, hlh_0⟩ ⟨_, hso2_2⟩)) (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_sc_2⟩)))) (exactVal_pbin_or_1l hlp_1 (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_1⟩ ⟨_, hso2_2⟩) (isIntVal_pbin ⟨_, hlh_1⟩ ⟨_, hso2_2⟩)) (isIntVal_setp ⟨_, hu_lse_1⟩ ⟨_, hu_sc_2⟩)))) (exactVal_pbin_or_1r ⟨_, hlp_2⟩ (exactVal_pbin_or_1l (exactVal_pbin_or_1r (isIntVal_pbin ⟨_, h_lse_oeq_2⟩ ⟨_, hso2_2⟩) (exactVal_pbin_and_11 hlh_2 hso2_2)) (isIntVal_setp ⟨_, hu_lse_2⟩ ⟨_, hu_sc_2⟩)))) (exactVal_pbin_or_1l hlp_3 (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_3⟩ ⟨_, hso2_2⟩) (isIntVal_pbin ⟨_, hlh_3⟩ ⟨_, hso2_2⟩)) (isIntVal_setp ⟨_, hu_lse_3⟩ ⟨_, hu_sc_2⟩)))) (exactVal_pbin_or_1l hspn_0 (isIntVal_setp ⟨_, hu_sc_0⟩ ⟨_, hu_sc_2⟩))) (exactVal_pbin_or_1l hspn_1 (isIntVal_setp ⟨_, hu_sc_1⟩ ⟨_, hu_sc_2⟩))) hspn_3)
    rw [exactVal_selp_false hgd_lse_0 (by decide)]; rw [exactVal_selp_false hgd_lse_1 (by decide)]; rw [exactVal_selp_false hgd_lse_2 (by decide)]; rw [exactVal_selp_false hgd_lse_3 (by decide)]; rw [exactVal_selp_false hgd_sc_0 (by decide)]; rw [exactVal_selp_false hgd_sc_1 (by decide)]; rw [exactVal_selp_true hgd_sc_2]
    have hu_eq : rd0USc (t / 32) k 2 = ((32 * (t / 32) + k % 32 : Nat) : ℤ) := rd0USc_eq_self (t / 32) k 2 hw_lt hkM hq
    rw [hu_eq] at hu_sc_2
    have hrd := exactVal_readOf (d := Numerics.rd_11) (tTerm := Numerics.t_54) (kTerm := .var (.iter 0))
      (tv := ((32 * (t / 32) + k % 32 : Nat) : ℤ)) (kv := (k : ℤ))
      hruns ((EnvGlobalAgree.refl env).envAt 0 t k)
      (List.mem_of_getElem? (i := 11) rfl) hu_sc_2 (by rw [exactVal_var]; simp [envK, envAt])
    dsimp only [Numerics.rd_11] at hrd
    change exactVal envK M₀ (.app2 (.readOf 0 496 0) Numerics.t_54 (.var (.iter 0))) = _
    rw [hrd]
    have htv_lt : 32 * (t / 32) + k % 32 < 128 := by omega
    have hdiv : (32 * (t / 32) + k % 32) / 32 = t / 32 := by omega
    have hmod : (32 * (t / 32) + k % 32) % 32 = k % 32 := by omega
    have hev := (eval_lse_and_scale (tv := 32 * (t / 32) + k % 32) (kv := k) cf hsafe hL hM hspec hpre hcuts hcx hcy hcz htv_lt hbase hruns).2.2.2.1 (by omega)
    change exactVal _ M₀ Numerics.t_316 = _
    rw [hev]
    refine congrArg (fun x : ℝ => some (Val.num .fp32 (x : ExtReal ℝ))) ?_
    congr 1
    · exact Fin.ext (by dsimp only; omega)
    · exact Fin.ext (by dsimp only; omega)
  · -- k / 32 = 3
    have hq : k / 32 = 3 := hq
    have hlh_0 : exactVal envK M₀ Numerics.t_10 = some (.int 0) := by simpa [hq] using hhit_lse_0
    have hlo_0 : exactVal envK M₀ Numerics.t_12 = some (.int 0) := by simpa [hq] using h_lse_or_0
    have hlp_0 : exactVal envK M₀ Numerics.t_69 = some (.int 1) := by simpa [hq] using h_lse_pnot_0
    have hsh_0 : exactVal envK M₀ Numerics.t_43 = some (.int 0) := by simpa [hq] using hhit_sc_0
    have hso_0 : exactVal envK M₀ Numerics.t_45 = some (.int 0) := by simpa [hq] using h_sc_or_0
    have hspn_0 : exactVal envK M₀ Numerics.t_46 = some (.int 1) := by simpa [hq] using h_sc_pnot_0
    have hso2_0 : exactVal envK M₀ Numerics.t_74 = some (.int 0) := by simpa [hq] using h_sc_or2_0
    have hlh_1 : exactVal envK M₀ Numerics.t_18 = some (.int 0) := by simpa [hq] using hhit_lse_1
    have hlo_1 : exactVal envK M₀ Numerics.t_20 = some (.int 0) := by simpa [hq] using h_lse_or_1
    have hlp_1 : exactVal envK M₀ Numerics.t_21 = some (.int 1) := by simpa [hq] using h_lse_pnot_1
    have hsh_1 : exactVal envK M₀ Numerics.t_50 = some (.int 0) := by simpa [hq] using hhit_sc_1
    have hso_1 : exactVal envK M₀ Numerics.t_52 = some (.int 0) := by simpa [hq] using h_sc_or_1
    have hspn_1 : exactVal envK M₀ Numerics.t_53 = some (.int 1) := by simpa [hq] using h_sc_pnot_1
    have hso2_1 : exactVal envK M₀ Numerics.t_80 = some (.int 0) := by simpa [hq] using h_sc_or2_1
    have hlh_2 : exactVal envK M₀ Numerics.t_27 = some (.int 0) := by simpa [hq] using hhit_lse_2
    have hlo_2 : exactVal envK M₀ Numerics.t_29 = some (.int 0) := by simpa [hq] using h_lse_or_2
    have hlp_2 : exactVal envK M₀ Numerics.t_30 = some (.int 1) := by simpa [hq] using h_lse_pnot_2
    have hsh_2 : exactVal envK M₀ Numerics.t_57 = some (.int 0) := by simpa [hq] using hhit_sc_2
    have hso_2 : exactVal envK M₀ Numerics.t_59 = some (.int 0) := by simpa [hq] using h_sc_or_2
    have hspn_2 : exactVal envK M₀ Numerics.t_60 = some (.int 1) := by simpa [hq] using h_sc_pnot_2
    have hso2_2 : exactVal envK M₀ Numerics.t_83 = some (.int 0) := by simpa [hq] using h_sc_or2_2
    have hlh_3 : exactVal envK M₀ Numerics.t_36 = some (.int 1) := by simpa [hq] using hhit_lse_3
    have hlo_3 : exactVal envK M₀ Numerics.t_38 = some (.int 1) := by simpa [hq] using h_lse_or_3
    have hlp_3 : exactVal envK M₀ Numerics.t_39 = some (.int 0) := by simpa [hq] using h_lse_pnot_3
    have hsh_3 : exactVal envK M₀ Numerics.t_64 = some (.int 1) := by simpa [hq] using hhit_sc_3
    have hso_3 : exactVal envK M₀ Numerics.t_66 = some (.int 1) := by simpa [hq] using h_sc_or_3
    have hspn_3 : exactVal envK M₀ Numerics.t_67 = some (.int 0) := by simpa [hq] using h_sc_pnot_3
    have hso2_3 : exactVal envK M₀ Numerics.t_86 = some (.int 1) := by simpa [hq] using h_sc_or2_3
    have hgd_lse_0 : exactVal envK M₀ Numerics.t_68 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hlo_0 ⟨_, hlp_1⟩) ⟨_, hlp_2⟩) ⟨_, hlp_3⟩) ⟨_, hspn_0⟩) ⟨_, hspn_1⟩) ⟨_, hspn_2⟩) ⟨_, hspn_3⟩)
    have hgd_lse_1 : exactVal envK M₀ Numerics.t_70 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hlo_1 (isIntVal_pbin ⟨_, hlp_0⟩ (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_lse_1⟩))) ⟨_, hlp_2⟩) ⟨_, hlp_3⟩) ⟨_, hspn_0⟩) ⟨_, hspn_1⟩) ⟨_, hspn_2⟩) ⟨_, hspn_3⟩)
    have hgd_lse_2 : exactVal envK M₀ Numerics.t_71 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hlo_2 (isIntVal_pbin ⟨_, hlp_0⟩ (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_lse_2⟩))) (isIntVal_pbin ⟨_, hlp_1⟩ (isIntVal_setp ⟨_, hu_lse_1⟩ ⟨_, hu_lse_2⟩))) ⟨_, hlp_3⟩) ⟨_, hspn_0⟩) ⟨_, hspn_1⟩) ⟨_, hspn_2⟩) ⟨_, hspn_3⟩)
    have hgd_lse_3 : exactVal envK M₀ Numerics.t_72 = some (.int 0) := (exactVal_pbin_and_0r (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, hlo_3⟩ (isIntVal_pbin ⟨_, hlp_0⟩ (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_lse_3⟩))) (isIntVal_pbin ⟨_, hlp_1⟩ (isIntVal_setp ⟨_, hu_lse_1⟩ ⟨_, hu_lse_3⟩))) (isIntVal_pbin ⟨_, hlp_2⟩ (isIntVal_setp ⟨_, hu_lse_2⟩ ⟨_, hu_lse_3⟩))) ⟨_, hspn_0⟩) ⟨_, hspn_1⟩) ⟨_, hspn_2⟩) hspn_3)
    have hgd_sc_0 : exactVal envK M₀ Numerics.t_78 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hso_0 (isIntVal_pbin ⟨_, hlp_0⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_0⟩ ⟨_, hso2_0⟩) (isIntVal_pbin ⟨_, hlh_0⟩ ⟨_, hso2_0⟩)) (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_sc_0⟩)))) (isIntVal_pbin ⟨_, hlp_1⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_1⟩ ⟨_, hso2_0⟩) (isIntVal_pbin ⟨_, hlh_1⟩ ⟨_, hso2_0⟩)) (isIntVal_setp ⟨_, hu_lse_1⟩ ⟨_, hu_sc_0⟩)))) (isIntVal_pbin ⟨_, hlp_2⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_2⟩ ⟨_, hso2_0⟩) (isIntVal_pbin ⟨_, hlh_2⟩ ⟨_, hso2_0⟩)) (isIntVal_setp ⟨_, hu_lse_2⟩ ⟨_, hu_sc_0⟩)))) (isIntVal_pbin ⟨_, hlp_3⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_3⟩ ⟨_, hso2_0⟩) (isIntVal_pbin ⟨_, hlh_3⟩ ⟨_, hso2_0⟩)) (isIntVal_setp ⟨_, hu_lse_3⟩ ⟨_, hu_sc_0⟩)))) ⟨_, hspn_1⟩) ⟨_, hspn_2⟩) ⟨_, hspn_3⟩)
    have hgd_sc_1 : exactVal envK M₀ Numerics.t_81 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hso_1 (isIntVal_pbin ⟨_, hlp_0⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_0⟩ ⟨_, hso2_1⟩) (isIntVal_pbin ⟨_, hlh_0⟩ ⟨_, hso2_1⟩)) (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_sc_1⟩)))) (isIntVal_pbin ⟨_, hlp_1⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_1⟩ ⟨_, hso2_1⟩) (isIntVal_pbin ⟨_, hlh_1⟩ ⟨_, hso2_1⟩)) (isIntVal_setp ⟨_, hu_lse_1⟩ ⟨_, hu_sc_1⟩)))) (isIntVal_pbin ⟨_, hlp_2⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_2⟩ ⟨_, hso2_1⟩) (isIntVal_pbin ⟨_, hlh_2⟩ ⟨_, hso2_1⟩)) (isIntVal_setp ⟨_, hu_lse_2⟩ ⟨_, hu_sc_1⟩)))) (isIntVal_pbin ⟨_, hlp_3⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_3⟩ ⟨_, hso2_1⟩) (isIntVal_pbin ⟨_, hlh_3⟩ ⟨_, hso2_1⟩)) (isIntVal_setp ⟨_, hu_lse_3⟩ ⟨_, hu_sc_1⟩)))) (isIntVal_pbin ⟨_, hspn_0⟩ (isIntVal_setp ⟨_, hu_sc_0⟩ ⟨_, hu_sc_1⟩))) ⟨_, hspn_2⟩) ⟨_, hspn_3⟩)
    have hgd_sc_2 : exactVal envK M₀ Numerics.t_84 = some (.int 0) := (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pbin_and_0l hso_2 (isIntVal_pbin ⟨_, hlp_0⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_0⟩ ⟨_, hso2_2⟩) (isIntVal_pbin ⟨_, hlh_0⟩ ⟨_, hso2_2⟩)) (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_sc_2⟩)))) (isIntVal_pbin ⟨_, hlp_1⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_1⟩ ⟨_, hso2_2⟩) (isIntVal_pbin ⟨_, hlh_1⟩ ⟨_, hso2_2⟩)) (isIntVal_setp ⟨_, hu_lse_1⟩ ⟨_, hu_sc_2⟩)))) (isIntVal_pbin ⟨_, hlp_2⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_2⟩ ⟨_, hso2_2⟩) (isIntVal_pbin ⟨_, hlh_2⟩ ⟨_, hso2_2⟩)) (isIntVal_setp ⟨_, hu_lse_2⟩ ⟨_, hu_sc_2⟩)))) (isIntVal_pbin ⟨_, hlp_3⟩ (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_3⟩ ⟨_, hso2_2⟩) (isIntVal_pbin ⟨_, hlh_3⟩ ⟨_, hso2_2⟩)) (isIntVal_setp ⟨_, hu_lse_3⟩ ⟨_, hu_sc_2⟩)))) (isIntVal_pbin ⟨_, hspn_0⟩ (isIntVal_setp ⟨_, hu_sc_0⟩ ⟨_, hu_sc_2⟩))) (isIntVal_pbin ⟨_, hspn_1⟩ (isIntVal_setp ⟨_, hu_sc_1⟩ ⟨_, hu_sc_2⟩))) ⟨_, hspn_3⟩)
    have hgd_sc_3 : exactVal envK M₀ Numerics.t_87 = some (.int 1) := (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pbin_and_11 hso_3 (exactVal_pbin_or_1l hlp_0 (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_0⟩ ⟨_, hso2_3⟩) (isIntVal_pbin ⟨_, hlh_0⟩ ⟨_, hso2_3⟩)) (isIntVal_setp ⟨_, hu_lse_0⟩ ⟨_, hu_sc_3⟩)))) (exactVal_pbin_or_1l hlp_1 (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_1⟩ ⟨_, hso2_3⟩) (isIntVal_pbin ⟨_, hlh_1⟩ ⟨_, hso2_3⟩)) (isIntVal_setp ⟨_, hu_lse_1⟩ ⟨_, hu_sc_3⟩)))) (exactVal_pbin_or_1l hlp_2 (isIntVal_pbin (isIntVal_pbin (isIntVal_pbin ⟨_, h_lse_oeq_2⟩ ⟨_, hso2_3⟩) (isIntVal_pbin ⟨_, hlh_2⟩ ⟨_, hso2_3⟩)) (isIntVal_setp ⟨_, hu_lse_2⟩ ⟨_, hu_sc_3⟩)))) (exactVal_pbin_or_1r ⟨_, hlp_3⟩ (exactVal_pbin_or_1l (exactVal_pbin_or_1r (isIntVal_pbin ⟨_, h_lse_oeq_3⟩ ⟨_, hso2_3⟩) (exactVal_pbin_and_11 hlh_3 hso2_3)) (isIntVal_setp ⟨_, hu_lse_3⟩ ⟨_, hu_sc_3⟩)))) (exactVal_pbin_or_1l hspn_0 (isIntVal_setp ⟨_, hu_sc_0⟩ ⟨_, hu_sc_3⟩))) (exactVal_pbin_or_1l hspn_1 (isIntVal_setp ⟨_, hu_sc_1⟩ ⟨_, hu_sc_3⟩))) (exactVal_pbin_or_1l hspn_2 (isIntVal_setp ⟨_, hu_sc_2⟩ ⟨_, hu_sc_3⟩)))
    rw [exactVal_selp_false hgd_lse_0 (by decide)]; rw [exactVal_selp_false hgd_lse_1 (by decide)]; rw [exactVal_selp_false hgd_lse_2 (by decide)]; rw [exactVal_selp_false hgd_lse_3 (by decide)]; rw [exactVal_selp_false hgd_sc_0 (by decide)]; rw [exactVal_selp_false hgd_sc_1 (by decide)]; rw [exactVal_selp_false hgd_sc_2 (by decide)]; rw [exactVal_selp_true hgd_sc_3]
    have hu_eq : rd0USc (t / 32) k 3 = ((32 * (t / 32) + k % 32 : Nat) : ℤ) := rd0USc_eq_self (t / 32) k 3 hw_lt hkM hq
    rw [hu_eq] at hu_sc_3
    have hrd := exactVal_readOf (d := Numerics.rd_12) (tTerm := Numerics.t_61) (kTerm := .var (.iter 0))
      (tv := ((32 * (t / 32) + k % 32 : Nat) : ℤ)) (kv := (k : ℤ))
      hruns ((EnvGlobalAgree.refl env).envAt 0 t k)
      (List.mem_of_getElem? (i := 12) rfl) hu_sc_3 (by rw [exactVal_var]; simp [envK, envAt])
    dsimp only [Numerics.rd_12] at hrd
    change exactVal envK M₀ (.app2 (.readOf 0 504 0) Numerics.t_61 (.var (.iter 0))) = _
    rw [hrd]
    have htv_lt : 32 * (t / 32) + k % 32 < 128 := by omega
    have hdiv : (32 * (t / 32) + k % 32) / 32 = t / 32 := by omega
    have hmod : (32 * (t / 32) + k % 32) % 32 = k % 32 := by omega
    have hev := (eval_lse_and_scale (tv := 32 * (t / 32) + k % 32) (kv := k) cf hsafe hL hM hspec hpre hcuts hcx hcy hcz htv_lt hbase hruns).2.2.2.2 (by omega)
    change exactVal _ M₀ Numerics.t_317 = _
    rw [hev]
    refine congrArg (fun x : ℝ => some (Val.num .fp32 (x : ExtReal ℝ))) ?_
    congr 1
    · exact Fin.ext (by dsimp only; omega)
    · exact Fin.ext (by dsimp only; omega)

/-! ## 6. Exact Global `oaccum` Reads (`t_370`, `t_377`), FMA Folds (`fold_0..fold_3`), & `output.o` Writes (`w_2`, `w_3`) -/

private theorem eval_oaccum_pair
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : (memSpec (𝕜 := ℝ)).In sz}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t k : Nat} {hiPair : Bool}
    (cf : CoreFacts L sz) (hsafe : Structural.SafeCombineAll L M₀ sz)
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (hM : MemIntFits M₀) (hcells : MemRead.CellsDisjoint M₀)
    (hspec : (memSpec (𝕜 := ℝ)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀)
    (hcuts : Structural.summary.CutValSatisfies L M₀ cuts)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (ht : t < 128) (hk : k < sz.Nsplit)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env) :
    have hr : 4 * cid.x + t / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    have hc0 : 4 * (t % 32) + (if hiPair then 2 else 0) < sz.D := by have := cf.hD; split_ifs <;> omega
    have hc1 : 4 * (t % 32) + (if hiPair then 2 else 0) + 1 < sz.D := by have := cf.hD; split_ifs <;> omega
    exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ (if hiPair then Numerics.t_377 else Numerics.t_370) =
      some (.pair
        (.num .fp32 (i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ ⟨4 * cid.x + t / 32, hr⟩ ⟨4 * (t % 32) + (if hiPair then 2 else 0), hc0⟩ : ExtReal ℝ))
        (.num .fp32 (i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ ⟨4 * cid.x + t / 32, hr⟩ ⟨4 * (t % 32) + (if hiPair then 2 else 0) + 1, hc1⟩ : ExtReal ℝ))) := by
  intro hr hc0 hc1
  have hgrid : InGrid L Structural.summary.ntid cid t := by
    refine ⟨hcx, hcy, hcz, ?_⟩; simpa [show Structural.summary.ntid = 128 from rfl] using ht
  set rIdx : Nat := if hiPair then 5 else 4
  have hr_lt : rIdx < Structural.summary.reads.length := by cases hiPair <;> decide
  set rEv := Structural.summary.reads[rIdx]'hr_lt
  have hread := Structural.read_events_land_under_safe L M₀ sz s i cuts hsafe hL hM hspec.2.2.1 hpre hcuts
    rEv (List.mem_of_getElem? (List.getElem?_eq_getElem hr_lt))
  set envR := cutIterEnv cuts L cid t rEv.loop k
  have hr_loop : ∃ tr th, rEv.loop = some { depth := 0, trips := tr, tripsHold := th, site := 540, entry := .app1 .pnot Numerics.t_385 } ∧
      tr = Numerics.t_373 := by
    cases hiPair <;> exact ⟨_, _, rfl, symEq_eq (by decide)⟩
  obtain ⟨tr, th, hloop_eq, htr_eq⟩ := hr_loop
  have hcta_th := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := cutThreadEnv cuts L cid t) cf hcx (fun _ _ _ _ _ _ => rfl)
  have hiter_ok : LoopSummary.InIteration rEv.loop (cutThreadEnv cuts L cid t) M₀ k := by
    rw [hloop_eq]
    refine ⟨(sz.Nsplit : ℤ), ?_, by omega⟩
    dsimp only; rw [htr_eq]
    exact evalInt_of_exactVal_noMath (by decide : noMathOps Numerics.t_373 = true) hcta_th.2.2.2.2.2.1
  have htid_r : envR .tid = some (.int t) := by
    simp [envR, cutIterEnv, hloop_eq, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hiter_r : envR (.iter 0) = some (.int k) := by
    simp [envR, cutIterEnv, hloop_eq, LoopSummary.envAt]
  have hcta_r := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envR) cf hcx (fun v _ _ hnt hni _ => by
    simp [envR, cutIterEnv, hloop_eq, LoopSummary.envAt, hni 0])
  have hv_r : ∀ v z, (if v == .tid then some (t : ℤ) else none) = some z → envR v = some (.int z) := by
    intro v z hv'; split_ifs at hv' with hv; cases hv'; rw [beq_iff_eq.mp hv]; exact htid_r
  have hchk_t2 : ((List.range 128).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_2 == some ((t0 / 32 : Nat) : ℤ)) = true := by decide
  have ht2_r := exactVal_of_evalPureIntOver (env := envR) (M₀ := M₀) hv_r (fun _ _ h => by cases h)
    (beq_iff_eq.mp (List.all_eq_true.mp hchk_t2 t (List.mem_range.mpr ht)))
  have ht_oob_r : exactVal envR M₀ Numerics.t_368 = some (.int 0) := by
    have hsub : exactVal envR M₀ (.app2 (.ibin .sub { basic := .s, width := .w32 }) Numerics.t_366 Numerics.t_367) =
        some (.int ((sz.Lq - 4 * cid.x : Nat) : ℤ)) := by
      refine exactVal_ibin_s32 hcta_r.2.2.2.1 hcta_r.2.2.2.2.1 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
        (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) ?_
      simp only [IBin.eval, Option.map_some, Option.some.injEq]
      have hs : (sz.Lq : ℤ) - ((4 * cid.x : Nat) : ℤ) = ((sz.Lq - 4 * cid.x : Nat) : ℤ) := by omega
      rw [hs, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)]
    have h := exactVal_setp_s32 (c := .ge) ht2_r hsub (Nat.cast_nonneg _) (by omega)
      (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    simp only [Cmp.eval, decide_eq_true_eq, show ¬ (((sz.Lq - 4 * cid.x : Nat) : ℤ) ≤ ((t / 32 : Nat) : ℤ)) by omega, ↓reduceIte] at h
    exact h
  have hgd_eq : rEv.guard = .app2 (.pbin .and) (.app1 .pnot Numerics.t_385) (.app1 .pnot Numerics.t_368) := by
    cases hiPair
    · exact symEq_eq (by decide : symEq (Structural.summary.reads[4]'(by decide)).guard (.app2 (.pbin .and) (.app1 .pnot Numerics.t_385) (.app1 .pnot Numerics.t_368)) = true)
    · exact symEq_eq (by decide : symEq (Structural.summary.reads[5]'(by decide)).guard (.app2 (.pbin .and) (.app1 .pnot Numerics.t_385) (.app1 .pnot Numerics.t_368)) = true)
  have hguard : HoldsIn envR M₀ rEv.guard := by
    rw [hgd_eq]
    have hg_ex : exactVal envR M₀ (.app2 (.pbin .and) (.app1 .pnot Numerics.t_385) (.app1 .pnot Numerics.t_368)) = some (.int 1) :=
      exactVal_app2_int rfl
        (exactVal_app1_int rfl hcta_r.2.2.2.2.2.2.2 rfl) (exactVal_app1_int rfl ht_oob_r rfl) rfl
    rwa [exactVal, readExp_of_noMathOps (by decide)] at hg_ex
  have hlay : ((memSpec (𝕜 := ℝ)).spec sz).Layout = some _ := rfl
  have hmem_sz : ViewsInMemory ((memSpec (𝕜 := ℝ)).spec sz) params binding L M₀ := (hspec.2.2.2.2.2 sz s i hpre).1
  have hlift2 : ∃ el, rEv.lift = .elems el 2 := by cases hiPair <;> exact ⟨_, rfl⟩
  obtain ⟨el, hrl⟩ := hlift2
  have hr_bytes : Width.w64.bytes = rEv.bytes := by
    cases hiPair
    · exact (by decide : Width.w64.bytes = (Structural.summary.reads[4]'(by decide)).bytes)
    · exact (by decide : Width.w64.bytes = (Structural.summary.reads[5]'(by decide)).bytes)
  obtain ⟨view, hview, f_layout, hfl, idx, hidx, a, ha_ev, ha0, halt, hpair⟩ :=
    load_span2_of_readEventLands (r := rEv) (elem := el) (rW := .w64) (iter := k) hrl hr_bytes
      Structural.view_forms hcells hmem_sz hpre hread hgrid hiter_ok hguard hlay
  have hel_vw : el.view = 0 := by cases hiPair <;> (injection hrl with he; subst he; rfl)
  have hidx_eval : idx = [(k : ℤ), 0, 0, ((4 * cid.x + t / 32 : Nat) : ℤ), ((4 * (t % 32) + (if hiPair then 2 else 0) : Nat) : ℤ)] := by
    have hcx_ev : exactVal envR M₀ (.var (.sreg .ctaidX)) = some (.int (cid.x : ℤ)) := by
      rw [exactVal_var]; simp [envR, cutIterEnv, hloop_eq, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, Launch.sreg]
    have hcx64 := exactVal_cvt_s32_to_s64 (dstS := false) hcx_ev (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    have h512 : exactVal envR M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 512)) =
        some (.int ((512 * cid.x : Nat) : ℤ)) := by
      refine exactVal_ibin_s64 hcx64 (exactVal_const _ _ _) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (by decide) (by decide) ?_
      simp only [IBin.eval, Option.map_some, Option.some.injEq]
      rw [show (cid.x : ℤ) * 512 = ((512 * cid.x : Nat) : ℤ) by push_cast; ring, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)]
    have hchk_o : ((List.range 128).all fun t0 =>
        let t_rem4 : SymTerm := .app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .rem { basic := .s, width := .w32 }) (.var .tid) (.const 32))) (.const 4)
        let t_div128 : SymTerm := .app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .div { basic := .s, width := .w32 }) (.var .tid) (.const 32))) (.const 128)
        evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t_rem4 == some ((4 * (t0 % 32) : Nat) : ℤ) &&
        evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t_div128 == some ((128 * (t0 / 32) : Nat) : ℤ)) = true := by decide
    have hco := List.all_eq_true.mp hchk_o t (List.mem_range.mpr ht)
    simp only [Bool.and_eq_true] at hco
    have ht_rem4 := exactVal_of_evalPureIntOver (env := envR) (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp hco.1)
    have ht_div128 := exactVal_of_evalPureIntOver (env := envR) (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp hco.2)
    cases hiPair with
    | false =>
      injection hrl with he; subst he
      have ha1 := exactVal_ibin_s64 (op := .add) h512 ht_rem4 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega)
        (r := ((512 * cid.x + 4 * (t % 32) : Nat) : ℤ)) (by
          simp only [IBin.eval, Option.map_some, Option.some.injEq]
          rw [show ((512 * cid.x : Nat) : ℤ) + ((4 * (t % 32) : Nat) : ℤ) = ((512 * cid.x + 4 * (t % 32) : Nat) : ℤ) by push_cast; ring,
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
      have hfl_ex := exactVal_ibin_s64 (op := .add) ha1 ht_div128 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega)
        (r := ((128 * (4 * cid.x + t / 32) + 4 * (t % 32) : Nat) : ℤ)) (by
          simp only [IBin.eval, Option.map_some, Option.some.injEq]
          have heq : ((512 * cid.x + 4 * (t % 32) : Nat) : ℤ) + ((128 * (t / 32) : Nat) : ℤ) =
              ((128 * (4 * cid.x + t / 32) + 4 * (t % 32) : Nat) : ℤ) := by omega
          rw [heq, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
      have hdiv128 := exactVal_ibin_s64 (op := .div) hfl_ex (exactVal_const envR M₀ 128) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (by decide) (by decide)
        (r := ((4 * cid.x + t / 32 : Nat) : ℤ)) (by
          simp only [IBin.eval, show (128 : ℤ) ≠ 0 by decide, show (128 : ℤ) ≠ -1 by decide,
            and_false, or_false, ↓reduceIte, Option.map_some, Option.some.injEq]
          rw [Int.tdiv_eq_ediv_of_nonneg (Nat.cast_nonneg _),
            show ((128 * (4 * cid.x + t / 32) + 4 * (t % 32) : Nat) : ℤ) / 128 = ((4 * cid.x + t / 32 : Nat) : ℤ) by omega,
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
      have hrem128 := exactVal_ibin_s64 (op := .rem) hfl_ex (exactVal_const envR M₀ 128) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (by decide) (by decide)
        (r := ((4 * (t % 32) : Nat) : ℤ)) (by
          simp only [IBin.eval, show (128 : ℤ) ≠ 0 by decide, show (128 : ℤ) ≠ -1 by decide,
            reduceCtorEq, and_false, or_false, ↓reduceIte, Option.map_some, Option.some.injEq]
          rw [Int.tmod_eq_emod_of_nonneg (Nat.cast_nonneg _),
            show ((128 * (4 * cid.x + t / 32) + 4 * (t % 32) : Nat) : ℤ) % 128 = ((4 * (t % 32) : Nat) : ℤ) by omega,
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)])
      have hi3 := evalInt_of_exactVal_noMath (by decide) hdiv128
      have hi4 := evalInt_of_exactVal_noMath (by decide) hrem128
      change List.mapM (evalInt envR M₀) [_, _, _, _, _] = some idx at hidx
      rw [List.mapM_cons, show evalInt envR M₀ (.var (.iter 0)) = some k by simp [evalInt, SymTerm.evalVal, hiter_r],
          List.mapM_cons, show evalInt envR M₀ (.const 0) = some 0 from rfl,
          List.mapM_cons, show evalInt envR M₀ (.const 0) = some 0 from rfl,
          List.mapM_cons, hi3, List.mapM_cons, hi4] at hidx
      simp only [List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hidx
      simpa using hidx.symm
    | true =>
      injection hrl with he; subst he
      have ha0' := exactVal_ibin_s64 (op := .add) (exactVal_const envR M₀ 2) h512 (by decide) (by decide) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
        (r := ((2 + 512 * cid.x : Nat) : ℤ)) (by
          simp only [IBin.eval, Option.map_some, Option.some.injEq]
          rw [show (2 : ℤ) + ((512 * cid.x : Nat) : ℤ) = ((2 + 512 * cid.x : Nat) : ℤ) by push_cast; ring,
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
      have ha1 := exactVal_ibin_s64 (op := .add) ha0' ht_rem4 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega)
        (r := ((2 + 512 * cid.x + 4 * (t % 32) : Nat) : ℤ)) (by
          simp only [IBin.eval, Option.map_some, Option.some.injEq]
          rw [show ((2 + 512 * cid.x : Nat) : ℤ) + ((4 * (t % 32) : Nat) : ℤ) = ((2 + 512 * cid.x + 4 * (t % 32) : Nat) : ℤ) by push_cast; ring,
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
      have hfl_ex := exactVal_ibin_s64 (op := .add) ha1 ht_div128 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega)
        (r := ((128 * (4 * cid.x + t / 32) + (4 * (t % 32) + 2) : Nat) : ℤ)) (by
          simp only [IBin.eval, Option.map_some, Option.some.injEq]
          have heq : ((2 + 512 * cid.x + 4 * (t % 32) : Nat) : ℤ) + ((128 * (t / 32) : Nat) : ℤ) =
              ((128 * (4 * cid.x + t / 32) + (4 * (t % 32) + 2) : Nat) : ℤ) := by omega
          rw [heq, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
      have hdiv128 := exactVal_ibin_s64 (op := .div) hfl_ex (exactVal_const envR M₀ 128) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (by decide) (by decide)
        (r := ((4 * cid.x + t / 32 : Nat) : ℤ)) (by
          simp only [IBin.eval, show (128 : ℤ) ≠ 0 by decide, show (128 : ℤ) ≠ -1 by decide,
            and_false, or_false, ↓reduceIte, Option.map_some, Option.some.injEq]
          rw [Int.tdiv_eq_ediv_of_nonneg (Nat.cast_nonneg _),
            show ((128 * (4 * cid.x + t / 32) + (4 * (t % 32) + 2) : Nat) : ℤ) / 128 = ((4 * cid.x + t / 32 : Nat) : ℤ) by omega,
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
      have hrem128 := exactVal_ibin_s64 (op := .rem) hfl_ex (exactVal_const envR M₀ 128) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (by decide) (by decide)
        (r := ((4 * (t % 32) + 2 : Nat) : ℤ)) (by
          simp only [IBin.eval, show (128 : ℤ) ≠ 0 by decide, show (128 : ℤ) ≠ -1 by decide,
            reduceCtorEq, and_false, or_false, ↓reduceIte, Option.map_some, Option.some.injEq]
          rw [Int.tmod_eq_emod_of_nonneg (Nat.cast_nonneg _),
            show ((128 * (4 * cid.x + t / 32) + (4 * (t % 32) + 2) : Nat) : ℤ) % 128 = ((4 * (t % 32) + 2 : Nat) : ℤ) by omega,
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)])
      have hi3 := evalInt_of_exactVal_noMath (by decide) hdiv128
      have hi4 := evalInt_of_exactVal_noMath (by decide) hrem128
      change List.mapM (evalInt envR M₀) [_, _, _, _, _] = some idx at hidx
      rw [List.mapM_cons, show evalInt envR M₀ (.var (.iter 0)) = some k by simp [evalInt, SymTerm.evalVal, hiter_r],
          List.mapM_cons, show evalInt envR M₀ (.const 0) = some 0 from rfl,
          List.mapM_cons, show evalInt envR M₀ (.const 0) = some 0 from rfl,
          List.mapM_cons, hi3, List.mapM_cons, hi4] at hidx
      simp only [List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hidx
      simpa using hidx.symm
  rw [hel_vw] at hview
  dsimp only [List.getElem?_cons_zero] at hview
  injection hview with hv_eq; subst hv_eq
  let e0 : (Shape.dim sz.Nsplit fun _ => Shape.dim sz.B fun _ => Shape.dim sz.H fun _ => Shape.dim sz.Lq fun _ => Shape.dim sz.D fun _ => Shape.scalar).Index :=
    ⟨⟨k, hk⟩, ⟨0, by have := cf.hB; omega⟩, ⟨0, by have := cf.hH; omega⟩, ⟨4 * cid.x + t / 32, hr⟩, ⟨4 * (t % 32) + (if hiPair then 2 else 0), hc0⟩, ()⟩
  let e1 : (Shape.dim sz.Nsplit fun _ => Shape.dim sz.B fun _ => Shape.dim sz.H fun _ => Shape.dim sz.Lq fun _ => Shape.dim sz.D fun _ => Shape.scalar).Index :=
    ⟨⟨k, hk⟩, ⟨0, by have := cf.hB; omega⟩, ⟨0, by have := cf.hH; omega⟩, ⟨4 * cid.x + t / 32, hr⟩, ⟨4 * (t % 32) + (if hiPair then 2 else 0) + 1, hc1⟩, ()⟩
  have he1_toInts : e1.toInts = bumpLast idx 1 := by
    rw [hidx_eval]
    change [(k : ℤ), 0, 0, ((4 * cid.x + t / 32 : Nat) : ℤ), (((4 * (t % 32) + (if hiPair then 2 else 0)) + 1 : Nat) : ℤ)] =
      [(k : ℤ), 0, 0, ((4 * cid.x + t / 32 : Nat) : ℤ), ((4 * (t % 32) + (if hiPair then 2 else 0) : Nat) : ℤ) + 1]
    simp only [Nat.cast_add, Nat.cast_one]
  obtain ⟨f0, f1, x0, x1, hx0, hx1, hld⟩ := hpair e0 e1
    (by rw [hidx_eval]; dsimp only [e0, bumpLast, Shape.Index.toInts]; rfl)
    he1_toInts
  dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
    Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, e0, e1, cast_eq] at hx0 hx1
  rw [Spec.Lowering.srcValue_real] at hx0 hx1
  simp only [Option.some.injEq, SrcValue.real.injEq] at hx0 hx1
  have hf_eq : f0 = .fp32 ∧ f1 = .fp32 := by
    have htarget_fp32 : ∀ (offExpr : Layout.Expr) (p_a : ℤ) (target : SrcType),
        eval binding params L M₀ (Layout.Expr.var "params.oaccum_ptr" + offExpr) = some (.pointer p_a target) →
        target = .float .fp32 := by
      intro offExpr p_a target hev
      dsimp only [Spec.Lowering.eval] at hev
      cases h1 : srcVar binding params L "params.oaccum_ptr" with
      | none => simp [h1] at hev
      | some v1 =>
        rw [h1] at hev
        cases h2 : eval binding params L M₀ offExpr with
        | none => simp [h2] at hev
        | some v2 =>
          rw [h2] at hev
          have hv1 : ∃ p0, v1 = .pointer p0 (.float .fp32) := by
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, cf.hint_120] at h1
            exact ⟨_, h1.symm⟩
          obtain ⟨p0, rfl⟩ := hv1
          cases v2 with
          | int off => simp [SrcValue.add, SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32] at hev; exact hev.2.symm
          | _ => simp [SrcValue.add] at hev
    unfold StructuralSummary.ReadEventLands at hread
    rw [hrl] at hread
    obtain ⟨view', hview', f_l', hf_l', idx', hidx', start', hstart', -, hrun'⟩ :=
      (hread cid t hgrid).2 k hiter_ok hguard _ hlay
    have hvin' := List.mem_of_getElem? hview'
    rw [hel_vw] at hview'
    dsimp only [List.getElem?_cons_zero] at hview'
    injection hview' with hv'; subst hv'
    rw [hidx] at hidx'; cases hidx'
    rw [ha_ev] at hstart'; cases hstart'
    obtain ⟨p0, t0, w0, hev0, hw0, hb0, hs0, hal0⟩ := (hrun' 0 (by decide)).2 e0 (by rw [hidx_eval]; dsimp only [e0, bumpLast, Shape.Index.toInts]; rfl)
    obtain ⟨p1, t1, w1, hev1, hw1, hb1, hs1, hal1⟩ := (hrun' 1 (by decide)).2 e1 he1_toInts
    dsimp (config := { instances := true }) only [MemSpec.of, memSpec, Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq] at hev0 hev1
    have ht0 := htarget_fp32 _ p0 t0 hev0; subst ht0
    have ht1 := htarget_fp32 _ p1 t1 hev1; subst ht1
    have hw0_eq : w0 = .w32 := by simp [SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32] at hw0; exact hw0.symm
    have hw1_eq : w1 = .w32 := by simp [SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32] at hw1; exact hw1.symm
    subst hw0_eq; subst hw1_eq
    have hsame0 := srcValue_same_of_loweredPre Structural.view_forms hpre hlay hvin' hf_l' hev0 (by
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, e0, cast_eq]
      rw [Spec.Lowering.srcValue_real]; simp)
    have hsame1 := srcValue_same_of_loweredPre Structural.view_forms hpre hlay hvin' hf_l' hev1 (by
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, e1, cast_eq]
      rw [Spec.Lowering.srcValue_real]; simp)
    dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
      Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, e0, e1, cast_eq] at hsame0 hsame1
    rw [Spec.Lowering.srcValue_real] at hsame0 hsame1
    have hl0 := (load_of_same_float hw0 hsame0).2
    have hl1 := (load_of_same_float hw1 hsame1).2
    have hm0 := (hmem_sz _ hlay).1 _ hvin' f_l' hf_l' e0 p0 (.float .fp32) .w32 hev0 hw0
    have hm1 := (hmem_sz _ hlay).1 _ hvin' f_l' hf_l' e1 p1 (.float .fp32) .w32 hev1 hw1
    simp only [Width.bytes] at hm0 hm1 hs0 hs1
    rcases hal0 with h | ⟨hal_r, _⟩; · omega
    have hmod8 : p0 % 8 = 0 := by rw [← hr_bytes] at hal_r; simpa [Width.bytes] using hal_r
    have hp0_eq : a = p0 := by simp only [Nat.cast_zero, zero_mul, sub_zero] at hs0; rw [hs0, Int.emod_eq_of_lt hm0.1 (by omega)]
    have hp1_eq : p1 = p0 + 4 := by
      simp only [Nat.cast_one, one_mul] at hs1
      rw [hp0_eq] at hs1
      have : p0 ≤ 2 ^ 64 - 8 := by omega
      omega
    have hal8 : a.toNat % 8 = 0 := by omega
    have hdbl := MemRead.load_double_of_halves hcells (rfl : Width.w32.double? = some .w64) hal8
      (by rwa [hp0_eq]) (by rwa [show a.toNat + Width.w32.bytes = p1.toNat by simp [Width.bytes]; omega])
    rw [hld] at hdbl
    simp only [Option.some.injEq, Val.pair.injEq, Val.num.injEq] at hdbl
    exact ⟨hdbl.1.1, hdbl.2.1⟩
  rcases hf_eq with ⟨rfl, rfl⟩
  have haddr_eq : rEv.addr = if hiPair then Numerics.t_376 else Numerics.t_369 := by
    cases hiPair
    · exact symEq_eq (by decide : symEq (Structural.summary.reads[4]'(by decide)).addr Numerics.t_369 = true)
    · exact symEq_eq (by decide : symEq (Structural.summary.reads[5]'(by decide)).addr Numerics.t_376 = true)
  rw [haddr_eq] at ha_ev
  have hagree_ev : EnvCtaAgree envR (envAt env 0 (t : ℤ) (k : ℤ)) := by
    have h := envCtaAgree_envAt_cutIterEnv (l := { depth := 0, trips := tr, tripsHold := th, site := 540, entry := .app1 .pnot Numerics.t_385 })
      (t' := t) (k' := k) rfl hbase
    simpa [envR, hloop_eq] using h
  have haddr_ex : exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ (if hiPair then Numerics.t_376 else Numerics.t_369) = some (.int a) := by
    have hnm : noMathOps (if hiPair then Numerics.t_376 else Numerics.t_369) = true := by cases hiPair <;> decide
    have hnc : hasCallTerm (if hiPair then Numerics.t_376 else Numerics.t_369) = false := by cases hiPair <;> decide
    rw [exactVal, readExp_of_noMathOps hnm, hagree_ev.evalVal_eq hnc]
    unfold evalInt at ha_ev
    cases h : (if hiPair then Numerics.t_376 else Numerics.t_369).evalVal envR M₀ with
    | none => rw [h] at ha_ev; cases ha_ev
    | some v => rw [h] at ha_ev; cases v with | int z => cases ha_ev; rfl | num _ _ => cases ha_ev | pair _ _ => cases ha_ev
  have hbody_eq : (if hiPair then Numerics.t_377 else Numerics.t_370) = .app1 (.initCell .w64) (if hiPair then Numerics.t_376 else Numerics.t_369) := by
    cases hiPair <;> rfl
  rw [hbody_eq, exactVal_initCell haddr_ex ha0, hld, hx0, hx1]

private theorem eval_w2_w3_val
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : (memSpec (𝕜 := ℝ)).In sz}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t : Nat} {isW3 : Bool}
    (cf : CoreFacts L sz) (hsafe : Structural.SafeCombineAll L M₀ sz)
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (hM : MemIntFits M₀) (hcells : MemRead.CellsDisjoint M₀)
    (hspec : (memSpec (𝕜 := ℝ)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀)
    (hcuts : Structural.summary.CutValSatisfies L M₀ cuts)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (ht : t < 128)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀) :
    have hr : 4 * cid.x + t / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    have hc0 : 4 * (t % 32) + (if isW3 then 2 else 0) < sz.D := by have := cf.hD; split_ifs <;> omega
    have hc1 : 4 * (t % 32) + (if isW3 then 2 else 0) + 1 < sz.D := by have := cf.hD; split_ifs <;> omega
    let r : Fin sz.Lq := ⟨4 * cid.x + t / 32, hr⟩
    let c0 : Fin sz.D := ⟨4 * (t % 32) + (if isW3 then 2 else 0), hc0⟩
    let c1 : Fin sz.D := ⟨4 * (t % 32) + (if isW3 then 2 else 0) + 1, hc1⟩
    exactVal env M₀ (if isW3 then Numerics.t_395 else Numerics.t_390) =
      some (.pair
        (.num .bf16 (((∑ k : Fin sz.Nsplit, softmaxWeight i cf.hB cf.hH r k * i.oaccum k ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c0 : ℝ) : ExtReal ℝ)))
        (.num .bf16 (((∑ k : Fin sz.Nsplit, softmaxWeight i cf.hB cf.hH r k * i.oaccum k ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c1 : ℝ) : ExtReal ℝ)))) := by
  intro hr hc0 hc1 r c0 c1
  have hcta_env := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := env) cf hcx (fun v hv _ hnt hni _ => by
    rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
  have htrips_loop : ∀ k < sz.Nsplit, Numerics.t_373.evalVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ = some (.int (sz.Nsplit : ℤ)) := by
    intro k _
    have hcta_k := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envAt env 0 (t : ℤ) (k : ℤ)) cf hcx (fun v hv _ hnt hni _ => by
      simp only [envAt, hnt, hni 0, ↓reduceIte]
      rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
    have h := hcta_k.2.2.2.2.2.1
    rwa [exactVal, readExp_of_noMathOps (by decide : noMathOps Numerics.t_373 = true)] at h
  have ht_oob_k : ∀ k < sz.Nsplit, exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ Numerics.t_368 = some (.int 0) := by
    intro k _
    set envK := envAt env 0 (t : ℤ) (k : ℤ)
    have hcta_k := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envK) cf hcx (fun v hv _ hnt hni _ => by
      simp only [envK, envAt, hnt, hni 0, ↓reduceIte]
      rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
    have hv_k : ∀ v z, (if v == .tid then some (t : ℤ) else none) = some z → envK v = some (.int z) := by
      intro v z hv'; split_ifs at hv' with hv; cases hv'; rw [beq_iff_eq.mp hv]; simp [envK, envAt]
    have hchk_t2 : ((List.range 128).all fun t0 =>
        evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_2 == some ((t0 / 32 : Nat) : ℤ)) = true := by decide
    have ht2_k := exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀) hv_k (fun _ _ h => by cases h)
      (beq_iff_eq.mp (List.all_eq_true.mp hchk_t2 t (List.mem_range.mpr ht)))
    have hsub : exactVal envK M₀ (.app2 (.ibin .sub { basic := .s, width := .w32 }) Numerics.t_366 Numerics.t_367) =
        some (.int ((sz.Lq - 4 * cid.x : Nat) : ℤ)) := by
      refine exactVal_ibin_s32 hcta_k.2.2.2.1 hcta_k.2.2.2.2.1 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
        (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) ?_
      simp only [IBin.eval, Option.map_some, Option.some.injEq]
      have hs : (sz.Lq : ℤ) - ((4 * cid.x : Nat) : ℤ) = ((sz.Lq - 4 * cid.x : Nat) : ℤ) := by omega
      rw [hs, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)]
    have h := exactVal_setp_s32 (c := .ge) ht2_k hsub (Nat.cast_nonneg _) (by omega)
      (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    simp only [Cmp.eval, decide_eq_true_eq, show ¬ (((sz.Lq - 4 * cid.x : Nat) : ℤ) ≤ ((t / 32 : Nat) : ℤ)) by omega, ↓reduceIte] at h
    exact h
  have htid_env : exactVal env M₀ (.var .tid) = some (.int t) := by
    rw [exactVal_var, hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
  have hN_pos : 1 ≤ sz.Nsplit := by have := cf.hNsplit; omega
  let wFn (k : Nat) : ℝ := if hk : k < sz.Nsplit then softmaxWeight i cf.hB cf.hH r ⟨k, hk⟩ else 0
  let vFn0 (k : Nat) : ℝ := if hk : k < sz.Nsplit then i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c0 else 0
  let vFn1 (k : Nat) : ℝ := if hk : k < sz.Nsplit then i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c1 else 0
  have hwTerm : ∀ k < sz.Nsplit, ∃ vk, exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ Numerics.t_365 = some vk ∧
      FP.ofVal .fp32 vk = some ((wFn k : ℝ) : ExtReal ℝ) := fun k hk =>
    ⟨_, eval_rd0_scale cf hsafe hL hM hspec hpre hcuts hcx hcy hcz ht hk hbase hruns, by simp [FP.ofVal, wFn, hk, r]⟩
  have hsum_fin : ∀ (vFn : Nat → ℝ) (g : Fin sz.Nsplit → ℝ),
      (∀ k (hk : k < sz.Nsplit), vFn k = g ⟨k, hk⟩) →
      (∑ k ∈ Finset.range sz.Nsplit, wFn k * vFn k) = ∑ k : Fin sz.Nsplit, softmaxWeight i cf.hB cf.hH r k * g k := by
    intro vFn g hg
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt := Finset.mem_range.mp hk
    simp only [hlt, ↓reduceDIte, wFn, hg k hlt]
  cases isW3 with
  | false =>
    have hf0 := exactVal_fmaFold_fp32 (f := Numerics.fold_0) (m := fMod) (wFn := wFn) (vFn := vFn1)
      hruns (EnvGlobalAgree.refl env) (List.mem_of_getElem? (i := 0) rfl) rfl rfl rfl rfl rfl rfl
      hN_pos htid_env hcta_env.2.2.2.2.2.1 htrips_loop hwTerm (fun k hk => by
        have hp := eval_oaccum_pair (hiPair := false) cf hsafe hL hM hcells hspec hpre hcuts hcx hcy hcz ht hk hbase
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hp
        have hv : exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ Numerics.t_372 =
            some (.num .fp32 (i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c1 : ExtReal ℝ)) := by
          change exactVal _ M₀ (.app3 .selp Numerics.t_368 (.const 0) (.app1 (.hi .b64) Numerics.t_370)) = _
          rw [exactVal_selp_false (ht_oob_k k hk) (by decide), exactVal_hi_b64 hp]
          exact congrArg (fun x : ℝ => some (Val.num .fp32 (x : ExtReal ℝ)))
            (congrArg (i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r) (Fin.ext (by simp [c1])))
        exact ⟨_, hv, by simp [FP.ofVal, vFn1, hk, r, c1]⟩)
    have hf1 := exactVal_fmaFold_fp32 (f := Numerics.fold_1) (m := fMod) (wFn := wFn) (vFn := vFn0)
      hruns (EnvGlobalAgree.refl env) (List.mem_of_getElem? (i := 1) rfl) rfl rfl rfl rfl rfl rfl
      hN_pos htid_env hcta_env.2.2.2.2.2.1 htrips_loop hwTerm (fun k hk => by
        have hp := eval_oaccum_pair (hiPair := false) cf hsafe hL hM hcells hspec hpre hcuts hcx hcy hcz ht hk hbase
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hp
        have hv : exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ Numerics.t_375 =
            some (.num .fp32 (i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c0 : ExtReal ℝ)) := by
          change exactVal _ M₀ (.app3 .selp Numerics.t_368 (.const 0) (.app1 (.lo .b64) Numerics.t_370)) = _
          rw [exactVal_selp_false (ht_oob_k k hk) (by decide), exactVal_lo_b64 hp]
          exact congrArg (fun x : ℝ => some (Val.num .fp32 (x : ExtReal ℝ)))
            (congrArg (i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r) (Fin.ext (by simp [c0])))
        exact ⟨_, hv, by simp [FP.ofVal, vFn0, hk, r, c0]⟩)
    have hf0_s : exactVal env M₀ Numerics.t_387 = some (.num .fp32 ((∑ k ∈ Finset.range sz.Nsplit, wFn k * vFn1 k : ℝ) : ExtReal ℝ)) := by
      change exactVal env M₀ (.app3 .selp Numerics.t_385 (.const 0) Numerics.t_386) = _
      rw [exactVal_selp_false hcta_env.2.2.2.2.2.2.2 (by decide)]; exact hf0
    have hf1_s : exactVal env M₀ Numerics.t_389 = some (.num .fp32 ((∑ k ∈ Finset.range sz.Nsplit, wFn k * vFn0 k : ℝ) : ExtReal ℝ)) := by
      change exactVal env M₀ (.app3 .selp Numerics.t_385 (.const 0) Numerics.t_388) = _
      rw [exactVal_selp_false hcta_env.2.2.2.2.2.2.2 (by decide)]; exact hf1
    have hpk := exactVal_cvtPack_bf16x2 hf0_s hf1_s rfl rfl
    change exactVal env M₀ (.app2 (.cvtPack .bf16x2) Numerics.t_387 Numerics.t_389) = _
    rw [hpk, hsum_fin vFn0 (fun k => i.oaccum k ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c0) (fun k hk => by simp [vFn0, hk]),
        hsum_fin vFn1 (fun k => i.oaccum k ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c1) (fun k hk => by simp [vFn1, hk])]
  | true =>
    have hf2 := exactVal_fmaFold_fp32 (f := Numerics.fold_2) (m := fMod) (wFn := wFn) (vFn := vFn1)
      hruns (EnvGlobalAgree.refl env) (List.mem_of_getElem? (i := 2) rfl) rfl rfl rfl rfl rfl rfl
      hN_pos htid_env hcta_env.2.2.2.2.2.1 htrips_loop hwTerm (fun k hk => by
        have hp := eval_oaccum_pair (hiPair := true) cf hsafe hL hM hcells hspec hpre hcuts hcx hcy hcz ht hk hbase
        simp only [↓reduceIte] at hp
        have hv : exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ Numerics.t_379 =
            some (.num .fp32 (i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c1 : ExtReal ℝ)) := by
          change exactVal _ M₀ (.app3 .selp Numerics.t_368 (.const 0) (.app1 (.hi .b64) Numerics.t_377)) = _
          rw [exactVal_selp_false (ht_oob_k k hk) (by decide), exactVal_hi_b64 hp]
          exact congrArg (fun x : ℝ => some (Val.num .fp32 (x : ExtReal ℝ)))
            (congrArg (i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r) (Fin.ext (by simp [c1])))
        exact ⟨_, hv, by simp [FP.ofVal, vFn1, hk, r, c1]⟩)
    have hf3 := exactVal_fmaFold_fp32 (f := Numerics.fold_3) (m := fMod) (wFn := wFn) (vFn := vFn0)
      hruns (EnvGlobalAgree.refl env) (List.mem_of_getElem? (i := 3) rfl) rfl rfl rfl rfl rfl rfl
      hN_pos htid_env hcta_env.2.2.2.2.2.1 htrips_loop hwTerm (fun k hk => by
        have hp := eval_oaccum_pair (hiPair := true) cf hsafe hL hM hcells hspec hpre hcuts hcx hcy hcz ht hk hbase
        simp only [↓reduceIte] at hp
        have hv : exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ Numerics.t_381 =
            some (.num .fp32 (i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c0 : ExtReal ℝ)) := by
          change exactVal _ M₀ (.app3 .selp Numerics.t_368 (.const 0) (.app1 (.lo .b64) Numerics.t_377)) = _
          rw [exactVal_selp_false (ht_oob_k k hk) (by decide), exactVal_lo_b64 hp]
          exact congrArg (fun x : ℝ => some (Val.num .fp32 (x : ExtReal ℝ)))
            (congrArg (i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r) (Fin.ext (by simp [c0])))
        exact ⟨_, hv, by simp [FP.ofVal, vFn0, hk, r, c0]⟩)
    have hf2_s : exactVal env M₀ Numerics.t_392 = some (.num .fp32 ((∑ k ∈ Finset.range sz.Nsplit, wFn k * vFn1 k : ℝ) : ExtReal ℝ)) := by
      change exactVal env M₀ (.app3 .selp Numerics.t_385 (.const 0) Numerics.t_391) = _
      rw [exactVal_selp_false hcta_env.2.2.2.2.2.2.2 (by decide)]; exact hf2
    have hf3_s : exactVal env M₀ Numerics.t_394 = some (.num .fp32 ((∑ k ∈ Finset.range sz.Nsplit, wFn k * vFn0 k : ℝ) : ExtReal ℝ)) := by
      change exactVal env M₀ (.app3 .selp Numerics.t_385 (.const 0) Numerics.t_393) = _
      rw [exactVal_selp_false hcta_env.2.2.2.2.2.2.2 (by decide)]; exact hf3
    have hpk := exactVal_cvtPack_bf16x2 hf2_s hf3_s rfl rfl
    change exactVal env M₀ (.app2 (.cvtPack .bf16x2) Numerics.t_392 Numerics.t_394) = _
    rw [hpk, hsum_fin vFn0 (fun k => i.oaccum k ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c0) (fun k hk => by simp [vFn0, hk]),
        hsum_fin vFn1 (fun k => i.oaccum k ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c1) (fun k hk => by simp [vFn1, hk])]

/-! ## 7. Main Exported Theorems (`o_final_values`, `final_values`) -/

private theorem write_o_indices_at {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {cuts : CutVal}
    {cid : Dim3} {t : Nat} {isW3 : Bool}
    (cf : CoreFacts L sz) (hcx : cid.x < L.nctaid.x) (ht : t < 128) :
    let w := Structural.summary.writes[if isW3 then 3 else 2]'(by cases isW3 <;> decide)
    w.elem.indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [0, ((4 * cid.x + t / 32 : Nat) : ℤ), 0, ((4 * (t % 32) + (if isW3 then 2 else 0) : Nat) : ℤ)] := by
  intro w
  set envW := cutIterEnv cuts L cid t none 0
  have hr : 4 * cid.x + t / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
  have htid_w : envW .tid = some (.int t) := by simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hv_w : ∀ v z, (if v == .tid then some (t : ℤ) else none) = some z → envW v = some (.int z) := by
    intro v z hv'; split_ifs at hv' with hv; cases hv'; rw [beq_iff_eq.mp hv]; exact htid_w
  have hcx_ev : exactVal envW M₀ (.var (.sreg .ctaidX)) = some (.int (cid.x : ℤ)) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, Launch.sreg]
  have h96_ev : exactVal envW M₀ (.var (.param 96 .w32)) = some (.int 1) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_96]
  have h180_ev : exactVal envW M₀ (.var (.param 180 .w32)) = some (.int (sz.Lq : ℤ)) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_180]
  have hchk_wo : ((List.range 128).all fun t0 =>
      let t119 : SymTerm := .app2 (.ibin .div { basic := .s, width := .w32 }) (.var .tid) (.const 32)
      let t123 : SymTerm := .app1 (.cvt true .w32 false .w64 .w64) t119
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t119 == some ((t0 / 32 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t123 == some ((t0 / 32 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none)
        ((Structural.summary.writes[2]'(by decide)).elem.indices[3]'(by decide)) == some ((4 * (t0 % 32) : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none)
        ((Structural.summary.writes[3]'(by decide)).elem.indices[3]'(by decide)) == some ((4 * (t0 % 32) + 2 : Nat) : ℤ)) = true := by decide
  have hc := List.all_eq_true.mp hchk_wo t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨ht119_ev, ht123_ev⟩, hcol0_ev⟩, hcol2_ev⟩ := hc
  have ht119 := exactVal_of_evalPureIntOver (env := envW) (M₀ := M₀) hv_w (fun _ _ h => by cases h) (beq_iff_eq.mp ht119_ev)
  have ht123 := exactVal_of_evalPureIntOver (env := envW) (M₀ := M₀) hv_w (fun _ _ h => by cases h) (beq_iff_eq.mp ht123_ev)
  have hcol0 := evalInt_of_exactVal_noMath (by decide) (exactVal_of_evalPureIntOver (env := envW) (M₀ := M₀) hv_w (fun _ _ h => by cases h) (beq_iff_eq.mp hcol0_ev))
  have hcol2 := evalInt_of_exactVal_noMath (by decide) (exactVal_of_evalPureIntOver (env := envW) (M₀ := M₀) hv_w (fun _ _ h => by cases h) (beq_iff_eq.mp hcol2_ev))
  have hcta := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envW) cf hcx (fun _ _ _ _ _ _ => rfl)
  have ht106 : exactVal envW M₀ Numerics.t_367 = some (.int ((4 * cid.x : Nat) : ℤ)) := hcta.2.2.2.2.1
  have ht120 := exactVal_ibin_s32 (op := .add) ht106 ht119 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    (Nat.cast_nonneg _) (by omega) (r := ((4 * cid.x + t / 32 : Nat) : ℤ)) (by
      simp only [IBin.eval, Option.map_some, Option.some.injEq]
      rw [show ((4 * cid.x : Nat) : ℤ) + ((t / 32 : Nat) : ℤ) = ((4 * cid.x + t / 32 : Nat) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
  have ht68 := exactVal_ibin_s32 (op := .mulLo) h96_ev h180_ev (by decide) (by decide)
    (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := (sz.Lq : ℤ)) (by
      simp only [IBin.eval, one_mul, Option.map_some, Option.some.injEq]
      exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega))
  have hdiv68 := exactVal_ibin_s32 (op := .div) ht120 ht68 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := 0) (by
      simp only [IBin.eval, show (sz.Lq : ℤ) ≠ 0 by omega, show (sz.Lq : ℤ) ≠ -1 by omega,
        false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
      rw [Int.tdiv_eq_ediv_of_nonneg (Nat.cast_nonneg _), Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by omega)]; rfl)
  have hrem68 := exactVal_ibin_s32 (op := .rem) ht120 ht68 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := ((4 * cid.x + t / 32 : Nat) : ℤ)) (by
      simp only [IBin.eval, show (sz.Lq : ℤ) ≠ 0 by omega, show (sz.Lq : ℤ) ≠ -1 by omega,
        reduceCtorEq, false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
      rw [Int.tmod_eq_emod_of_nonneg (Nat.cast_nonneg _), Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega),
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
  have hdiv180 := exactVal_ibin_s32 (op := .div) hrem68 h180_ev (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := 0) (by
      simp only [IBin.eval, show (sz.Lq : ℤ) ≠ 0 by omega, show (sz.Lq : ℤ) ≠ -1 by omega,
        false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
      rw [Int.tdiv_eq_ediv_of_nonneg (Nat.cast_nonneg _), Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by omega)]; rfl)
  have ht121 := exactVal_cvt_s32_to_s64 (dstS := false) hdiv68 (by decide) (by decide)
  have ht122 := exactVal_cvt_s32_to_s64 (dstS := false) hdiv180 (by decide) (by decide)
  have ht11 := exactVal_cvt_s32_to_s64 (dstS := false) h180_ev (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
  have ht13 := exactVal_cvt_s32_to_s64 (dstS := false) h96_ev (by decide) (by decide)
  have ht8 := exactVal_cvt_s32_to_s64 (dstS := false) hcx_ev (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
  have ht9 := exactVal_ibin_s64 (op := .mulLo) ht8 (exactVal_const _ _ (4 : ℤ)) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    (by decide) (by decide) (r := ((4 * cid.x : Nat) : ℤ)) (by
      simp only [IBin.eval, Option.map_some, Option.some.injEq]
      rw [show (cid.x : ℤ) * 4 = ((4 * cid.x : Nat) : ℤ) by push_cast; ring, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
  have hz1_a := exactVal_ibin_s64 (op := .mulLo) ht122 ht11 (by decide) (by decide) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := 0) (by simp [IBin.eval])
  have hz1 := exactVal_app2_int (f := .ibin .mulLo { basic := .s, width := .w64 }) rfl hz1_a (exactVal_const _ _ (-1 : ℤ)) (r := 0) (by decide)
  have hz2_a := exactVal_ibin_s64 (op := .mulLo) ht11 ht121 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (by decide) (by decide) (r := 0) (by simp [IBin.eval])
  have hz2_b := exactVal_ibin_s64 (op := .mulLo) hz2_a ht13 (by decide) (by decide) (by decide) (by decide) (r := 0) (by decide)
  have hz2 := exactVal_app2_int (f := .ibin .mulLo { basic := .s, width := .w64 }) rfl hz2_b (exactVal_const _ _ (-1 : ℤ)) (r := 0) (by decide)
  have hzz := exactVal_ibin_s64 (op := .add) hz1 hz2 (by decide) (by decide) (by decide) (by decide) (r := 0) (by decide)
  have hzz9 := exactVal_ibin_s64 (op := .add) hzz ht9 (by decide) (by decide) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    (r := ((4 * cid.x : Nat) : ℤ)) (by
      simp only [IBin.eval, zero_add, Option.map_some, Option.some.injEq]
      exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega))
  have ht124 := exactVal_ibin_s64 (op := .add) hzz9 ht123 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    (Nat.cast_nonneg _) (by omega) (r := ((4 * cid.x + t / 32 : Nat) : ℤ)) (by
      simp only [IBin.eval, Option.map_some, Option.some.injEq]
      rw [show ((4 * cid.x : Nat) : ℤ) + ((t / 32 : Nat) : ℤ) = ((4 * cid.x + t / 32 : Nat) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
  have e0 := evalInt_of_exactVal_noMath (by decide) ht121
  have e1 := evalInt_of_exactVal_noMath (by decide) ht124
  have e2 := evalInt_of_exactVal_noMath (by decide) ht122
  dsimp only [Numerics.t_367, Numerics.t_100] at e0 e1 e2
  cases isW3 with
  | false =>
    change List.mapM (evalInt envW M₀) [_, _, _, (Structural.summary.writes[2]'(by decide)).elem.indices[3]'(by decide)] = _
    rw [List.mapM_cons, e0, List.mapM_cons, e1, List.mapM_cons, e2, List.mapM_cons, hcol0]; rfl
  | true =>
    change List.mapM (evalInt envW M₀) [_, _, _, (Structural.summary.writes[3]'(by decide)).elem.indices[3]'(by decide)] = _
    rw [List.mapM_cons, e0, List.mapM_cons, e1, List.mapM_cons, e2, List.mapM_cons, hcol2]; rfl

/-- Unconditional functional correctness of `output.o` (`w_2`, `w_3`) under `Structural.SafeCombineAll`
alone — holds for ALL rows, including all-`-∞` rows where `scale = exp(-∞ - (+∞)) = 0` matches
`Tensor.softmax`. -/
theorem o_final_values :
    WriteExactValueAt (memSpec (𝕜 := ℝ)) Structural.summary Numerics.summary Structural.SafeCombineAll
      (Structural.summary.writes[2]'(by decide)) (Numerics.summary.writes[2]'(by decide)).ptxValue ∧
    WriteExactValueAt (memSpec (𝕜 := ℝ)) Structural.summary Numerics.summary Structural.SafeCombineAll
      (Structural.summary.writes[3]'(by decide)) (Numerics.summary.writes[3]'(by decide)).ptxValue := by
  have hboth : ∀ (isW3 : Bool),
      WriteExactValueAt (memSpec (𝕜 := ℝ)) Structural.summary Numerics.summary Structural.SafeCombineAll
        (Structural.summary.writes[if isW3 then 3 else 2]'(by cases isW3 <;> decide))
        (Numerics.summary.writes[if isW3 then 3 else 2]'(by cases isW3 <;> decide)).ptxValue := by
    intro isW3 L M₀ (sz : Sizes) s i cuts env hsafe hL hM hcells hspec hpre hcuts cid t iter
      hgrid hiter hguard hbase hruns layout hlay view hview idx hidx
    have cf := extract_coreFacts hsafe hL hpre (Nat.zero_lt_of_lt hgrid.1)
    have hcx : cid.x < L.nctaid.x := hgrid.1
    have hcy : cid.y < L.nctaid.y := hgrid.2.1
    have hcz : cid.z < L.nctaid.z := hgrid.2.2.1
    have ht : t < 128 := by simpa [show Structural.summary.ntid = 128 from rfl] using hgrid.2.2.2
    have hw_meta : (Structural.summary.writes[if isW3 then 3 else 2]'(by cases isW3 <;> decide)).loop = none ∧
        (Structural.summary.writes[if isW3 then 3 else 2]'(by cases isW3 <;> decide)).elem.view = 0 ∧
        (Structural.summary.writes[if isW3 then 3 else 2]'(by cases isW3 <;> decide)).span = 2 ∧
        (Numerics.summary.writes[if isW3 then 3 else 2]'(by cases isW3 <;> decide)).ptxValue =
          (if isW3 then Numerics.t_395 else Numerics.t_390) := by
      cases isW3 <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have hiter0 : iter = 0 := by rw [hw_meta.1] at hiter; exact hiter
    subst hiter0
    rw [hw_meta.1] at hbase hidx
    rw [write_o_indices_at (isW3 := isW3) cf hcx ht] at hidx; cases hidx
    have hpv := eval_w2_w3_val (isW3 := isW3) cf hsafe hL hM hcells hspec hpre hcuts hcx hcy hcz ht hbase hruns
    rw [hw_meta.2.2.2]
    refine ⟨_, hpv, ?_⟩
    intro k hk e he
    rw [hw_meta.2.2.1] at hk ⊢
    dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    rw [hw_meta.2.1] at hview
    dsimp only [List.getElem?_cons_zero] at hview
    injection hview with hv_eq; subst hv_eq
    rcases e with ⟨be, re, he', de, ⟨⟩⟩
    dsimp only [bumpLast, Shape.Index.toInts] at he
    injection he with hbe he; injection he with hre he; injection he with hhe he; injection he with hde _
    have htarget_bf16 : ∀ (offExpr : Layout.Expr) (p : ℤ) (target : SrcType),
        eval binding params L M₀ (Layout.Expr.var "params.o_ptr" + offExpr) = some (.pointer p target) →
        target = .float .bf16 := by
      intro offExpr p target hev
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
            lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, cf.hint_112] at h1
            exact ⟨_, h1.symm⟩
          obtain ⟨p0, rfl⟩ := hv1
          cases v2 with
          | int off => simp [SrcValue.add, SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.bf16] at hev; exact hev.2.symm
          | _ => simp [SrcValue.add] at hev
    have hB0 : 0 < sz.B := by have := cf.hB; omega
    have hH0 : 0 < sz.H := by have := cf.hH; omega
    have hr0 : 4 * cid.x + t / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    have hbe0 : be = ⟨0, hB0⟩ := Fin.ext (by dsimp only; omega)
    have hhe0 : he' = ⟨0, hH0⟩ := Fin.ext (by dsimp only; omega)
    have hre0 : re = ⟨4 * cid.x + t / 32, hr0⟩ := Fin.ext (by dsimp only; omega)
    subst hbe0; subst hhe0; subst hre0
    let lse_s : Tensor (WithBot ℝ) [sz.B, sz.H, sz.Lq, sz.Nsplit] := fun b h q j => i.softmax_lseaccum j b h q
    let o_s : Tensor ℝ [sz.B, sz.H, sz.Lq, sz.Nsplit, sz.D] := fun b h q j => i.oaccum j b h q
    have hgoal_sum : ∀ (cFin : Fin sz.D), de = cFin →
        SrcValue.Same (decodeVal (SrcType.float .bf16) (.num .bf16
          (((∑ k_s : Fin sz.Nsplit, softmaxWeight i cf.hB cf.hH ⟨4 * cid.x + t / 32, hr0⟩ k_s *
            i.oaccum k_s ⟨0, hB0⟩ ⟨0, hH0⟩ ⟨4 * cid.x + t / 32, hr0⟩ cFin : ℝ) : ExtReal ℝ))))
          (some (.real ((((Tensor.matmul (Tensor.softmax lse_s) o_s)
            ⟨0, hB0⟩ ⟨0, hH0⟩ ⟨4 * cid.x + t / 32, hr0⟩ de : ℝ) : ExtReal ℝ)))) := by
      intro cFin hde_eq; subst hde_eq
      refine srcValue_same_float_num ?_
      dsimp only [lse_s, o_s, Tensor.matmul, Tensor.MatMul.matmul, Tensor.memo, Tensor.memoBox, Tensor.Memo.get]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [softmaxWeight_eq_spec]
    rcases k with _ | _ | k
    · refine ⟨_, by rw [valElementOf_span2]; rfl, fun f_l _ p target hev => ?_⟩
      dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, cast_eq] at hev ⊢
      rw [htarget_bf16 _ p target hev, Spec.Lowering.srcValue_real]
      exact hgoal_sum _ (Fin.ext (by change (de : ℕ) = 4 * (t % 32) + (if isW3 then 2 else 0); split_ifs at hde ⊢ <;> omega))
    · refine ⟨_, by rw [valElementOf_span2]; rfl, fun f_l _ p target hev => ?_⟩
      dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, cast_eq] at hev ⊢
      rw [htarget_bf16 _ p target hev, Spec.Lowering.srcValue_real]
      exact hgoal_sum _ (Fin.ext (by change (de : ℕ) = 4 * (t % 32) + (if isW3 then 2 else 0) + 1; split_ifs at hde ⊢ <;> omega))
    · omega
  exact ⟨hboth false, hboth true⟩

set_option maxHeartbeats 4000000 in
/-- Full release-clean Functional Correctness (`AllFinalValuesUnder`) for
`flash_fwd_splitkv_combine_kernel` (`f85840f010`, `Log_max_splits = 7`) over `ℝ`
under `SafeCombineFinalValues`. -/
theorem final_values :
    AllFinalValuesUnder (memSpec (𝕜 := ℝ)) Structural.summary Numerics.summary SafeCombineFinalValues where
  writes_len := by decide
  writes_aligned := by
    intro j hj
    have hj4 : j < 4 := by simpa [Structural.summary] using hj
    rcases j with _ | _ | _ | _ | j <;> first | (exact ⟨rfl, rfl, rfl⟩) | omega
  write_values := by
    intro j hj L M₀ (sz : Sizes) (s : Unit) (i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq) cuts env hsafe_fv hL hM hcells hspec hpre hcuts cid t iter
      hgrid hiter hguard hbase hruns layout hlay view hview idx hidx
    have hj4 : j < 4 := by simpa [Structural.summary] using hj
    rcases j with _ | _ | _ | _ | j
    · -- `j = 0` (`w_0`: `output.softmax_lse`, `unpadded_lse = 0`, `span = 1`)
      have cf := extract_coreFacts hsafe_fv.1 hL hpre (Nat.zero_lt_of_lt hgrid.1)
      have hcx : cid.x < L.nctaid.x := hgrid.1
      have hcy : cid.y < L.nctaid.y := hgrid.2.1
      have hcz : cid.z < L.nctaid.z := hgrid.2.2.1
      have ht : t < 128 := by simpa [show Structural.summary.ntid = 128 from rfl] using hgrid.2.2.2
      have hiter0 : iter = 0 := hiter
      subst hiter0
      set envW := cutIterEnv cuts L cid t none 0
      have htid_w : envW .tid = some (.int t) := by simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
      have hv_w : ∀ v z, (if v == .tid then some (t : ℤ) else none) = some z → envW v = some (.int z) := by
        intro v z hv'; split_ifs at hv' with hv; cases hv'; rw [beq_iff_eq.mp hv]; exact htid_w
      have ht_ok : t < 128 ∧ t % 32 = 0 := by
        have hgd_ex : exactVal envW M₀ (.app2 (.pbin .and) Numerics.t_382 Numerics.t_383) = some (.int 1) := by
          have heq : (Structural.summary.writes[0]'(by decide)).guard = .app2 (.pbin .and) Numerics.t_382 Numerics.t_383 :=
            symEq_eq (by decide)
          rw [heq] at hguard
          rwa [exactVal, readExp_of_noMathOps (by decide)]
        have ht71 := (exactVal_pbin_and_eq_one hgd_ex).1
        have hchk_t71 : ((List.range 128).all fun t0 =>
            evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_382 ==
              some (if t0 < 128 ∧ t0 % 32 = 0 then 1 else 0)) = true := by decide
        have hev71 := exactVal_of_evalPureIntOver (env := envW) (M₀ := M₀) hv_w (fun _ _ h => by cases h)
          (beq_iff_eq.mp (List.all_eq_true.mp hchk_t71 t (List.mem_range.mpr ht)))
        rw [ht71] at hev71; split_ifs at hev71 with h <;> simp_all
      have hr : 4 * cid.x + t / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
      let r : Fin sz.Lq := ⟨4 * cid.x + t / 32, hr⟩
      let keep : Finset (Fin sz.Nsplit) := Finset.univ.filter (fun j => i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r ≠ ⊥)
      have hne : keep.Nonempty := by
        obtain ⟨s0, hs0_lt, v0, x0, hld0, hfp0⟩ := hsafe_fv.2 (4 * cid.x + t / 32) hr
        refine ⟨⟨s0, hs0_lt⟩, ?_⟩
        simp only [keep, Finset.mem_filter, Finset.mem_univ, true_and]
        have hev0 : eval binding params L M₀ ((Layout.Expr.var "params.softmax_lseaccum_ptr") +
            ((((((s0 : ℕ) : Layout.Expr) * Layout.Expr.var "params.b" + (0 : ℕ)) * Layout.Expr.var "params.h" + (0 : ℕ)) *
              Layout.Expr.var "params.seqlen_q") + ((4 * cid.x + t / 32 : ℕ) : Layout.Expr))) =
            some (.pointer (paramInt L 168 .w64 + ((s0 * sz.Lq + (4 * cid.x + t / 32) : Nat) : ℤ) * 4) (.float .fp32)) := by
          have p176 := (hL.intParam_facts (off := 176) (w := .w32) (by decide) (by decide)).2.1
          have p96 := (hL.intParam_facts (off := 96) (w := .w32) (by decide) (by decide)).2.1
          have p180 := (hL.intParam_facts (off := 180) (w := .w32) (by decide) (by decide)).2.1
          have hp176 : paramInt L 176 .w32 = 1 := by
            have := cf.hload_176; simp [paramInt, Mem.intAt?, MemRead.intAt?, this]
          have hp96 : paramInt L 96 .w32 = 1 := by
            have := cf.hload_96; simp [paramInt, Mem.intAt?, MemRead.intAt?, this]
          have hp180 : paramInt L 180 .w32 = (sz.Lq : ℤ) := by
            have := cf.hload_180; simp [paramInt, Mem.intAt?, MemRead.intAt?, this]
          rw [hp176] at p176; rw [hp96] at p96; rw [hp180] at p180
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
            cf.hint_168, p176, p96, p180, signedBits, Width.bits, show (sz.Lq : ℤ) < 2147483648 by have := cf.hLq_128; omega]
          push_cast; ring
        have hlow_lse := hpre.2
        dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_splitkv_combine_kernel_spec, Spec.Lowering.lower] at hlow_lse
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hlow_lse
        have hlse_holds := hlow_lse.2.1
        dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
          Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar] at hlse_holds
        rw [Spec.Lowering.Tolerance.holds_none] at hlse_holds
        have hsame := hlse_holds ⟨⟨s0, hs0_lt⟩, ⟨0, by have := cf.hB; omega⟩, ⟨0, by have := cf.hH; omega⟩, r, ()⟩
        dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
          Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, Spec.Lowering.deref,
          Option.map_some, cast_eq, Spec.Lowering.Tolerance.elemHolds_none] at hsame
        simp only [Spec.Lowering.absent_extendedReal, Bool.false_eq_true, ↓reduceIte, Spec.Lowering.srcValue_extendedReal,
          Spec.Lowering.Tolerance.elemHolds_none] at hsame
        rw [hev0] at hsame
        have hnn : 0 ≤ paramInt L 168 .w64 + ((s0 * sz.Lq + (4 * cid.x + t / 32) : Nat) : ℤ) * 4 := by
          have hvm := (hspec.2.2.2.2.2 sz s i hpre).1 _ hlay
          dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
          injection hlay with hlay_eq; subst hlay_eq
          exact (hvm.1 _ (List.mem_cons_of_mem _ List.mem_cons_self) _ rfl
            ⟨⟨s0, hs0_lt⟩, ⟨0, by have := cf.hB; omega⟩, ⟨0, by have := cf.hH; omega⟩, r, ()⟩ _ _ .w32 hev0 rfl).1
        simp only [Option.bind_some, Spec.Lowering.read, SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32,
          show ¬ (paramInt L 168 .w64 + ((s0 * sz.Lq + (4 * cid.x + t / 32) : Nat) : ℤ) * 4 < 0) by omega,
          ↓reduceIte, hld0, SrcType.decode, SrcValue.Same] at hsame
        intro hbot; rw [hbot] at hsame
        cases v0 with
        | num F y =>
          dsimp only at hsame
          split_ifs at hsame with hF
          · subst hF; simp [FP.ofVal, FloatFormat.fp32] at hfp0; subst hfp0; simp at hsame
          · simp at hsame
        | int _ => simp at hsame
        | pair _ _ => simp at hsame
      have hbase0 : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env := hbase
      have ht_lse_ev := (eval_lse_and_scale (tv := t) (kv := 0) cf hsafe_fv.1 hL hM hspec hpre hcuts hcx hcy hcz ht_ok.1 hbase0 hruns).1
      have hne' : (Finset.univ.filter (fun j : Fin sz.Nsplit => i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ ⟨4 * cid.x + t / 32, hr⟩ ≠ ⊥)).Nonempty := hne
      simp only [hne', ↓reduceIte] at ht_lse_ev
      have henv_eq : envAt env 0 (t : ℤ) 0 = env := by
        funext v; simp only [envAt]
        by_cases h1 : v = .tid
        · subst h1; rw [hbase0 _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : v = .iter 0
          · subst h2; rw [hbase0 _ rfl]; simp [writeBaseEnv, envAt]
          · simp [h2]
      rw [henv_eq] at ht_lse_ev
      have hidx_w0 : idx = [0, 0, ((4 * cid.x + t / 32 : Nat) : ℤ)] := by
        have h464_w : exactVal envW M₀ (.var (.param 464 .w8)) = some (.int 0) := by
          rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_464]
        have h465_w : exactVal envW M₀ (.var (.param 465 .w8)) = some (.int 0) := by
          rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_465]
        have ht7_w : exactVal envW M₀ (.app2 (.pbin .and)
            (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 465 .w8)) (.const 0))
            (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0))) = some (.int 1) :=
          exactVal_app2_int rfl
            (exactVal_setp_s64 (c := .eq) h465_w (exactVal_const _ _ 0) (by decide) (by decide) (by decide) (by decide))
            (exactVal_setp_s64 (c := .eq) h464_w (exactVal_const _ _ 0) (by decide) (by decide) (by decide) (by decide)) rfl
        have hchk_t3 : ((List.range 128).all fun t0 =>
            let t3 : SymTerm := .app2 (.ibin .div { basic := .s, width := .w32 }) (.var .tid) (.const 32)
            evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) (.app1 (.cvt true .w32 false .w64 .w64) t3) == some ((t0 / 32 : Nat) : ℤ)) = true := by decide
        have ht3_64 := exactVal_of_evalPureIntOver (env := envW) (M₀ := M₀) hv_w (fun _ _ h => by cases h)
          (beq_iff_eq.mp (List.all_eq_true.mp hchk_t3 t (List.mem_range.mpr ht_ok.1)))
        have hcx_ev : exactVal envW M₀ (.var (.sreg .ctaidX)) = some (.int (cid.x : ℤ)) := by
          rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, Launch.sreg]
        have h96_ev : exactVal envW M₀ (.var (.param 96 .w32)) = some (.int 1) := by
          rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_96]
        have h180_ev : exactVal envW M₀ (.var (.param 180 .w32)) = some (.int (sz.Lq : ℤ)) := by
          rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_180]
        have ht8 := exactVal_cvt_s32_to_s64 (dstS := false) hcx_ev (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
        have ht9 := exactVal_ibin_s64 (op := .mulLo) ht8 (exactVal_const envW M₀ (4 : ℤ))
          (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (by decide) (by decide)
          (r := ((4 * cid.x : Nat) : ℤ)) (by
            simp only [IBin.eval, Option.map_some, Option.some.injEq]
            rw [show (cid.x : ℤ) * 4 = ((4 * cid.x : Nat) : ℤ) by push_cast; ring, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
        have ht10 := exactVal_ibin_s64 (op := .add) ht9 ht3_64
          (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega)
          (r := ((4 * cid.x + t / 32 : Nat) : ℤ)) (by
            simp only [IBin.eval, Option.map_some, Option.some.injEq]
            rw [show ((4 * cid.x : Nat) : ℤ) + ((t / 32 : Nat) : ℤ) = ((4 * cid.x + t / 32 : Nat) : ℤ) by push_cast; ring,
              Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
        have ht11 := exactVal_cvt_s32_to_s64 (dstS := false) h180_ev (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
        have ht13 := exactVal_cvt_s32_to_s64 (dstS := false) h96_ev (by decide) (by decide)
        have ht12 := exactVal_ibin_s64 (op := .div) ht10 ht11 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
          (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := 0) (by
            simp only [IBin.eval, show (sz.Lq : ℤ) ≠ 0 by omega, show (sz.Lq : ℤ) ≠ -1 by omega,
              false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
            rw [Int.tdiv_eq_ediv_of_nonneg (Nat.cast_nonneg _), Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by omega)]; rfl)
        have ht19 := exactVal_ibin_s64 (op := .rem) ht10 ht11 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
          (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := ((4 * cid.x + t / 32 : Nat) : ℤ)) (by
            simp only [IBin.eval, show (sz.Lq : ℤ) ≠ 0 by omega, show (sz.Lq : ℤ) ≠ -1 by omega,
              reduceCtorEq, false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
            rw [Int.tmod_eq_emod_of_nonneg (Nat.cast_nonneg _), Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega),
              Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
        have hd13 := exactVal_ibin_s64 (op := .div) ht12 ht13 (by decide) (by decide) (by decide) (by decide) (r := 0) (by decide)
        have hr13 := exactVal_ibin_s64 (op := .rem) ht12 ht13 (by decide) (by decide) (by decide) (by decide) (r := 0) (by decide)
        have hsel_eval : ∀ {a b : SymTerm} {va : ℤ}, noMathOps a = true → exactVal envW M₀ a = some (.int va) →
            evalInt envW M₀ (.app3 .selp (.app2 (.pbin .and)
              (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 465 .w8)) (.const 0))
              (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0))) a b) = some va := by
          intro a b va hnm ha
          have ht7_ev : (SymTerm.app2 (.pbin .and)
              (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 465 .w8)) (.const 0))
              (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 464 .w8)) (.const 0))).evalVal envW M₀ = some (.int 1) := by
            rwa [exactVal, readExp_of_noMathOps (by decide)] at ht7_w
          have ha_ev : a.evalVal envW M₀ = some (.int va) := by rwa [exactVal, readExp_of_noMathOps hnm] at ha
          unfold evalInt; rw [SymTerm.evalVal]; simp only [Option.bind_eq_bind, ht7_ev, Option.bind_some, ↓reduceIte, ha_ev]
        change List.mapM (evalInt envW M₀) [_, _, _] = some idx at hidx
        rw [List.mapM_cons, hsel_eval (by decide) hd13,
            List.mapM_cons, hsel_eval (by decide) hr13,
            List.mapM_cons, hsel_eval (by decide) ht19] at hidx
        simp only [List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hidx
        exact hidx.symm
      rw [hidx_w0] at *
      refine ⟨_, ht_lse_ev, ?_⟩
      intro k hk e he
      have hk0 : k = 0 := by change k < 1 at hk; omega
      subst hk0
      dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
      injection hlay with hlay_eq; subst hlay_eq
      dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
      injection hview with hv_eq; subst hv_eq
      rcases e with ⟨be, he', re, ⟨⟩⟩
      dsimp only [bumpLast, Shape.Index.toInts] at he
      injection he with hbe he; injection he with hhe he; injection he with hre _
      have hB0 : 0 < sz.B := by have := cf.hB; omega
      have hH0 : 0 < sz.H := by have := cf.hH; omega
      have hbe0 : be = ⟨0, hB0⟩ := Fin.ext (by dsimp only; omega)
      have hhe0 : he' = ⟨0, hH0⟩ := Fin.ext (by dsimp only; omega)
      have hre0 : re = r := Fin.ext (by dsimp only [r]; omega)
      subst hbe0; subst hhe0; subst hre0
      have htarget_fp32 : ∀ (offExpr : Layout.Expr) (p : ℤ) (target : SrcType),
          eval binding params L M₀ (Layout.Expr.var "params.softmax_lse_ptr" + offExpr) = some (.pointer p target) →
          target = .float .fp32 := by
        intro offExpr p target hev
        dsimp only [Spec.Lowering.eval] at hev
        cases h1 : srcVar binding params L "params.softmax_lse_ptr" with
        | none => simp [h1] at hev
        | some v1 =>
          rw [h1] at hev
          cases h2 : eval binding params L M₀ offExpr with
          | none => simp [h2] at hev
          | some v2 =>
            rw [h2] at hev
            have hv1 : ∃ p0, v1 = .pointer p0 (.float .fp32) := by
              lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, cf.hint_160] at h1
              exact ⟨_, h1.symm⟩
            obtain ⟨p0, rfl⟩ := hv1
            cases v2 with
            | int off => simp [SrcValue.add, SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32] at hev; exact hev.2.symm
            | _ => simp [SrcValue.add] at hev
      refine ⟨_, valElementOf_span1 _, fun f_l _ p target hev => ?_⟩
      dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, cast_eq] at hev ⊢
      rw [htarget_fp32 _ p target hev, Spec.Lowering.srcValue_extendedReal]
      dsimp only [Tensor.logsumexp, Tensor.Rows.reduceRows, Tensor.LogSumExp.lse, Tensor.memo, Tensor.memoBox, Tensor.Memo.get, Spec.Shape.Tensor]
      split_ifs with hcond
      · exact srcValue_same_float_num rfl
      · exfalso; apply hcond; obtain ⟨j0, hj0⟩ := hne; exact ⟨j0, by simpa [GetElem.getElem] using (Finset.mem_filter.mp hj0).2⟩
    · -- `j = 1` (`w_1`: `unpadded_lse ≠ 0` — VACUOUS under `SafeCombineAll`!)
      exfalso
      have cf := extract_coreFacts hsafe_fv.1 hL hpre (Nat.zero_lt_of_lt hgrid.1)
      have hiter0 : iter = 0 := hiter; subst hiter0
      set envW := cutIterEnv cuts L cid t none 0
      have hgd_ex : exactVal envW M₀ Numerics.w_1.guard = some (.int 1) := by
        have heq : (Structural.summary.writes[1]'(by decide)).guard = Numerics.w_1.guard := symEq_eq (by decide)
        rw [heq] at hguard
        rwa [exactVal, readExp_of_noMathOps (by decide)]
      have hnt72 := (exactVal_pbin_and_eq_one (exactVal_pbin_and_eq_one hgd_ex).1).2
      have hcta := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envW) cf hgrid.1 (fun _ _ _ _ _ _ => rfl)
      have hnt72_0 : exactVal envW M₀ (.app1 .pnot Numerics.t_383) = some (.int 0) :=
        exactVal_app1_int rfl hcta.2.2.2.2.2.2.1 rfl
      rw [hnt72_0] at hnt72; cases hnt72
    · exact o_final_values.1 L M₀ sz s i cuts env hsafe_fv.1 hL hM hcells hspec hpre hcuts cid t iter
        hgrid hiter hguard hbase hruns layout hlay view hview idx hidx
    · exact o_final_values.2 L M₀ sz s i cuts env hsafe_fv.1 hL hM hcells hspec hpre hcuts cid t iter
        hgrid hiter hguard hbase hruns layout hlay view hview idx hidx
    · omega

/-! ## 8. Formal Disproof of Unconditional `output.softmax_lse` Under `Structural.SafeCombineAll`
(All-`-∞` Sentinel Mismatch: Kernel Writes `+∞`, Spec Specifies `-∞`) -/

private def writeRange (m : Mem ℝ) (base step : Addr) (c : Cell ℝ) : Nat → Mem ℝ
  | 0 => m
  | n + 1 => (writeRange m base step c n).wr (base + n * step) (some c)

private theorem rd_writeRange_hit (m : Mem ℝ) (base step : Addr) (c : Cell ℝ) (hstep : 0 < step) :
    ∀ n k, k < n → (writeRange m base step c n).rd (base + k * step) = some c
  | 0, _, hk => by omega
  | n + 1, k, hk => by
    dsimp only [writeRange]
    by_cases hkn : k = n
    · subst hkn; exact Mem.rd_wr_eq _ _ _
    · have hne : base + n * step ≠ base + k * step := by
        intro heq
        have : n * step = k * step := Nat.add_left_cancel heq
        exact hkn (Nat.eq_of_mul_eq_mul_right hstep this).symm
      rw [Mem.rd_wr_ne _ _ hne]
      exact rd_writeRange_hit m base step c hstep n k (by omega)

private theorem rd_writeRange_cases (m : Mem ℝ) (base step : Addr) (c : Cell ℝ) :
    ∀ n a, (writeRange m base step c n).rd a = some c ∨
      ((writeRange m base step c n).rd a = m.rd a ∧ ∀ k < n, a ≠ base + k * step)
  | 0, a => Or.inr ⟨rfl, fun _ hk => by omega⟩
  | n + 1, a => by
    dsimp only [writeRange]
    by_cases heq : base + n * step = a
    · subst heq; exact Or.inl (Mem.rd_wr_eq _ _ _)
    · rw [Mem.rd_wr_ne _ _ heq]
      rcases rd_writeRange_cases m base step c n a with h | ⟨hm, hne⟩
      · exact Or.inl h
      · refine Or.inr ⟨hm, fun k hk => ?_⟩
        by_cases hkn : k = n
        · subst hkn; exact Ne.symm heq
        · exact hne k (by omega)

private theorem rd_writeRange_loc (m : Mem ℝ) (base step : Addr) (c : Cell ℝ) :
    ∀ n a, (writeRange m base step c n).rd a ≠ m.rd a → ∃ k < n, a = base + k * step
  | 0, _, h => absurd rfl h
  | n + 1, a, h => by
    dsimp only [writeRange] at h
    by_cases heq : base + n * step = a
    · exact ⟨n, Nat.lt_succ_self n, heq.symm⟩
    · rw [Mem.rd_wr_ne _ _ heq] at h
      obtain ⟨k, hk, rfl⟩ := rd_writeRange_loc m base step c n a h
      exact ⟨k, by omega, rfl⟩

private theorem load_of_rd_some {m : Mem ℝ} {a : Addr} {w : Width} {v : Val ℝ}
    (h : m.rd a = some ⟨w, v⟩) : MemRead.load m a w = some v := by
  unfold MemRead.load MemRead.cellAt?
  rw [Mem.memRead_rd, h]; simp

private theorem intAt?_of_rd_int {m : Mem ℝ} {a : Addr} {w : Width} {z : ℤ}
    (h : m.rd a = some ⟨w, .int z⟩) :
    MemRead.load m a w = some (.int z) ∧ MemRead.intAt? m a w = some z := by
  have hl := load_of_rd_some h
  exact ⟨hl, by simp [MemRead.intAt?, hl]⟩

private def paramMemNegInf : Mem ℝ :=
  (((((((((((((((Mem.empty
    |>.wr 96  (some ⟨.w32, .int 1⟩))
    |>.wr 112 (some ⟨.w64, .int 32768⟩))
    |>.wr 120 (some ⟨.w64, .int 4096⟩))
    |>.wr 128 (some ⟨.w64, .int 512⟩))
    |>.wr 136 (some ⟨.w64, .int 128⟩))
    |>.wr 144 (some ⟨.w64, .int 128⟩))
    |>.wr 160 (some ⟨.w64, .int 65536⟩))
    |>.wr 168 (some ⟨.w64, .int 16384⟩))
    |>.wr 176 (some ⟨.w32, .int 1⟩))
    |>.wr 180 (some ⟨.w32, .int 4⟩))
    |>.wr 192 (some ⟨.w32, .int 128⟩))
    |>.wr 204 (some ⟨.w32, .int 128⟩))
    |>.wr 444 (some ⟨.w32, .int 2⟩))
    |>.wr 464 (some ⟨.w8,  .int 0⟩))
    |>.wr 465 (some ⟨.w8,  .int 0⟩))

private def LNegInf : Launch ℝ := {
  param := paramMemNegInf
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨128, 1, 1⟩
}

private def MNegInf : Mem ℝ :=
  writeRange
    (writeRange Mem.empty 4096 4 ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩ 1024)
    16384 4 ⟨.w32, .num .fp32 (⊥ : ExtReal ℝ)⟩ 8

private def szNegInf : Sizes := { Nsplit := 2, B := 1, H := 1, D := 128, Lq := 4 }
private def sNegInf : (memSpec (𝕜 := ℝ)).State szNegInf := ()
private def iNegInf : (memSpec (𝕜 := ℝ)).In szNegInf := {
  oaccum := fun _ _ _ _ _ => 0
  softmax_lseaccum := fun _ _ _ _ => ⊥
}

private theorem paramNegInf_rd :
    paramMemNegInf.rd 96  = some ⟨.w32, .int 1⟩ ∧
    paramMemNegInf.rd 112 = some ⟨.w64, .int 32768⟩ ∧
    paramMemNegInf.rd 120 = some ⟨.w64, .int 4096⟩ ∧
    paramMemNegInf.rd 128 = some ⟨.w64, .int 512⟩ ∧
    paramMemNegInf.rd 136 = some ⟨.w64, .int 128⟩ ∧
    paramMemNegInf.rd 144 = some ⟨.w64, .int 128⟩ ∧
    paramMemNegInf.rd 160 = some ⟨.w64, .int 65536⟩ ∧
    paramMemNegInf.rd 168 = some ⟨.w64, .int 16384⟩ ∧
    paramMemNegInf.rd 176 = some ⟨.w32, .int 1⟩ ∧
    paramMemNegInf.rd 180 = some ⟨.w32, .int 4⟩ ∧
    paramMemNegInf.rd 192 = some ⟨.w32, .int 128⟩ ∧
    paramMemNegInf.rd 204 = some ⟨.w32, .int 128⟩ ∧
    paramMemNegInf.rd 444 = some ⟨.w32, .int 2⟩ ∧
    paramMemNegInf.rd 464 = some ⟨.w8,  .int 0⟩ ∧
    paramMemNegInf.rd 465 = some ⟨.w8,  .int 0⟩ := by
  simp only [paramMemNegInf, Mem.rd_wr_ne, Mem.rd_wr_eq, ne_eq, Nat.reduceEqDiff, not_false_eq_true, and_self]

private theorem rd_MNegInf_spec : ∀ b c, MNegInf.rd b = some c →
    (c.w = .w32 ∧ (∃ x, c.v = .num .fp32 x) ∧
      ((∃ k < 1024, b = 4096 + k * 4) ∨ (∃ k < 8, b = 16384 + k * 4))) := by
  intro b c hc
  unfold MNegInf at hc
  rcases rd_writeRange_cases _ 16384 4 ⟨.w32, .num .fp32 (⊥ : ExtReal ℝ)⟩ 8 b with h | ⟨hm, _⟩
  · have hloc : ∃ k < 8, b = 16384 + k * 4 := by
      by_cases hsame : (writeRange Mem.empty 4096 4 ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩ 1024).rd b =
          some ⟨.w32, .num .fp32 (⊥ : ExtReal ℝ)⟩
      · rcases rd_writeRange_cases Mem.empty 4096 4 ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩ 1024 b with h0 | ⟨h0, _⟩
        · rw [h0] at hsame; simp at hsame
        · rw [h0, Mem.rd_empty] at hsame; cases hsame
      · exact rd_writeRange_loc _ 16384 4 _ 8 b (by rw [h]; exact Ne.symm hsame)
    rw [h] at hc; cases hc
    exact ⟨rfl, ⟨⊥, rfl⟩, Or.inr hloc⟩
  · rw [hm] at hc
    have hloc : ∃ k < 1024, b = 4096 + k * 4 :=
      rd_writeRange_loc Mem.empty 4096 4 _ 1024 b (by rw [hc, Mem.rd_empty]; simp)
    rcases rd_writeRange_cases Mem.empty 4096 4 ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩ 1024 b with h0 | ⟨h0, _⟩
    · rw [h0] at hc; cases hc; exact ⟨rfl, ⟨((0 : ℝ) : ExtReal ℝ), rfl⟩, Or.inl hloc⟩
    · rw [h0, Mem.rd_empty] at hc; cases hc

private theorem cellsDisjoint_MNegInf : MemRead.CellsDisjoint MNegInf := by
  intro a b c₁ c₂ h1 h2 hne
  rw [Mem.memRead_rd] at h1 h2
  obtain ⟨hw1, -, hloc1⟩ := rd_MNegInf_spec a c₁ h1
  obtain ⟨hw2, -, hloc2⟩ := rd_MNegInf_spec b c₂ h2
  rw [hw1, hw2]; simp only [Width.bytes]
  rcases hloc1 with ⟨k1, hk1, rfl⟩ | ⟨k1, hk1, rfl⟩ <;>
    rcases hloc2 with ⟨k2, hk2, rfl⟩ | ⟨k2, hk2, rfl⟩ <;> omega

private theorem memIntFits_MNegInf : MemIntFits MNegInf := by
  intro a w z hload
  unfold MemRead.load at hload
  have hor_split : ∀ {o1 o2 : Option (Val ℝ)}, (o1 <|> o2) = some (.int z) → o1 = some (.int z) ∨ o2 = some (.int z) := by
    intro o1 o2 h; cases o1 with | none => exact Or.inr h | some v => exact Or.inl h
  rcases hor_split hload with h1 | h2345
  · unfold MemRead.cellAt? at h1; rw [Mem.memRead_rd] at h1
    cases hrd : MNegInf.rd a with
    | none => simp [hrd] at h1
    | some c =>
      obtain ⟨_, ⟨x, hval⟩, _⟩ := rd_MNegInf_spec a c hrd
      simp [hrd, hval] at h1
  · rcases hor_split h2345 with h2 | h345
    · split_ifs at h2; simp only [Option.some.injEq, Val.int.injEq] at h2; subst h2; cases w <;> decide
    · rcases hor_split h345 with h3 | h45
      · cases hw : w.half? with
        | none => simp [hw] at h3
        | some hw' =>
          simp only [hw, Option.bind_eq_bind, Option.bind_some] at h3
          cases hlo : MemRead.cellAt? MNegInf a hw' <;> simp only [hlo, Option.bind_some, Option.bind_none, reduceCtorEq] at h3
          cases hhi : MemRead.cellAt? MNegInf (a + hw'.bytes) hw' <;> simp [hhi] at h3
      · rcases hor_split h45 with h4 | h5
        · obtain ⟨_, ⟨d, cw⟩, _, hw_eq, hfn, _⟩ := List.findSome?_eq_some_iff.mp h4
          have hmem_w : (d, cw) ∈ w.wider := by rw [hw_eq]; simp
          have hd_pos : ∃ d', d = d' + 1 := by
            cases w <;> simp only [Width.wider, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_w <;>
              rcases hmem_w with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, rfl⟩
          obtain ⟨d', rfl⟩ := hd_pos
          dsimp only at hfn; split_ifs at hfn
          unfold MemRead.cellAt? at hfn; rw [Mem.memRead_rd] at hfn
          cases hrd : MNegInf.rd (a - a % cw.bytes) with
          | none => simp [hrd] at hfn
          | some c =>
            obtain ⟨hwc, ⟨x, hval⟩, _⟩ := rd_MNegInf_spec _ c hrd
            by_cases hcw : c.w = cw <;> simp [hrd, hcw, hval, Val.partAt, Val.intSliceAt] at hfn
        · have h5_unfold : MemRead.loadParts MNegInf 4 a w =
              (do let hw' ← w.half?
                  let v1 ← MemRead.cellAt? MNegInf a hw' <|> MemRead.loadParts MNegInf 3 a hw'
                  let v2 ← MemRead.cellAt? MNegInf (a + hw'.bytes) hw' <|> MemRead.loadParts MNegInf 3 (a + hw'.bytes) hw'
                  pure (v1.pair v2)) := rfl
          rw [h5_unfold] at h5
          cases hw : w.half? with
          | none => simp [hw] at h5
          | some hw' =>
            simp only [hw, Option.bind_eq_bind, Option.bind_some] at h5
            cases hp1 : (MemRead.cellAt? MNegInf a hw' <|> MemRead.loadParts MNegInf 3 a hw') <;>
              simp only [hp1, Option.bind_some, Option.bind_none, reduceCtorEq] at h5
            cases hp2 : (MemRead.cellAt? MNegInf (a + hw'.bytes) hw' <|> MemRead.loadParts MNegInf 3 (a + hw'.bytes) hw') <;>
              simp [hp2] at h5

private theorem launchFits_LNegInf : Structural.summary.LaunchFits (memSpec (𝕜 := ℝ)).block LNegInf := by
  obtain ⟨r96, r112, r120, r128, r136, r144, r160, r168, r176, r180, _, r204, r444, r464, r465⟩ := paramNegInf_rd
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_⟩
  intro p hp
  have hp' : p ∈ [(444, Width.w32), (96, Width.w32), (176, Width.w32), (180, Width.w32), (168, Width.w64),
      (120, Width.w64), (204, Width.w32), (464, Width.w8), (160, Width.w64), (465, Width.w8),
      (112, Width.w64), (128, Width.w64), (144, Width.w64), (136, Width.w64)] := hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
  have mkp : ∀ {off : Nat} {w : Width} {z : ℤ},
      paramMemNegInf.rd off = some ⟨w, .int z⟩ → 0 ≤ z → z < 2 ^ w.bits →
      ParamFits LNegInf off w ∧ 0 ≤ paramInt LNegInf off w ∧ paramInt LNegInf off w < 2 ^ w.bits := by
    intro off w z hrd hz0 hz1
    have hi := (intAt?_of_rd_int hrd).2
    exact ⟨by simp [ParamFits, LNegInf, hi],
      by simp [paramInt, LNegInf, Mem.intAt?, hi, hz0],
      by simp [paramInt, LNegInf, Mem.intAt?, hi, hz1]⟩
  rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (mkp r444 (by decide) (by decide))
  · exact Or.inl (mkp r96  (by decide) (by decide))
  · exact Or.inl (mkp r176 (by decide) (by decide))
  · exact Or.inl (mkp r180 (by decide) (by decide))
  · exact Or.inl (mkp r168 (by decide) (by decide))
  · exact Or.inl (mkp r120 (by decide) (by decide))
  · exact Or.inl (mkp r204 (by decide) (by decide))
  · exact Or.inl (mkp r464 (by decide) (by decide))
  · exact Or.inl (mkp r160 (by decide) (by decide))
  · exact Or.inl (mkp r465 (by decide) (by decide))
  · exact Or.inl (mkp r112 (by decide) (by decide))
  · exact Or.inl (mkp r128 (by decide) (by decide))
  · exact Or.inl (mkp r144 (by decide) (by decide))
  · exact Or.inl (mkp r136 (by decide) (by decide))

private theorem safeCombineAll_LNegInf : Structural.SafeCombineAll LNegInf MNegInf szNegInf := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, r464, r465⟩ := paramNegInf_rd
  have i464 := (intAt?_of_rd_int r464).2
  have i465 := (intAt?_of_rd_int r465).2
  refine ⟨⟨by simp [paramInt, LNegInf, Mem.intAt?, i464],
           by simp [paramInt, LNegInf, Mem.intAt?, i465],
           by decide, by decide⟩, by decide, by decide, by decide⟩

private theorem hMNegInf_o : ∀ (k : ℕ), k < 1024 → MemRead.load MNegInf (4096 + k * 4) .w32 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) := by
  intro k hk
  refine load_of_rd_some ?_
  unfold MNegInf
  let m0 := writeRange Mem.empty 4096 4 ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩ 1024
  rcases rd_writeRange_cases m0 16384 4 ⟨.w32, .num .fp32 (⊥ : ExtReal ℝ)⟩ 8 (4096 + k * 4) with h | ⟨hm, _⟩
  · exfalso
    have hloc := rd_writeRange_loc m0 16384 4 ⟨.w32, .num .fp32 (⊥ : ExtReal ℝ)⟩ 8 (4096 + k * 4) (by
      rw [h, rd_writeRange_hit Mem.empty 4096 4 _ (by decide) 1024 k hk]; intro heq; cases heq)
    obtain ⟨j, hj, heq⟩ := hloc
    change (4096 + k * 4 : ℕ) = (16384 + j * 4 : ℕ) at heq
    omega
  · rw [hm]; exact rd_writeRange_hit Mem.empty 4096 4 _ (by decide) 1024 k hk

private theorem hMNegInf_lse : ∀ (k : ℕ), k < 8 → MemRead.load MNegInf (16384 + k * 4) .w32 = some (.num .fp32 (⊥ : ExtReal ℝ)) :=
  fun k hk => load_of_rd_some (rd_writeRange_hit _ 16384 4 _ (by decide) 8 k hk)

set_option maxHeartbeats 8000000 in
private theorem pre_NegInf :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec szNegInf) params binding LNegInf).pre sNegInf iNegInf MNegInf := by
  obtain ⟨r96, r112, r120, r128, r136, r144, r160, r168, r176, r180, r192, r204, r444, r464, r465⟩ := paramNegInf_rd
  have i96  := (intAt?_of_rd_int r96).2;  have i112 := (intAt?_of_rd_int r112).2
  have i120 := (intAt?_of_rd_int r120).2; have i128 := (intAt?_of_rd_int r128).2
  have i136 := (intAt?_of_rd_int r136).2; have i144 := (intAt?_of_rd_int r144).2
  have i168 := (intAt?_of_rd_int r168).2; have i176 := (intAt?_of_rd_int r176).2
  have i180 := (intAt?_of_rd_int r180).2; have i192 := (intAt?_of_rd_int r192).2
  have i204 := (intAt?_of_rd_int r204).2; have i444 := (intAt?_of_rd_int r444).2
  have i464 := (intAt?_of_rd_int r464).2; have i465 := (intAt?_of_rd_int r465).2
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_splitkv_combine_kernel_spec,
    Spec.Lowering.lower, szNegInf, sNegInf, iNegInf]
  refine ⟨⟨fun _ _ _ _ _ => by unfold sigmaRange; norm_num, fun _ _ _ _ x hx => by cases hx⟩, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
    rw [Spec.Lowering.Tolerance.holds_none]
    rintro ⟨⟨s_v, hs_lt⟩, ⟨b_v, hb_lt⟩, ⟨h_v, hh_lt⟩, ⟨i_v, hi_lt⟩, ⟨d_v, hd_lt⟩, ⟨⟩⟩
    change s_v < 2 at hs_lt; change b_v < 1 at hb_lt; change h_v < 1 at hh_lt; change i_v < 4 at hi_lt; change d_v < 128 at hd_lt
    have hb0 : b_v = 0 := by omega
    have hh0 : h_v = 0 := by omega
    subst hb0; subst hh0
    dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, cast_eq]
    simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
      Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none]
    have hev : eval binding params LNegInf MNegInf (Layout.Expr.var "params.oaccum_ptr" +
        ((((((s_v : ℕ) : Layout.Expr) * Layout.Expr.var "params.b" + (0 : ℕ)) * Layout.Expr.var "params.h" + (0 : ℕ)) *
          Layout.Expr.var "params.seqlen_q" + (i_v : ℕ)) * Layout.Expr.var "params.d_rounded" + (d_v : ℕ))) =
        some (.pointer (4096 + ((s_v * 4 + i_v) * 128 + d_v : Nat) * 4) (.float .fp32)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LNegInf,
        signedBits, i120, i176, i96, i180, i204]
      try (push_cast; ring)
    change SrcValue.Same (deref MNegInf (eval binding params LNegInf MNegInf (Layout.Expr.var "params.oaccum_ptr" +
        ((((((s_v : ℕ) : Layout.Expr) * Layout.Expr.var "params.b" + (0 : ℕ)) * Layout.Expr.var "params.h" + (0 : ℕ)) *
          Layout.Expr.var "params.seqlen_q" + (i_v : ℕ)) * Layout.Expr.var "params.d_rounded" + (d_v : ℕ))))) _
    rw [hev]
    simp only [Spec.Lowering.deref, Spec.Lowering.read, SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32,
      SrcType.decode, show ¬ (4096 + (((s_v * 4 + i_v) * 128 + d_v : Nat) : ℤ) * 4 < 0) by omega, ↓reduceIte,
      show (4096 + (((s_v * 4 + i_v) * 128 + d_v : Nat) : ℤ) * 4).toNat = 4096 + ((s_v * 4 + i_v) * 128 + d_v) * 4 by omega,
      hMNegInf_o ((s_v * 4 + i_v) * 128 + d_v) (by omega), Option.bind_some, SrcValue.Same]
  · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
    rw [Spec.Lowering.Tolerance.holds_none]
    rintro ⟨⟨s_v, hs_lt⟩, ⟨b_v, hb_lt⟩, ⟨h_v, hh_lt⟩, ⟨i_v, hi_lt⟩, ⟨⟩⟩
    change s_v < 2 at hs_lt; change b_v < 1 at hb_lt; change h_v < 1 at hh_lt; change i_v < 4 at hi_lt
    have hb0 : b_v = 0 := by omega
    have hh0 : h_v = 0 := by omega
    subst hb0; subst hh0
    dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
      Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, cast_eq]
    simp only [Spec.Lowering.absent_extendedReal, Bool.false_eq_true, ↓reduceIte,
      Spec.Lowering.srcValue_extendedReal, Spec.Lowering.Tolerance.elemHolds_none]
    have hev : eval binding params LNegInf MNegInf (Layout.Expr.var "params.softmax_lseaccum_ptr" +
        (((((s_v : ℕ) : Layout.Expr) * Layout.Expr.var "params.b" + (0 : ℕ)) * Layout.Expr.var "params.h" + (0 : ℕ)) *
          Layout.Expr.var "params.seqlen_q" + (i_v : ℕ))) =
        some (.pointer (16384 + (s_v * 4 + i_v : Nat) * 4) (.float .fp32)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LNegInf,
        signedBits, i168, i176, i96, i180]
      try (push_cast; ring)
    change SrcValue.Same (deref MNegInf (eval binding params LNegInf MNegInf (Layout.Expr.var "params.softmax_lseaccum_ptr" +
        (((((s_v : ℕ) : Layout.Expr) * Layout.Expr.var "params.b" + (0 : ℕ)) * Layout.Expr.var "params.h" + (0 : ℕ)) *
          Layout.Expr.var "params.seqlen_q" + (i_v : ℕ))))) _
    rw [hev]
    simp only [Spec.Lowering.deref, Spec.Lowering.read, SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32,
      SrcType.decode, show ¬ (16384 + ((s_v * 4 + i_v : Nat) : ℤ) * 4 < 0) by omega, ↓reduceIte,
      show (16384 + ((s_v * 4 + i_v : Nat) : ℤ) * 4).toNat = 16384 + (s_v * 4 + i_v) * 4 by omega,
      hMNegInf_lse (s_v * 4 + i_v) (by omega), Option.bind_some, SrcValue.Same]
    rfl
  all_goals
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LNegInf,
      i96, i112, i120, i128, i136, i144, i176, i180, i192, i204, i444, i464, i465]
    try decide

set_option maxHeartbeats 8000000 in
private theorem memSpec_pre_NegInf : (memSpec (𝕜 := ℝ)).pre LNegInf MNegInf := by
  obtain ⟨r96, r112, r120, r128, r136, r144, r160, r168, r176, r180, r192, r204, r444, r464, r465⟩ := paramNegInf_rd
  have i96  := (intAt?_of_rd_int r96).2;  have i112 := (intAt?_of_rd_int r112).2
  have i120 := (intAt?_of_rd_int r120).2; have i128 := (intAt?_of_rd_int r128).2
  have i136 := (intAt?_of_rd_int r136).2; have i144 := (intAt?_of_rd_int r144).2
  have i160 := (intAt?_of_rd_int r160).2; have i168 := (intAt?_of_rd_int r168).2
  have i176 := (intAt?_of_rd_int r176).2; have i180 := (intAt?_of_rd_int r180).2
  have i192 := (intAt?_of_rd_int r192).2; have i204 := (intAt?_of_rd_int r204).2
  have i444 := (intAt?_of_rd_int r444).2; have i464 := (intAt?_of_rd_int r464).2
  have i465 := (intAt?_of_rd_int r465).2
  refine ⟨rfl, rfl, (fun _ hd => nomatch hd), (fun _ hd => nomatch hd), ⟨szNegInf, sNegInf, iNegInf, pre_NegInf⟩, ?_⟩
  intro sz' s' i' hpre'
  have hsz_eq : sz' = szNegInf := by
    obtain ⟨_, hLow⟩ := hpre'
    dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_splitkv_combine_kernel_spec, Spec.Lowering.lower] at hLow
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
    rcases hLow with ⟨_, _, hb, hh, hd, hlq, hns, _⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      LNegInf, i96, i176, i180, i192, i444, signedBits] at hb hh hd hlq hns
    cases sz'
    dsimp only [szNegInf]
    congr <;> omega
  subst hsz_eq
  have hno_buf : ∀ {T : Type} (v : TensorLayout T) (p : ℤ) (w : Width),
      v.allocated = none → (∀ nm, v.buffer = some nm → (binding (nm ++ ".shape[0]")).isSome = false) →
      ¬ v.BufferCell params binding LNegInf p w := by
    intro T v p w hal hnb hbc
    rcases hbc with ⟨nm, hbm, _, _, _, _, dims, hbd, _⟩ | ⟨_, _, _, halloc, _⟩
    · simp only [Spec.Lowering.bufferDims] at hbd
      have h0 := hnb nm hbm
      have hlen : ((List.range 8).takeWhile fun k => (binding (nm ++ ".shape[" ++ toString k ++ "]")).isSome).length = 0 := by
        have h0' : (binding (nm ++ ".shape[" ++ Nat.repr 0 ++ "]")).isSome = false := by
          rw [show nm ++ ".shape[" ++ Nat.repr 0 ++ "]" = nm ++ ".shape[0]" by simp [Nat.repr, String.append_assoc]]
          exact h0
        simp [List.range_succ_eq_map, List.takeWhile, toString, h0']
      rw [hlen] at hbd; simp at hbd
    · simp [Spec.TensorLayout.allocation, hal] at halloc
  have hno_buf_at : ∀ {T : Type} (v : TensorLayout T) (c : List ℤ) (p : ℤ) (w : Width),
      v.allocated = none → (∀ nm, v.buffer = some nm → (binding (nm ++ ".shape[0]")).isSome = false) →
      ¬ v.BufferCellAt params binding LNegInf c p w := by
    intro T v c p w hal hnb hbc
    rcases hbc with ⟨nm, hbm, _, _, _, _, dims, hbd, _⟩ | ⟨_, _, _, halloc, _⟩
    · simp only [Spec.Lowering.bufferDims] at hbd
      have h0 := hnb nm hbm
      have hlen : ((List.range 8).takeWhile fun k => (binding (nm ++ ".shape[" ++ toString k ++ "]")).isSome).length = 0 := by
        have h0' : (binding (nm ++ ".shape[" ++ Nat.repr 0 ++ "]")).isSome = false := by
          rw [show nm ++ ".shape[" ++ Nat.repr 0 ++ "]" = nm ++ ".shape[0]" by simp [Nat.repr, String.append_assoc]]
          exact h0
        simp [List.range_succ_eq_map, List.takeWhile, toString, h0']
      rw [hlen] at hbd; simp at hbd
    · simp [Spec.TensorLayout.allocation, hal] at halloc
  have hcell_in0 : ∀ (e : (Shape.dim 2 fun _ => Shape.dim 1 fun _ => Shape.dim 1 fun _ => Shape.dim 4 fun _ => Shape.dim 128 fun _ => Shape.scalar).Index) p target,
      eval binding params LNegInf MNegInf (Layout.Expr.var "params.oaccum_ptr" +
        ((((((e.1 : ℕ) : Layout.Expr) * Layout.Expr.var "params.b" + (e.2.1 : ℕ)) * Layout.Expr.var "params.h" + (e.2.2.1 : ℕ)) *
          Layout.Expr.var "params.seqlen_q" + (e.2.2.2.1 : ℕ)) * Layout.Expr.var "params.d_rounded" + (e.2.2.2.2.1 : ℕ))) = some (.pointer p target) →
      4096 ≤ p ∧ p + 4 ≤ 8192 ∧ target = .float .fp32 := by
    rintro ⟨⟨s_v, hs⟩, ⟨b_v, hb⟩, ⟨h_v, hh⟩, ⟨i_v, hi⟩, ⟨d_v, hd⟩, ⟨⟩⟩ p target hev
    have hb0 : b_v = 0 := by omega
    have hh0 : h_v = 0 := by omega
    subst hb0; subst hh0
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LNegInf,
      signedBits, i120, i176, i96, i180, i204] at hev
    rcases hev with ⟨rfl, rfl⟩
    refine ⟨by omega, by omega, rfl⟩
  have hcell_in1 : ∀ (e : (Shape.dim 2 fun _ => Shape.dim 1 fun _ => Shape.dim 1 fun _ => Shape.dim 4 fun _ => Shape.scalar).Index) p target,
      eval binding params LNegInf MNegInf (Layout.Expr.var "params.softmax_lseaccum_ptr" +
        (((((e.1 : ℕ) : Layout.Expr) * Layout.Expr.var "params.b" + (e.2.1 : ℕ)) * Layout.Expr.var "params.h" + (e.2.2.1 : ℕ)) *
          Layout.Expr.var "params.seqlen_q" + (e.2.2.2.1 : ℕ))) = some (.pointer p target) →
      16384 ≤ p ∧ p + 4 ≤ 16416 ∧ target = .float .fp32 := by
    rintro ⟨⟨s_v, hs⟩, ⟨b_v, hb⟩, ⟨h_v, hh⟩, ⟨i_v, hi⟩, ⟨⟩⟩ p target hev
    have hb0 : b_v = 0 := by omega
    have hh0 : h_v = 0 := by omega
    subst hb0; subst hh0
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LNegInf,
      signedBits, i168, i176, i96, i180] at hev
    rcases hev with ⟨rfl, rfl⟩
    refine ⟨by omega, by omega, rfl⟩
  have hcell_out0 : ∀ (e : (Shape.dim 1 fun _ => Shape.dim 4 fun _ => Shape.dim 1 fun _ => Shape.dim 128 fun _ => Shape.scalar).Index) p target w,
      eval binding params LNegInf MNegInf (Layout.Expr.var "params.o_ptr" +
        (((e.1 : ℕ) : Layout.Expr) * Layout.Expr.var "params.o_batch_stride" +
          (e.2.1 : ℕ) * Layout.Expr.var "params.o_row_stride" +
          (e.2.2.1 : ℕ) * Layout.Expr.var "params.o_head_stride" + (e.2.2.2.1 : ℕ))) = some (.pointer p target) →
      target.ptxWidth = some w →
      p = 32768 + ((e.2.1 : ℤ) * 128 + (e.2.2.2.1 : ℤ)) * 2 ∧ 32768 ≤ p ∧ p + w.bytes ≤ 33792 ∧ w = .w16 := by
    rintro ⟨⟨b_v, hb⟩, ⟨i_v, hi⟩, ⟨h_v, hh⟩, ⟨d_v, hd⟩, ⟨⟩⟩ p target w hev hw
    have hb0 : b_v = 0 := by omega
    have hh0 : h_v = 0 := by omega
    subst hb0; subst hh0
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LNegInf,
      signedBits, i112, i128, i136, i144] at hev
    rcases hev with ⟨rfl, rfl⟩
    have hw_eq : w = .w16 := by simp [SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.bf16] at hw; exact hw.symm
    subst hw_eq
    refine ⟨by push_cast; ring, by omega, by simp only [Width.bytes]; omega, rfl⟩
  have hcell_out1 : ∀ (e : (Shape.dim 1 fun _ => Shape.dim 1 fun _ => Shape.dim 4 fun _ => Shape.scalar).Index) p target w,
      eval binding params LNegInf MNegInf (Layout.Expr.var "params.softmax_lse_ptr" +
        ((Layout.Expr.var "params.seqlenq_ngroups_swapped").ite
          (((e.2.1 : ℕ) * Layout.Expr.var "params.seqlen_q" + (e.2.2.1 : ℕ)) * Layout.Expr.var "params.b" + (e.1 : ℕ))
          ((Layout.Expr.var "params.unpadded_lse").ite
            (((e.2.1 : ℕ) * Layout.Expr.var "params.b" + (e.1 : ℕ)) * Layout.Expr.var "params.seqlen_q" + (e.2.2.1 : ℕ))
            (((e.1 : ℕ) * Layout.Expr.var "params.h" + (e.2.1 : ℕ)) * Layout.Expr.var "params.seqlen_q" + (e.2.2.1 : ℕ))))) = some (.pointer p target) →
      target.ptxWidth = some w →
      p = 65536 + (e.2.2.1 : ℤ) * 4 ∧ 65536 ≤ p ∧ p + w.bytes ≤ 65552 ∧ w = .w32 := by
    rintro ⟨⟨b_v, hb⟩, ⟨h_v, hh⟩, ⟨i_v, hi⟩, ⟨⟩⟩ p target w hev hw
    have hb0 : b_v = 0 := by omega
    have hh0 : h_v = 0 := by omega
    subst hb0; subst hh0
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LNegInf,
      signedBits, i160, i465, i464, i176, i96, i180] at hev
    rcases hev with ⟨rfl, rfl⟩
    have hw_eq : w = .w32 := by simp [SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32] at hw; exact hw.symm
    subst hw_eq
    refine ⟨by push_cast; ring, by omega, by simp only [Width.bytes]; omega, rfl⟩
  have hcells_in_nil : ∀ lay, (flash_fwd_splitkv_combine_kernel_spec (𝕜 := ℝ) 2 1 1 128 4).Layout = some lay →
      ∀ v ∈ lay.inputs, ∀ (e' : v.shape.Index) c, c ∉ Spec.Lowering.cellsRead binding params LNegInf MNegInf (v.expr e') := by
    intro lay hlay v hv
    dsimp only [flash_fwd_splitkv_combine_kernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    dsimp only at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      intro e' c hc
      dsimp (config := { instances := true }) only [Spec.TensorLayout.expr, Spec.TensorLayout.withBuffer,
        Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at,
        GetElem.getElem, Spec.Shape.at, cast_eq, Layout.Expr.ofExtents] at hc
      try (first
        | (rcases e' with ⟨_, _, _, _, _, ⟨⟩⟩)
        | (rcases e' with ⟨_, _, _, _, ⟨⟩⟩)
        | (rcases e' with ⟨fst, ⟨⟩⟩)
        | (rcases e' with ⟨⟩))
      try dsimp (config := { instances := true }) only [Spec.Shape.at, Spec.Shape.Tensor, Layout.Expr.ofExtents, cast_eq] at hc
      first
        | (rw [cellsRead_eq_nil_of_noGet binding params LNegInf MNegInf _ rfl] at hc; cases hc)
        | (split at hc <;> (rw [cellsRead_eq_nil_of_noGet binding params LNegInf MNegInf _ rfl] at hc; cases hc))
  have hcells_out_nil : ∀ lay, (flash_fwd_splitkv_combine_kernel_spec (𝕜 := ℝ) 2 1 1 128 4).Layout = some lay →
      ∀ o ∈ lay.outputs, ∀ (e' : o.shape.Index) c, c ∉ Spec.Lowering.cellsRead binding params LNegInf MNegInf (o.expr e') := by
    intro lay hlay o ho
    dsimp only [flash_fwd_splitkv_combine_kernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    dsimp only at ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    all_goals
      intro e' c hc
      dsimp (config := { instances := true }) only [Spec.TensorLayout.expr, Spec.TensorLayout.withBuffer,
        Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at,
        GetElem.getElem, Spec.Shape.at, cast_eq] at hc
      try (first
        | (rcases e' with ⟨_, _, _, _, ⟨⟩⟩)
        | (rcases e' with ⟨_, _, _, ⟨⟩⟩))
      try dsimp (config := { instances := true }) only [Spec.Shape.at, Spec.Shape.Tensor, cast_eq] at hc
      rw [cellsRead_eq_nil_of_noGet binding params LNegInf MNegInf _ rfl] at hc
      cases hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lay hlay; dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    constructor
    · intro vw hvw fl hfl e p target w hev hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvw
      rcases hvw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · injection hfl with hfl; subst hfl; obtain ⟨h1, h2, rfl⟩ := hcell_in0 e p target hev
        have : w = .w32 := by simp [SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32] at hw; exact hw.symm
        subst this; simp only [Width.bytes]; omega
      · injection hfl with hfl; subst hfl; obtain ⟨h1, h2, rfl⟩ := hcell_in1 e p target hev
        have : w = .w32 := by simp [SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32] at hw; exact hw.symm
        subst this; simp only [Width.bytes]; omega
      all_goals cases hfl
    · intro vw hvw fl hfl e p target w hev hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvw
      rcases hvw with rfl | rfl
      · injection hfl with hfl; subst hfl; obtain ⟨_, h1, h2, _⟩ := hcell_out0 e p target w hev hw; omega
      · injection hfl with hfl; subst hfl; obtain ⟨_, h1, h2, _⟩ := hcell_out1 e p target w hev hw; omega
  · intro lay hlay k o ho e p w ⟨fl, hfl, target, hev, hw⟩
    dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    rcases k with _ | _ | k
    · dsimp only [List.getElem?_cons_zero] at ho; injection ho with ho; subst ho
      injection hfl with hfl; subst hfl
      obtain ⟨hp_eq, hp0, hp1, rfl⟩ := hcell_out0 e p target w hev hw
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j v hv _ e' q w' ⟨fl', hfl', t', hev', hw'⟩
        rcases j with _ | _ | j
        · dsimp only [List.getElem?_cons_zero] at hv; injection hv with hv; subst hv; injection hfl' with hfl'; subst hfl'
          obtain ⟨hq0, hq1, rfl⟩ := hcell_in0 e' q t' hev'
          have : w' = .w32 := by simp [SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32] at hw'; exact hw'.symm
          subst this; simp only [Width.bytes] at *; omega
        · dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hv; injection hv with hv; subst hv; injection hfl' with hfl'; subst hfl'
          obtain ⟨hq0, hq1, rfl⟩ := hcell_in1 e' q t' hev'
          have : w' = .w32 := by simp [SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32] at hw'; exact hw'.symm
          subst this; simp only [Width.bytes] at *; omega
        · rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp at hv <;> (subst hv; cases hfl')
      · intro k' o' ho' e' q w' ⟨fl', hfl', t', hev', hw'⟩ hne
        rcases k' with _ | _ | k'
        · dsimp only [List.getElem?_cons_zero] at ho'; injection ho' with ho'; subst ho'; injection hfl' with hfl'; subst hfl'
          obtain ⟨hq_eq, hq0, hq1, rfl⟩ := hcell_out0 e' q t' w' hev' hw'
          have hne' : e ≠ e' := fun h => hne rfl (heq_of_eq h)
          rcases e with ⟨⟨b1, hb1⟩, ⟨i1, hi1⟩, ⟨h1, hh1⟩, ⟨d1, hd1⟩, ⟨⟩⟩
          rcases e' with ⟨⟨b2, hb2⟩, ⟨i2, hi2⟩, ⟨h2, hh2⟩, ⟨d2, hd2⟩, ⟨⟩⟩
          change b1 < 1 at hb1; change i1 < 4 at hi1; change h1 < 1 at hh1; change d1 < 128 at hd1
          change b2 < 1 at hb2; change i2 < 4 at hi2; change h2 < 1 at hh2; change d2 < 128 at hd2
          have : i1 ≠ i2 ∨ d1 ≠ d2 := by
            by_contra hc; push Not at hc
            have hb12 : b1 = b2 := by omega
            have hh12 : h1 = h2 := by omega
            subst hb12; subst hh12; rcases hc with ⟨rfl, rfl⟩; exact hne' rfl
          simp only [Width.bytes] at *
          rcases this with hi | hd <;> omega
        · dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; injection ho' with ho'; subst ho'; injection hfl' with hfl'; subst hfl'
          obtain ⟨_, hq0, hq1, _⟩ := hcell_out1 e' q t' w' hev' hw'; omega
        · simp at ho'
      · intro j v hv e' c hc
        exact absurd hc (hcells_in_nil _ rfl v (List.mem_of_getElem? hv) e' c)
      · intro k' o' ho' e' c hc
        exact absurd hc (hcells_out_nil _ rfl o' (List.mem_of_getElem? ho') e' c)
    · dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho; injection ho with ho; subst ho
      injection hfl with hfl; subst hfl
      obtain ⟨hp_eq, hp0, hp1, rfl⟩ := hcell_out1 e p target w hev hw
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j v hv _ e' q w' ⟨fl', hfl', t', hev', hw'⟩
        rcases j with _ | _ | j
        · dsimp only [List.getElem?_cons_zero] at hv; injection hv with hv; subst hv; injection hfl' with hfl'; subst hfl'
          obtain ⟨hq0, hq1, rfl⟩ := hcell_in0 e' q t' hev'
          have : w' = .w32 := by simp [SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32] at hw'; exact hw'.symm
          subst this; simp only [Width.bytes] at *; omega
        · dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hv; injection hv with hv; subst hv; injection hfl' with hfl'; subst hfl'
          obtain ⟨hq0, hq1, rfl⟩ := hcell_in1 e' q t' hev'
          have : w' = .w32 := by simp [SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32] at hw'; exact hw'.symm
          subst this; simp only [Width.bytes] at *; omega
        · rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp at hv <;> (subst hv; cases hfl')
      · intro k' o' ho' e' q w' ⟨fl', hfl', t', hev', hw'⟩ hne
        rcases k' with _ | _ | k'
        · dsimp only [List.getElem?_cons_zero] at ho'; injection ho' with ho'; subst ho'; injection hfl' with hfl'; subst hfl'
          obtain ⟨_, hq0, hq1, _⟩ := hcell_out0 e' q t' w' hev' hw'; omega
        · dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at ho'; injection ho' with ho'; subst ho'; injection hfl' with hfl'; subst hfl'
          obtain ⟨hq_eq, hq0, hq1, rfl⟩ := hcell_out1 e' q t' w' hev' hw'
          have hne' : e ≠ e' := fun h => hne rfl (heq_of_eq h)
          rcases e with ⟨⟨b1, hb1⟩, ⟨h1, hh1⟩, ⟨i1, hi1⟩, ⟨⟩⟩
          rcases e' with ⟨⟨b2, hb2⟩, ⟨h2, hh2⟩, ⟨i2, hi2⟩, ⟨⟩⟩
          change b1 < 1 at hb1; change h1 < 1 at hh1; change i1 < 4 at hi1
          change b2 < 1 at hb2; change h2 < 1 at hh2; change i2 < 4 at hi2
          have : i1 ≠ i2 := by
            intro hi
            have hb12 : b1 = b2 := by omega
            have hh12 : h1 = h2 := by omega
            subst hb12; subst hh12; subst hi; exact hne' rfl
          simp only [Width.bytes] at *; omega
        · simp at ho'
      · intro j v hv e' c hc
        exact absurd hc (hcells_in_nil _ rfl v (List.mem_of_getElem? hv) e' c)
      · intro k' o' ho' e' c hc
        exact absurd hc (hcells_out_nil _ rfl o' (List.mem_of_getElem? ho') e' c)
    · simp at ho
  · intro lay hlay v hv fl hfl e p F hev x hx
    dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    have hlow' := hpre'.2
    dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_splitkv_combine_kernel_spec, Spec.Lowering.lower] at hlow'
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hlow'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · injection hfl with hfl; subst hfl
      obtain ⟨_, _, hF⟩ := hcell_in0 e p (.float F) hev
      injection hF with hF; subst hF
      rcases e with ⟨⟨s_v, hs_lt⟩, ⟨b_v, hb_lt⟩, ⟨h_v, hh_lt⟩, ⟨i_v, hi_lt⟩, ⟨d_v, hd_lt⟩, ⟨⟩⟩
      change s_v < 2 at hs_lt; change b_v < 1 at hb_lt; change h_v < 1 at hh_lt; change i_v < 4 at hi_lt; change d_v < 128 at hd_lt
      have hb0 : b_v = 0 := by omega
      have hh0 : h_v = 0 := by omega
      subst hb0; subst hh0
      have ho_holds := hlow'.1
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar] at ho_holds
      rw [Spec.Lowering.Tolerance.holds_none] at ho_holds
      have hsame := ho_holds ⟨⟨s_v, hs_lt⟩, ⟨0, hb_lt⟩, ⟨0, hh_lt⟩, ⟨i_v, hi_lt⟩, ⟨d_v, hd_lt⟩, ()⟩
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα,
        Spec.Lowering.deref, Option.map_some, cast_eq, Spec.Lowering.Tolerance.elemHolds_none] at hsame hx
      simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none] at hsame hx
      have hev_p : eval binding params LNegInf MNegInf (Layout.Expr.var "params.oaccum_ptr" +
          ((((((s_v : ℕ) : Layout.Expr) * Layout.Expr.var "params.b" + (0 : ℕ)) * Layout.Expr.var "params.h" + (0 : ℕ)) *
            Layout.Expr.var "params.seqlen_q" + (i_v : ℕ)) * Layout.Expr.var "params.d_rounded" + (d_v : ℕ))) =
          some (.pointer (4096 + ((s_v * 4 + i_v) * 128 + d_v : Nat) * 4) (.float .fp32)) := by
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LNegInf,
          signedBits, i120, i176, i96, i180, i204]
        try (push_cast; ring)
      rw [hev_p] at hsame
      simp only [Option.bind_some, Spec.Lowering.read, SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32,
        SrcType.decode, show ¬ (4096 + (((s_v * 4 + i_v) * 128 + d_v : Nat) : ℤ) * 4 < 0) by omega,
        show (4096 + (((s_v * 4 + i_v) * 128 + d_v : Nat) : ℤ) * 4).toNat = 4096 + ((s_v * 4 + i_v) * 128 + d_v) * 4 by omega,
        hMNegInf_o ((s_v * 4 + i_v) * 128 + d_v) (by omega), SrcValue.Same, ↓reduceIte] at hsame
      have hx0 : x = 0 := by
        have h1 : (i'.oaccum ⟨s_v, hs_lt⟩ ⟨0, hb_lt⟩ ⟨0, hh_lt⟩ ⟨i_v, hi_lt⟩ ⟨d_v, hd_lt⟩ : ExtReal ℝ) = (x : ExtReal ℝ) :=
          SrcValue.real.inj (Option.some.inj hx)
        have h2 : ((0 : ℝ) : ExtReal ℝ) = (i'.oaccum ⟨s_v, hs_lt⟩ ⟨0, hb_lt⟩ ⟨0, hh_lt⟩ ⟨i_v, hi_lt⟩ ⟨d_v, hd_lt⟩ : ExtReal ℝ) :=
          SrcValue.real.inj (Option.some.inj hsame)
        exact WithBot.coe_eq_coe.mp (WithTop.coe_eq_coe.mp (h2.trans h1).symm)
      subst hx0
      exact Or.inl rfl
    · injection hfl with hfl; subst hfl
      obtain ⟨_, _, hF⟩ := hcell_in1 e p (.float F) hev
      injection hF with hF; subst hF
      rcases e with ⟨⟨s_v, hs_lt⟩, ⟨b_v, hb_lt⟩, ⟨h_v, hh_lt⟩, ⟨i_v, hi_lt⟩, ⟨⟩⟩
      change s_v < 2 at hs_lt; change b_v < 1 at hb_lt; change h_v < 1 at hh_lt; change i_v < 4 at hi_lt
      have hb0 : b_v = 0 := by omega
      have hh0 : h_v = 0 := by omega
      subst hb0; subst hh0
      have hl_holds := hlow'.2.1
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar] at hl_holds
      rw [Spec.Lowering.Tolerance.holds_none] at hl_holds
      have hsame := hl_holds ⟨⟨s_v, hs_lt⟩, ⟨0, hb_lt⟩, ⟨0, hh_lt⟩, ⟨i_v, hi_lt⟩, ()⟩
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα,
        Spec.Lowering.deref, Option.map_some, cast_eq, Spec.Lowering.Tolerance.elemHolds_none] at hsame hx
      simp only [Spec.Lowering.absent_extendedReal, Bool.false_eq_true, ↓reduceIte,
        Spec.Lowering.srcValue_extendedReal, Spec.Lowering.Tolerance.elemHolds_none] at hsame hx
      have hev_p : eval binding params LNegInf MNegInf (Layout.Expr.var "params.softmax_lseaccum_ptr" +
          (((((s_v : ℕ) : Layout.Expr) * Layout.Expr.var "params.b" + (0 : ℕ)) * Layout.Expr.var "params.h" + (0 : ℕ)) *
            Layout.Expr.var "params.seqlen_q" + (i_v : ℕ))) =
          some (.pointer (16384 + (s_v * 4 + i_v : Nat) * 4) (.float .fp32)) := by
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LNegInf,
          signedBits, i168, i176, i96, i180]
        try (push_cast; ring)
      rw [hev_p] at hsame
      simp only [Option.bind_some, Spec.Lowering.read, SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32,
        SrcType.decode, show ¬ (16384 + ((s_v * 4 + i_v : Nat) : ℤ) * 4 < 0) by omega,
        show (16384 + ((s_v * 4 + i_v : Nat) : ℤ) * 4).toNat = 16384 + (s_v * 4 + i_v) * 4 by omega,
        hMNegInf_lse (s_v * 4 + i_v) (by omega), SrcValue.Same, ↓reduceIte] at hsame
      have hbot : (⊥ : ExtReal ℝ) = (x : ExtReal ℝ) :=
        (SrcValue.real.inj (Option.some.inj hsame)).trans (SrcValue.real.inj (Option.some.inj hx))
      simp at hbot
    all_goals cases hfl
  · intro lay hlay
    dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    constructor
    · intro vw hvw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvw
      rcases hvw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact ⟨fun _ hb => (by cases hb), fun _ _ _ _ _ hd => (by cases hd)⟩
    · intro vw hvw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvw
      rcases hvw with rfl | rfl
      all_goals exact ⟨fun _ hb => (by cases hb), fun _ _ _ _ _ hd => (by cases hd)⟩
  · intro lay hlay
    dsimp only [MemSpec.of, memSpec, szNegInf] at hlay
    exact ⟨fun v hv e c hc => absurd hc (hcells_in_nil lay hlay v hv e c),
           fun o ho e c hc => absurd hc (hcells_out_nil lay hlay o ho e c)⟩
  · intro lay hlay j v hv p w hbc
    dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp at hv
    all_goals (subst hv; exact absurd hbc (hno_buf _ p w rfl (fun nm hnm => by cases hnm <;> decide)))
  · intro lay hlay k o ho
    dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    rcases k with _ | _ | k <;> simp at ho
    all_goals (subst ho; exact ⟨fun p w hbc => absurd hbc (hno_buf _ p w rfl (fun nm hnm => by cases hnm; decide)),
      fun c c' p p' w hbc => absurd hbc (hno_buf_at _ c p w rfl (fun nm hnm => by cases hnm; decide))⟩)

private noncomputable def foldVal_NegInf (env4 : Var → Option (Val ℝ)) (f : FoldSummary) (tv : ℤ) : ℕ → Option (Val ℝ)
  | 0 => exactVal (envAt env4 0 tv 0) MNegInf f.init
  | n + 1 =>
    let envPrev : Var → Option (Val ℝ) := fun v =>
      match v with
      | .carriedAt s' c' i' tv' kv' =>
        if s' == f.site && c' == f.reg.1 && i' == f.reg.2 && tv' == tv && kv' == (n : ℤ)
        then foldVal_NegInf env4 f tv n else env4 v
      | _ => env4 v
    exactVal (envAt envPrev 0 tv (n : ℤ)) MNegInf f.update

private noncomputable def baseEnvNegInf : Var → Option (Val ℝ) :=
  writeBaseEnv zeroCutVal LNegInf ⟨0, 0, 0⟩ 0 none 0

private noncomputable def env1NegInf : Var → Option (Val ℝ) := fun v =>
  match v with
  | .readAt 0 114 0 tv kv => exactVal (envAt baseEnvNegInf 0 tv kv) MNegInf Numerics.rd_2.body
  | .readAt 0 133 0 tv kv => exactVal (envAt baseEnvNegInf 0 tv kv) MNegInf Numerics.rd_4.body
  | .readAt 0 147 0 tv kv => exactVal (envAt baseEnvNegInf 0 tv kv) MNegInf Numerics.rd_6.body
  | .readAt 0 161 0 tv kv => exactVal (envAt baseEnvNegInf 0 tv kv) MNegInf Numerics.rd_8.body
  | _ => baseEnvNegInf v

private noncomputable def env2NegInf : Var → Option (Val ℝ) := fun v =>
  match v with
  | .readAt 0 122 0 tv kv => exactVal (envAt env1NegInf 0 tv kv) MNegInf Numerics.rd_1.body
  | .readAt 0 136 0 tv kv => exactVal (envAt env1NegInf 0 tv kv) MNegInf Numerics.rd_3.body
  | .readAt 0 150 0 tv kv => exactVal (envAt env1NegInf 0 tv kv) MNegInf Numerics.rd_5.body
  | .readAt 0 164 0 tv kv => exactVal (envAt env1NegInf 0 tv kv) MNegInf Numerics.rd_7.body
  | .familyAt 0 192 0 tv kv is => exactVal (envAtIndices env1NegInf 0 tv kv Numerics.fd_0.indices is) MNegInf Numerics.fd_0.body
  | _ => env1NegInf v

private noncomputable def env3NegInf : Var → Option (Val ℝ) := fun v =>
  match v with
  | .readAt 0 480 0 tv kv => exactVal (envAt env2NegInf 0 tv kv) MNegInf Numerics.rd_9.body
  | .readAt 0 488 0 tv kv => exactVal (envAt env2NegInf 0 tv kv) MNegInf Numerics.rd_10.body
  | .readAt 0 496 0 tv kv => exactVal (envAt env2NegInf 0 tv kv) MNegInf Numerics.rd_11.body
  | .readAt 0 504 0 tv kv => exactVal (envAt env2NegInf 0 tv kv) MNegInf Numerics.rd_12.body
  | _ => env2NegInf v

private noncomputable def env4NegInf : Var → Option (Val ℝ) := fun v =>
  match v with
  | .readAt 0 549 0 tv kv => exactVal (envAt env3NegInf 0 tv kv) MNegInf Numerics.rd_0.body
  | _ => env3NegInf v

private noncomputable def envNegInf : Var → Option (Val ℝ) := fun v =>
  match v with
  | .carriedAt 540 3 144 tv kv => if 0 ≤ kv then foldVal_NegInf env4NegInf Numerics.fold_0 tv kv.toNat else none
  | .carriedAt 540 3 145 tv kv => if 0 ≤ kv then foldVal_NegInf env4NegInf Numerics.fold_1 tv kv.toNat else none
  | .carriedAt 540 3 142 tv kv => if 0 ≤ kv then foldVal_NegInf env4NegInf Numerics.fold_2 tv kv.toNat else none
  | .carriedAt 540 3 143 tv kv => if 0 ≤ kv then foldVal_NegInf env4NegInf Numerics.fold_3 tv kv.toNat else none
  | _ => env4NegInf v

private theorem neginf_rd_layer (a : Var → Bool) (e1 e2 : Var → Option (Val ℝ)) (x : SymTerm) (tv kv : ℤ)
    (h1 : ∀ v, a v = true → envAt e1 0 tv kv v = envAt e2 0 tv kv v)
    (h2 : ∀ g s p tv' kv', a (.readAt g s p 0 0) = true → envAt e1 0 tv kv (.readAt g s p tv' kv') = envAt e2 0 tv kv (.readAt g s p tv' kv'))
    (h3 : ∀ s c i tv' kv', a (.carriedAt s c i 0 0) = true → envAt e1 0 tv kv (.carriedAt s c i tv' kv') = envAt e2 0 tv kv (.carriedAt s c i tv' kv'))
    (h4 : ∀ g s p tv' kv' is, a (.familyAt g s p 0 0 []) = true → envAt e1 0 tv kv (.familyAt g s p tv' kv' is) = envAt e2 0 tv kv (.familyAt g s p tv' kv' is))
    (hok : termUsesOnly a x.readExp = true) :
    exactVal (envAt e1 0 tv kv) MNegInf x = exactVal (envAt e2 0 tv kv) MNegInf x :=
  evalVal_eq_of_termUsesOnly a h1 h2 h3 h4 x.readExp hok

set_option maxHeartbeats 2000000 in
private theorem neginf_scale_congr (tv kv : ℤ) :
    (∀ p < 4, exactVal (envAt env2NegInf 0 tv kv) MNegInf (baseLeaf p) = exactVal (envAt envNegInf 0 tv kv) MNegInf (baseLeaf p)) ∧
    exactVal (envAt env2NegInf 0 tv kv) MNegInf Numerics.t_313 = exactVal (envAt envNegInf 0 tv kv) MNegInf Numerics.t_313 := by
      -- DAG-stepped `LeafSpec` congruence (`env2NegInf` vs `envNegInf`, O(M), ZERO tree blowup!):
      have hbase_c : ∀ (u kv' : ℤ) (p : Nat), p < 4 →
          exactVal (envAt env2NegInf 0 u kv') MNegInf (baseLeaf p) = exactVal (envAt envNegInf 0 u kv') MNegInf (baseLeaf p) := by
        intro u kv' p hp
        have hbl_c : ∀ bl : SymTerm, termUsesOnly (fun v => match v with | .familyAt g s pt _ _ _ => (g == 0 && s == 192 && pt == 0) | .readAt .. | .carriedAt .. | .wgElemAt .. => false | _ => true) bl.readExp = true →
            exactVal (envAt env2NegInf 0 u kv') MNegInf bl = exactVal (envAt envNegInf 0 u kv') MNegInf bl :=
          fun bl hok => neginf_rd_layer (fun v => match v with | .familyAt g s pt _ _ _ => (g == 0 && s == 192 && pt == 0) | .readAt .. | .carriedAt .. | .wgElemAt .. => false | _ => true)
            env2NegInf envNegInf bl u kv'
            (fun v hv => by
              cases v with
              | familyAt g s pt _ _ _ => simp only [Bool.and_eq_true, beq_iff_eq] at hv; rcases hv with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
              | readAt _ _ _ _ _ => cases hv
              | carriedAt _ _ _ _ _ => cases hv
              | wgElemAt _ _ _ _ _ _ => cases hv
              | _ => simp only [envAt]; split_ifs <;> rfl)
            (fun _ _ _ _ _ hv => by cases hv)
            (fun _ _ _ _ _ hv => by cases hv)
            (fun g s pt _ _ _ hv => by simp only [Bool.and_eq_true, beq_iff_eq] at hv; rcases hv with ⟨⟨rfl, rfl⟩, rfl⟩; rfl) hok
        rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl | rfl
        · exact hbl_c (baseLeaf 0) (by decide)
        · exact hbl_c (baseLeaf 1) (by decide)
        · exact hbl_c (baseLeaf 2) (by decide)
        · exact hbl_c (baseLeaf 3) (by decide)
      have hnc_ev2 : ∀ (u kv' : ℤ) (x : SymTerm), noMathOps x = true → hasCallTerm x = false →
          exactVal (envAt env2NegInf 0 u kv') MNegInf x = exactVal (envAt envNegInf 0 u kv') MNegInf x := by
        intro u kv' x hnm hnc
        rw [exactVal, exactVal, readExp_of_noMathOps hnm]
        refine (EnvCtaAgree.evalVal_eq ?_ hnc).symm
        intro v hv _; simp only [envAt]; split_ifs
        · rfl
        · rfl
        · cases v <;> first | rfl | cases hv
      have hsubst_c : ∀ (u kv' : ℤ) (idxT x : SymTerm), noMathOps idxT = true → hasCallTerm idxT = false →
          (∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf idxT = some (.int z)) →
          noMathOps x = true → substTidSafe x = true →
          (∀ u' : ℤ, exactVal (envAt env2NegInf 0 u' kv') MNegInf x = exactVal (envAt envNegInf 0 u' kv') MNegInf x) →
          exactVal (envAt env2NegInf 0 u kv') MNegInf (substTid idxT x) = exactVal (envAt envNegInf 0 u kv') MNegInf (substTid idxT x) := by
        intro u kv' idxT x hi_nm hi_nc ⟨z, hz⟩ hx_nm hx_sf hx_eq
        have hz2 : exactVal (envAt env2NegInf 0 u kv') MNegInf idxT = some (.int z) := (hnc_ev2 u kv' idxT hi_nm hi_nc).trans hz
        rw [exactVal_substTid_noMath hi_nm hx_nm hx_sf hz2, exactVal_substTid_noMath hi_nm hx_nm hx_sf hz,
            envSetTid_envAt, envSetTid_envAt]
        exact hx_eq z
      have hspec_c : LeafSpec.CongrValid envNegInf MNegInf mainLeafSpec := by
        have hnm_t_117 : noMathOps Numerics.t_117 = true := by decide
        have hnm_t_122 : noMathOps Numerics.t_122 = true := by decide
        have hnm_t_127 : noMathOps Numerics.t_127 = true := by
          simp only [Numerics.t_127, noMathOps, hnm_t_122, Bool.and_self]
        have hnm_t_132 : noMathOps Numerics.t_132 = true := by decide
        have hnm_t_138 : noMathOps Numerics.t_138 = true := by
          simp only [Numerics.t_138, Numerics.t_137, noMathOps, hnm_t_132, Bool.and_self]
        have hnm_t_143 : noMathOps Numerics.t_143 = true := by
          simp only [Numerics.t_143, Numerics.t_137, noMathOps, hnm_t_132, Bool.and_self]
        have hnm_t_148 : noMathOps Numerics.t_148 = true := by
          simp only [Numerics.t_148, noMathOps, hnm_t_143, Bool.and_self]
        have hnm_t_153 : noMathOps Numerics.t_153 = true := by decide
        have hnm_t_159 : noMathOps Numerics.t_159 = true := by
          simp only [Numerics.t_159, Numerics.t_158, noMathOps, hnm_t_153, Bool.and_self]
        have hnm_t_164 : noMathOps Numerics.t_164 = true := by
          simp only [Numerics.t_164, Numerics.t_158, noMathOps, hnm_t_153, Bool.and_self]
        have hnm_t_169 : noMathOps Numerics.t_169 = true := by
          simp only [Numerics.t_169, noMathOps, hnm_t_164, Bool.and_self]
        have hnm_t_174 : noMathOps Numerics.t_174 = true := by
          simp only [Numerics.t_174, Numerics.t_158, noMathOps, hnm_t_153, Bool.and_self]
        have hnm_t_180 : noMathOps Numerics.t_180 = true := by
          simp only [Numerics.t_180, Numerics.t_179, noMathOps, hnm_t_174, Bool.and_self]
        have hnm_t_185 : noMathOps Numerics.t_185 = true := by
          simp only [Numerics.t_185, Numerics.t_179, noMathOps, hnm_t_174, Bool.and_self]
        have hnm_t_190 : noMathOps Numerics.t_190 = true := by
          simp only [Numerics.t_190, noMathOps, hnm_t_185, Bool.and_self]
        have hnm_t_195 : noMathOps Numerics.t_195 = true := by decide
        have hnm_t_201 : noMathOps Numerics.t_201 = true := by
          simp only [Numerics.t_201, Numerics.t_200, noMathOps, hnm_t_195, Bool.and_self]
        have hnm_t_206 : noMathOps Numerics.t_206 = true := by
          simp only [Numerics.t_206, Numerics.t_200, noMathOps, hnm_t_195, Bool.and_self]
        have hnm_t_211 : noMathOps Numerics.t_211 = true := by
          simp only [Numerics.t_211, noMathOps, hnm_t_206, Bool.and_self]
        have hnm_t_216 : noMathOps Numerics.t_216 = true := by
          simp only [Numerics.t_216, Numerics.t_200, noMathOps, hnm_t_195, Bool.and_self]
        have hnm_t_222 : noMathOps Numerics.t_222 = true := by
          simp only [Numerics.t_222, Numerics.t_221, noMathOps, hnm_t_216, Bool.and_self]
        have hnm_t_227 : noMathOps Numerics.t_227 = true := by
          simp only [Numerics.t_227, Numerics.t_221, noMathOps, hnm_t_216, Bool.and_self]
        have hnm_t_232 : noMathOps Numerics.t_232 = true := by
          simp only [Numerics.t_232, noMathOps, hnm_t_227, Bool.and_self]
        have hnm_t_237 : noMathOps Numerics.t_237 = true := by
          simp only [Numerics.t_237, Numerics.t_200, noMathOps, hnm_t_195, Bool.and_self]
        have hnm_t_243 : noMathOps Numerics.t_243 = true := by
          simp only [Numerics.t_243, Numerics.t_242, noMathOps, hnm_t_237, Bool.and_self]
        have hnm_t_248 : noMathOps Numerics.t_248 = true := by
          simp only [Numerics.t_248, Numerics.t_242, noMathOps, hnm_t_237, Bool.and_self]
        have hnm_t_253 : noMathOps Numerics.t_253 = true := by
          simp only [Numerics.t_253, noMathOps, hnm_t_248, Bool.and_self]
        have hnm_t_258 : noMathOps Numerics.t_258 = true := by
          simp only [Numerics.t_258, Numerics.t_242, noMathOps, hnm_t_237, Bool.and_self]
        have hnm_t_264 : noMathOps Numerics.t_264 = true := by
          simp only [Numerics.t_264, Numerics.t_263, noMathOps, hnm_t_258, Bool.and_self]
        have hnm_t_269 : noMathOps Numerics.t_269 = true := by
          simp only [Numerics.t_269, Numerics.t_263, noMathOps, hnm_t_258, Bool.and_self]
        have hnm_t_274 : noMathOps Numerics.t_274 = true := by
          simp only [Numerics.t_274, noMathOps, hnm_t_269, Bool.and_self]
        have hnc_t_117 : hasCallTerm Numerics.t_117 = false := by decide
        have hnc_t_122 : hasCallTerm Numerics.t_122 = false := by decide
        have hnc_t_127 : hasCallTerm Numerics.t_127 = false := by
          simp only [Numerics.t_127, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_122, Bool.or_self]
        have hnc_t_132 : hasCallTerm Numerics.t_132 = false := by decide
        have hnc_t_138 : hasCallTerm Numerics.t_138 = false := by
          simp only [Numerics.t_138, Numerics.t_137, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_132, Bool.or_self]
        have hnc_t_143 : hasCallTerm Numerics.t_143 = false := by
          simp only [Numerics.t_143, Numerics.t_137, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_132, Bool.or_self]
        have hnc_t_148 : hasCallTerm Numerics.t_148 = false := by
          simp only [Numerics.t_148, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_143, Bool.or_self]
        have hnc_t_153 : hasCallTerm Numerics.t_153 = false := by decide
        have hnc_t_159 : hasCallTerm Numerics.t_159 = false := by
          simp only [Numerics.t_159, Numerics.t_158, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_153, Bool.or_self]
        have hnc_t_164 : hasCallTerm Numerics.t_164 = false := by
          simp only [Numerics.t_164, Numerics.t_158, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_153, Bool.or_self]
        have hnc_t_169 : hasCallTerm Numerics.t_169 = false := by
          simp only [Numerics.t_169, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_164, Bool.or_self]
        have hnc_t_174 : hasCallTerm Numerics.t_174 = false := by
          simp only [Numerics.t_174, Numerics.t_158, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_153, Bool.or_self]
        have hnc_t_180 : hasCallTerm Numerics.t_180 = false := by
          simp only [Numerics.t_180, Numerics.t_179, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_174, Bool.or_self]
        have hnc_t_185 : hasCallTerm Numerics.t_185 = false := by
          simp only [Numerics.t_185, Numerics.t_179, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_174, Bool.or_self]
        have hnc_t_190 : hasCallTerm Numerics.t_190 = false := by
          simp only [Numerics.t_190, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_185, Bool.or_self]
        have hnc_t_195 : hasCallTerm Numerics.t_195 = false := by decide
        have hnc_t_201 : hasCallTerm Numerics.t_201 = false := by
          simp only [Numerics.t_201, Numerics.t_200, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_195, Bool.or_self]
        have hnc_t_206 : hasCallTerm Numerics.t_206 = false := by
          simp only [Numerics.t_206, Numerics.t_200, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_195, Bool.or_self]
        have hnc_t_211 : hasCallTerm Numerics.t_211 = false := by
          simp only [Numerics.t_211, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_206, Bool.or_self]
        have hnc_t_216 : hasCallTerm Numerics.t_216 = false := by
          simp only [Numerics.t_216, Numerics.t_200, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_195, Bool.or_self]
        have hnc_t_222 : hasCallTerm Numerics.t_222 = false := by
          simp only [Numerics.t_222, Numerics.t_221, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_216, Bool.or_self]
        have hnc_t_227 : hasCallTerm Numerics.t_227 = false := by
          simp only [Numerics.t_227, Numerics.t_221, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_216, Bool.or_self]
        have hnc_t_232 : hasCallTerm Numerics.t_232 = false := by
          simp only [Numerics.t_232, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_227, Bool.or_self]
        have hnc_t_237 : hasCallTerm Numerics.t_237 = false := by
          simp only [Numerics.t_237, Numerics.t_200, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_195, Bool.or_self]
        have hnc_t_243 : hasCallTerm Numerics.t_243 = false := by
          simp only [Numerics.t_243, Numerics.t_242, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_237, Bool.or_self]
        have hnc_t_248 : hasCallTerm Numerics.t_248 = false := by
          simp only [Numerics.t_248, Numerics.t_242, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_237, Bool.or_self]
        have hnc_t_253 : hasCallTerm Numerics.t_253 = false := by
          simp only [Numerics.t_253, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_248, Bool.or_self]
        have hnc_t_258 : hasCallTerm Numerics.t_258 = false := by
          simp only [Numerics.t_258, Numerics.t_242, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_237, Bool.or_self]
        have hnc_t_264 : hasCallTerm Numerics.t_264 = false := by
          simp only [Numerics.t_264, Numerics.t_263, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_258, Bool.or_self]
        have hnc_t_269 : hasCallTerm Numerics.t_269 = false := by
          simp only [Numerics.t_269, Numerics.t_263, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_258, Bool.or_self]
        have hnc_t_274 : hasCallTerm Numerics.t_274 = false := by
          simp only [Numerics.t_274, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_269, Bool.or_self]
        have htot_t_117 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_117 = some (.int z) :=
          fun u kv' => exactVal_shfl_total 16 (x := u) (by rw [exactVal_var]; simp only [envAt, ↓reduceIte])
        have htot_t_122 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_122 = some (.int z) :=
          fun u kv' => exactVal_shfl_total 8 (x := u) (by rw [exactVal_var]; simp only [envAt, ↓reduceIte])
        have htot_t_127 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_127 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_122 u kv'; exactVal_shfl_total 16 hzp
        have htot_t_132 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_132 = some (.int z) :=
          fun u kv' => exactVal_shfl_total 4 (x := u) (by rw [exactVal_var]; simp only [envAt, ↓reduceIte])
        have htot_t_138 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_138 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_132 u kv'; exactVal_shfl_total 16 hzp
        have htot_t_143 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_143 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_132 u kv'; exactVal_shfl_total 8 hzp
        have htot_t_148 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_148 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_143 u kv'; exactVal_shfl_total 16 hzp
        have htot_t_153 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_153 = some (.int z) :=
          fun u kv' => exactVal_shfl_total 2 (x := u) (by rw [exactVal_var]; simp only [envAt, ↓reduceIte])
        have htot_t_159 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_159 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_153 u kv'; exactVal_shfl_total 16 hzp
        have htot_t_164 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_164 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_153 u kv'; exactVal_shfl_total 8 hzp
        have htot_t_169 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_169 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_164 u kv'; exactVal_shfl_total 16 hzp
        have htot_t_174 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_174 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_153 u kv'; exactVal_shfl_total 4 hzp
        have htot_t_180 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_180 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_174 u kv'; exactVal_shfl_total 16 hzp
        have htot_t_185 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_185 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_174 u kv'; exactVal_shfl_total 8 hzp
        have htot_t_190 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_190 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_185 u kv'; exactVal_shfl_total 16 hzp
        have htot_t_195 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_195 = some (.int z) :=
          fun u kv' => exactVal_shfl_total 1 (x := u) (by rw [exactVal_var]; simp only [envAt, ↓reduceIte])
        have htot_t_201 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_201 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_195 u kv'; exactVal_shfl_total 16 hzp
        have htot_t_206 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_206 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_195 u kv'; exactVal_shfl_total 8 hzp
        have htot_t_211 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_211 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_206 u kv'; exactVal_shfl_total 16 hzp
        have htot_t_216 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_216 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_195 u kv'; exactVal_shfl_total 4 hzp
        have htot_t_222 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_222 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_216 u kv'; exactVal_shfl_total 16 hzp
        have htot_t_227 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_227 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_216 u kv'; exactVal_shfl_total 8 hzp
        have htot_t_232 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_232 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_227 u kv'; exactVal_shfl_total 16 hzp
        have htot_t_237 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_237 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_195 u kv'; exactVal_shfl_total 2 hzp
        have htot_t_243 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_243 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_237 u kv'; exactVal_shfl_total 16 hzp
        have htot_t_248 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_248 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_237 u kv'; exactVal_shfl_total 8 hzp
        have htot_t_253 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_253 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_248 u kv'; exactVal_shfl_total 16 hzp
        have htot_t_258 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_258 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_237 u kv'; exactVal_shfl_total 4 hzp
        have htot_t_264 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_264 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_258 u kv'; exactVal_shfl_total 16 hzp
        have htot_t_269 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_269 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_258 u kv'; exactVal_shfl_total 8 hzp
        have htot_t_274 : ∀ (u kv' : ℤ), ∃ z, exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_274 = some (.int z) :=
          fun u kv' => let ⟨zp, hzp⟩ := htot_t_269 u kv'; exactVal_shfl_total 16 hzp
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨by decide, rfl, rfl, rfl⟩, ⟨by decide, rfl, rfl, rfl⟩⟩, ⟨by decide, rfl, rfl, rfl⟩⟩, ⟨by decide, rfl, rfl, rfl⟩⟩, ⟨⟨⟨⟨by decide, hnm_t_117, hnc_t_117, rfl, rfl, htot_t_117⟩, ⟨by decide, hnm_t_117, hnc_t_117, rfl, rfl, htot_t_117⟩⟩, ⟨by decide, hnm_t_117, hnc_t_117, rfl, rfl, htot_t_117⟩⟩, ⟨by decide, hnm_t_117, hnc_t_117, rfl, rfl, htot_t_117⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, hnm_t_122, hnc_t_122, rfl, rfl, htot_t_122⟩, ⟨by decide, hnm_t_122, hnc_t_122, rfl, rfl, htot_t_122⟩⟩, ⟨by decide, hnm_t_122, hnc_t_122, rfl, rfl, htot_t_122⟩⟩, ⟨by decide, hnm_t_122, hnc_t_122, rfl, rfl, htot_t_122⟩⟩, ⟨⟨⟨⟨by decide, hnm_t_127, hnc_t_127, rfl, rfl, htot_t_127⟩, ⟨by decide, hnm_t_127, hnc_t_127, rfl, rfl, htot_t_127⟩⟩, ⟨by decide, hnm_t_127, hnc_t_127, rfl, rfl, htot_t_127⟩⟩, ⟨by decide, hnm_t_127, hnc_t_127, rfl, rfl, htot_t_127⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨by decide, hnm_t_132, hnc_t_132, rfl, rfl, htot_t_132⟩, ⟨by decide, hnm_t_132, hnc_t_132, rfl, rfl, htot_t_132⟩⟩, ⟨by decide, hnm_t_132, hnc_t_132, rfl, rfl, htot_t_132⟩⟩, ⟨by decide, hnm_t_132, hnc_t_132, rfl, rfl, htot_t_132⟩⟩, ⟨⟨⟨⟨by decide, hnm_t_138, hnc_t_138, rfl, rfl, htot_t_138⟩, ⟨by decide, hnm_t_138, hnc_t_138, rfl, rfl, htot_t_138⟩⟩, ⟨by decide, hnm_t_138, hnc_t_138, rfl, rfl, htot_t_138⟩⟩, ⟨by decide, hnm_t_138, hnc_t_138, rfl, rfl, htot_t_138⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, hnm_t_143, hnc_t_143, rfl, rfl, htot_t_143⟩, ⟨by decide, hnm_t_143, hnc_t_143, rfl, rfl, htot_t_143⟩⟩, ⟨by decide, hnm_t_143, hnc_t_143, rfl, rfl, htot_t_143⟩⟩, ⟨by decide, hnm_t_143, hnc_t_143, rfl, rfl, htot_t_143⟩⟩, ⟨⟨⟨⟨by decide, hnm_t_148, hnc_t_148, rfl, rfl, htot_t_148⟩, ⟨by decide, hnm_t_148, hnc_t_148, rfl, rfl, htot_t_148⟩⟩, ⟨by decide, hnm_t_148, hnc_t_148, rfl, rfl, htot_t_148⟩⟩, ⟨by decide, hnm_t_148, hnc_t_148, rfl, rfl, htot_t_148⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨by decide, hnm_t_153, hnc_t_153, rfl, rfl, htot_t_153⟩, ⟨by decide, hnm_t_153, hnc_t_153, rfl, rfl, htot_t_153⟩⟩, ⟨by decide, hnm_t_153, hnc_t_153, rfl, rfl, htot_t_153⟩⟩, ⟨by decide, hnm_t_153, hnc_t_153, rfl, rfl, htot_t_153⟩⟩, ⟨⟨⟨⟨by decide, hnm_t_159, hnc_t_159, rfl, rfl, htot_t_159⟩, ⟨by decide, hnm_t_159, hnc_t_159, rfl, rfl, htot_t_159⟩⟩, ⟨by decide, hnm_t_159, hnc_t_159, rfl, rfl, htot_t_159⟩⟩, ⟨by decide, hnm_t_159, hnc_t_159, rfl, rfl, htot_t_159⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, hnm_t_164, hnc_t_164, rfl, rfl, htot_t_164⟩, ⟨by decide, hnm_t_164, hnc_t_164, rfl, rfl, htot_t_164⟩⟩, ⟨by decide, hnm_t_164, hnc_t_164, rfl, rfl, htot_t_164⟩⟩, ⟨by decide, hnm_t_164, hnc_t_164, rfl, rfl, htot_t_164⟩⟩, ⟨⟨⟨⟨by decide, hnm_t_169, hnc_t_169, rfl, rfl, htot_t_169⟩, ⟨by decide, hnm_t_169, hnc_t_169, rfl, rfl, htot_t_169⟩⟩, ⟨by decide, hnm_t_169, hnc_t_169, rfl, rfl, htot_t_169⟩⟩, ⟨by decide, hnm_t_169, hnc_t_169, rfl, rfl, htot_t_169⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨by decide, hnm_t_174, hnc_t_174, rfl, rfl, htot_t_174⟩, ⟨by decide, hnm_t_174, hnc_t_174, rfl, rfl, htot_t_174⟩⟩, ⟨by decide, hnm_t_174, hnc_t_174, rfl, rfl, htot_t_174⟩⟩, ⟨by decide, hnm_t_174, hnc_t_174, rfl, rfl, htot_t_174⟩⟩, ⟨⟨⟨⟨by decide, hnm_t_180, hnc_t_180, rfl, rfl, htot_t_180⟩, ⟨by decide, hnm_t_180, hnc_t_180, rfl, rfl, htot_t_180⟩⟩, ⟨by decide, hnm_t_180, hnc_t_180, rfl, rfl, htot_t_180⟩⟩, ⟨by decide, hnm_t_180, hnc_t_180, rfl, rfl, htot_t_180⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, hnm_t_185, hnc_t_185, rfl, rfl, htot_t_185⟩, ⟨by decide, hnm_t_185, hnc_t_185, rfl, rfl, htot_t_185⟩⟩, ⟨by decide, hnm_t_185, hnc_t_185, rfl, rfl, htot_t_185⟩⟩, ⟨by decide, hnm_t_185, hnc_t_185, rfl, rfl, htot_t_185⟩⟩, ⟨⟨⟨⟨by decide, hnm_t_190, hnc_t_190, rfl, rfl, htot_t_190⟩, ⟨by decide, hnm_t_190, hnc_t_190, rfl, rfl, htot_t_190⟩⟩, ⟨by decide, hnm_t_190, hnc_t_190, rfl, rfl, htot_t_190⟩⟩, ⟨by decide, hnm_t_190, hnc_t_190, rfl, rfl, htot_t_190⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨by decide, hnm_t_195, hnc_t_195, rfl, rfl, htot_t_195⟩, ⟨by decide, hnm_t_195, hnc_t_195, rfl, rfl, htot_t_195⟩⟩, ⟨by decide, hnm_t_195, hnc_t_195, rfl, rfl, htot_t_195⟩⟩, ⟨by decide, hnm_t_195, hnc_t_195, rfl, rfl, htot_t_195⟩⟩, ⟨⟨⟨⟨by decide, hnm_t_201, hnc_t_201, rfl, rfl, htot_t_201⟩, ⟨by decide, hnm_t_201, hnc_t_201, rfl, rfl, htot_t_201⟩⟩, ⟨by decide, hnm_t_201, hnc_t_201, rfl, rfl, htot_t_201⟩⟩, ⟨by decide, hnm_t_201, hnc_t_201, rfl, rfl, htot_t_201⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, hnm_t_206, hnc_t_206, rfl, rfl, htot_t_206⟩, ⟨by decide, hnm_t_206, hnc_t_206, rfl, rfl, htot_t_206⟩⟩, ⟨by decide, hnm_t_206, hnc_t_206, rfl, rfl, htot_t_206⟩⟩, ⟨by decide, hnm_t_206, hnc_t_206, rfl, rfl, htot_t_206⟩⟩, ⟨⟨⟨⟨by decide, hnm_t_211, hnc_t_211, rfl, rfl, htot_t_211⟩, ⟨by decide, hnm_t_211, hnc_t_211, rfl, rfl, htot_t_211⟩⟩, ⟨by decide, hnm_t_211, hnc_t_211, rfl, rfl, htot_t_211⟩⟩, ⟨by decide, hnm_t_211, hnc_t_211, rfl, rfl, htot_t_211⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨by decide, hnm_t_216, hnc_t_216, rfl, rfl, htot_t_216⟩, ⟨by decide, hnm_t_216, hnc_t_216, rfl, rfl, htot_t_216⟩⟩, ⟨by decide, hnm_t_216, hnc_t_216, rfl, rfl, htot_t_216⟩⟩, ⟨by decide, hnm_t_216, hnc_t_216, rfl, rfl, htot_t_216⟩⟩, ⟨⟨⟨⟨by decide, hnm_t_222, hnc_t_222, rfl, rfl, htot_t_222⟩, ⟨by decide, hnm_t_222, hnc_t_222, rfl, rfl, htot_t_222⟩⟩, ⟨by decide, hnm_t_222, hnc_t_222, rfl, rfl, htot_t_222⟩⟩, ⟨by decide, hnm_t_222, hnc_t_222, rfl, rfl, htot_t_222⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, hnm_t_227, hnc_t_227, rfl, rfl, htot_t_227⟩, ⟨by decide, hnm_t_227, hnc_t_227, rfl, rfl, htot_t_227⟩⟩, ⟨by decide, hnm_t_227, hnc_t_227, rfl, rfl, htot_t_227⟩⟩, ⟨by decide, hnm_t_227, hnc_t_227, rfl, rfl, htot_t_227⟩⟩, ⟨⟨⟨⟨by decide, hnm_t_232, hnc_t_232, rfl, rfl, htot_t_232⟩, ⟨by decide, hnm_t_232, hnc_t_232, rfl, rfl, htot_t_232⟩⟩, ⟨by decide, hnm_t_232, hnc_t_232, rfl, rfl, htot_t_232⟩⟩, ⟨by decide, hnm_t_232, hnc_t_232, rfl, rfl, htot_t_232⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨by decide, hnm_t_237, hnc_t_237, rfl, rfl, htot_t_237⟩, ⟨by decide, hnm_t_237, hnc_t_237, rfl, rfl, htot_t_237⟩⟩, ⟨by decide, hnm_t_237, hnc_t_237, rfl, rfl, htot_t_237⟩⟩, ⟨by decide, hnm_t_237, hnc_t_237, rfl, rfl, htot_t_237⟩⟩, ⟨⟨⟨⟨by decide, hnm_t_243, hnc_t_243, rfl, rfl, htot_t_243⟩, ⟨by decide, hnm_t_243, hnc_t_243, rfl, rfl, htot_t_243⟩⟩, ⟨by decide, hnm_t_243, hnc_t_243, rfl, rfl, htot_t_243⟩⟩, ⟨by decide, hnm_t_243, hnc_t_243, rfl, rfl, htot_t_243⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, hnm_t_248, hnc_t_248, rfl, rfl, htot_t_248⟩, ⟨by decide, hnm_t_248, hnc_t_248, rfl, rfl, htot_t_248⟩⟩, ⟨by decide, hnm_t_248, hnc_t_248, rfl, rfl, htot_t_248⟩⟩, ⟨by decide, hnm_t_248, hnc_t_248, rfl, rfl, htot_t_248⟩⟩, ⟨⟨⟨⟨by decide, hnm_t_253, hnc_t_253, rfl, rfl, htot_t_253⟩, ⟨by decide, hnm_t_253, hnc_t_253, rfl, rfl, htot_t_253⟩⟩, ⟨by decide, hnm_t_253, hnc_t_253, rfl, rfl, htot_t_253⟩⟩, ⟨by decide, hnm_t_253, hnc_t_253, rfl, rfl, htot_t_253⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨by decide, hnm_t_258, hnc_t_258, rfl, rfl, htot_t_258⟩, ⟨by decide, hnm_t_258, hnc_t_258, rfl, rfl, htot_t_258⟩⟩, ⟨by decide, hnm_t_258, hnc_t_258, rfl, rfl, htot_t_258⟩⟩, ⟨by decide, hnm_t_258, hnc_t_258, rfl, rfl, htot_t_258⟩⟩, ⟨⟨⟨⟨by decide, hnm_t_264, hnc_t_264, rfl, rfl, htot_t_264⟩, ⟨by decide, hnm_t_264, hnc_t_264, rfl, rfl, htot_t_264⟩⟩, ⟨by decide, hnm_t_264, hnc_t_264, rfl, rfl, htot_t_264⟩⟩, ⟨by decide, hnm_t_264, hnc_t_264, rfl, rfl, htot_t_264⟩⟩⟩, ⟨⟨⟨⟨⟨by decide, hnm_t_269, hnc_t_269, rfl, rfl, htot_t_269⟩, ⟨by decide, hnm_t_269, hnc_t_269, rfl, rfl, htot_t_269⟩⟩, ⟨by decide, hnm_t_269, hnc_t_269, rfl, rfl, htot_t_269⟩⟩, ⟨by decide, hnm_t_269, hnc_t_269, rfl, rfl, htot_t_269⟩⟩, ⟨⟨⟨⟨by decide, hnm_t_274, hnc_t_274, rfl, rfl, htot_t_274⟩, ⟨by decide, hnm_t_274, hnc_t_274, rfl, rfl, htot_t_274⟩⟩, ⟨by decide, hnm_t_274, hnc_t_274, rfl, rfl, htot_t_274⟩⟩, ⟨by decide, hnm_t_274, hnc_t_274, rfl, rfl, htot_t_274⟩⟩⟩⟩⟩⟩⟩
      have hmax_c : ∀ u kv', exactVal (envAt env2NegInf 0 u kv') MNegInf Numerics.t_279 = exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_279 :=
        fun u kv' => LeafSpec.congr_max hspec_c hbase_c (fun u' kv'' idxT x h1 h2 h3 h4 h5 h6 => hsubst_c u' kv'' idxT x h1 h2 h3 h4 h5 h6) u kv'
      have hmsafe_c : ∀ u kv', exactVal (envAt env2NegInf 0 u kv') MNegInf Numerics.t_280 = exactVal (envAt envNegInf 0 u kv') MNegInf Numerics.t_280 := by
        intro u kv'
        change exactVal _ MNegInf (.app3 .selp (.app2 (.fsetp .eq false .f32 false) Numerics.t_279 (.const 4286578688)) (.const 0) Numerics.t_279) = _
        exact exactVal_congr_selp (exactVal_congr_noMath_app2 (.fsetp .eq false .f32 false) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h) (hmax_c u kv') rfl) rfl (hmax_c u kv')
      have hsum_c : exactVal (envAt env2NegInf 0 tv kv) MNegInf Numerics.t_312 = exactVal (envAt envNegInf 0 tv kv) MNegInf Numerics.t_312 :=
        LeafSpec.congr_sum hspec_c hbase_c hmsafe_c (fun u' kv'' idxT x h1 h2 h3 h4 h5 h6 => hsubst_c u' kv'' idxT x h1 h2 h3 h4 h5 h6) tv kv
      have hlse_c : exactVal (envAt env2NegInf 0 tv kv) MNegInf Numerics.t_313 = exactVal (envAt envNegInf 0 tv kv) MNegInf Numerics.t_313 := by
        change exactVal _ MNegInf (.app3 .selp (.app2 (.fsetp .eq true .f32 false) Numerics.t_312 (.const 0)) (.const 2139095040)
          (.app3 (.ffma fMod .f32) (.app1 (.fun1 .lg2 exMod .f32) Numerics.t_312) (.const 1060205080) Numerics.t_280)) = _
        refine exactVal_congr_selp (exactVal_congr_noMath_app2 (.fsetp .eq true .f32 false) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h) hsum_c rfl) rfl ?_
        exact exactVal_congr_ffma_lg2 hsum_c (hmsafe_c tv kv)
      exact ⟨fun p hp => hbase_c tv kv p hp, hlse_c⟩

set_option maxHeartbeats 2000000 in
private theorem neginf_fd0_congr (tv kv i0 : ℤ) :
    exactVal (envAtIndices env1NegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.fd_0.body =
      exactVal (envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.fd_0.body := by
        have hnc_agree : EnvCtaAgree (envAtIndices env1NegInf 0 tv kv Numerics.fd_0.indices [i0]) (envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0]) := by
          intro v hv _; simp only [envAtIndices]
          cases (Numerics.fd_0.indices.zip [i0]).lookup v with
          | some _ => rfl
          | none =>
            simp only [envAt]; split_ifs
            · rfl
            · rfl
            · cases v <;> first | rfl | cases hv
        have hnc_ev : ∀ x : SymTerm, noMathOps x = true → hasCallTerm x = false →
            exactVal (envAtIndices env1NegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf x = exactVal (envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf x := by
          intro x hnm hnc; rw [exactVal, exactVal, readExp_of_noMathOps hnm]; exact (hnc_agree.evalVal_eq hnc).symm
        have hro_congr : ∀ (s : Nat) {a b : SymTerm},
            exactVal (envAtIndices env1NegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf a = exactVal (envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf a →
            exactVal (envAtIndices env1NegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf b = exactVal (envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf b →
            (∀ tv' kv', envAtIndices env1NegInf 0 tv kv Numerics.fd_0.indices [i0] (.readAt 0 s 0 tv' kv') = envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0] (.readAt 0 s 0 tv' kv')) →
            exactVal (envAtIndices env1NegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf (.app2 (.readOf 0 s 0) a b) = exactVal (envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf (.app2 (.readOf 0 s 0) a b) := by
          intro s a b ha hb hslot; unfold exactVal at ha hb ⊢; rw [readExp_of_readsMath_false rfl]
          simp only [readExpChildren, SymTerm.evalVal, ha, hb]
          cases a.readExp.evalVal (envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf with | none => rfl | some va =>
            cases b.readExp.evalVal (envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf with | none => rfl | some vb =>
              cases va <;> cases vb <;> try rfl
              exact hslot _ _
        have hiter_c := hnc_ev (.var (.iter 0)) rfl rfl
        have hnm_t_101 : noMathOps Numerics.t_101 = true := by decide
        have hnc_t_101 : hasCallTerm Numerics.t_101 = false := by decide
        have hc_t_101 := hnc_ev Numerics.t_101 hnm_t_101 hnc_t_101
        have hnm_t_319 : noMathOps Numerics.t_319 = true := by decide
        have hnc_t_319 : hasCallTerm Numerics.t_319 = false := by decide
        have hc_t_319 := hnc_ev Numerics.t_319 hnm_t_319 hnc_t_319
        have hnm_t_321 : noMathOps Numerics.t_321 = true := by decide
        have hnc_t_321 : hasCallTerm Numerics.t_321 = false := by decide
        have hc_t_321 := hnc_ev Numerics.t_321 hnm_t_321 hnc_t_321
        have hnm_t_323 : noMathOps Numerics.t_323 = true := by decide
        have hnc_t_323 : hasCallTerm Numerics.t_323 = false := by decide
        have hc_t_323 := hnc_ev Numerics.t_323 hnm_t_323 hnc_t_323
        have hnm_t_324 : noMathOps Numerics.t_324 = true := by decide
        have hnc_t_324 : hasCallTerm Numerics.t_324 = false := by decide
        have hc_t_324 := hnc_ev Numerics.t_324 hnm_t_324 hnc_t_324
        have hnm_t_325 : noMathOps Numerics.t_325 = true := by simp only [Numerics.t_325, noMathOps, hnm_t_321, hnm_t_323, hnm_t_324, hnm_t_319, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_325 : hasCallTerm Numerics.t_325 = false := by simp only [Numerics.t_325, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_321, hnc_t_323, hnc_t_324, hnc_t_319, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_325 := hnc_ev Numerics.t_325 hnm_t_325 hnc_t_325
        have hnm_t_326 : noMathOps Numerics.t_326 = true := by simp only [Numerics.t_326, noMathOps, hnm_t_325, hnm_t_321, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_326 : hasCallTerm Numerics.t_326 = false := by simp only [Numerics.t_326, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_325, hnc_t_321, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_326 := hnc_ev Numerics.t_326 hnm_t_326 hnc_t_326
        have hnm_t_328 : noMathOps Numerics.t_328 = true := by decide
        have hnc_t_328 : hasCallTerm Numerics.t_328 = false := by decide
        have hc_t_328 := hnc_ev Numerics.t_328 hnm_t_328 hnc_t_328
        have hnm_t_330 : noMathOps Numerics.t_330 = true := by decide
        have hnc_t_330 : hasCallTerm Numerics.t_330 = false := by decide
        have hc_t_330 := hnc_ev Numerics.t_330 hnm_t_330 hnc_t_330
        have hnm_t_331 : noMathOps Numerics.t_331 = true := by decide
        have hnc_t_331 : hasCallTerm Numerics.t_331 = false := by decide
        have hc_t_331 := hnc_ev Numerics.t_331 hnm_t_331 hnc_t_331
        have hnm_t_332 : noMathOps Numerics.t_332 = true := by simp only [Numerics.t_332, noMathOps, hnm_t_328, hnm_t_330, hnm_t_331, hnm_t_319, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_332 : hasCallTerm Numerics.t_332 = false := by simp only [Numerics.t_332, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_328, hnc_t_330, hnc_t_331, hnc_t_319, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_332 := hnc_ev Numerics.t_332 hnm_t_332 hnc_t_332
        have hnm_t_333 : noMathOps Numerics.t_333 = true := by simp only [Numerics.t_333, noMathOps, hnm_t_332, hnm_t_328, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_333 : hasCallTerm Numerics.t_333 = false := by simp only [Numerics.t_333, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_332, hnc_t_328, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_333 := hnc_ev Numerics.t_333 hnm_t_333 hnc_t_333
        have hnm_t_334 : noMathOps Numerics.t_334 = true := by simp only [Numerics.t_334, noMathOps, hnm_t_333, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_334 : hasCallTerm Numerics.t_334 = false := by simp only [Numerics.t_334, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_333, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_334 := hnc_ev Numerics.t_334 hnm_t_334 hnc_t_334
        have hnm_t_336 : noMathOps Numerics.t_336 = true := by decide
        have hnc_t_336 : hasCallTerm Numerics.t_336 = false := by decide
        have hc_t_336 := hnc_ev Numerics.t_336 hnm_t_336 hnc_t_336
        have hnm_t_338 : noMathOps Numerics.t_338 = true := by decide
        have hnc_t_338 : hasCallTerm Numerics.t_338 = false := by decide
        have hc_t_338 := hnc_ev Numerics.t_338 hnm_t_338 hnc_t_338
        have hnm_t_339 : noMathOps Numerics.t_339 = true := by decide
        have hnc_t_339 : hasCallTerm Numerics.t_339 = false := by decide
        have hc_t_339 := hnc_ev Numerics.t_339 hnm_t_339 hnc_t_339
        have hnm_t_340 : noMathOps Numerics.t_340 = true := by simp only [Numerics.t_340, noMathOps, hnm_t_336, hnm_t_338, hnm_t_339, hnm_t_319, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_340 : hasCallTerm Numerics.t_340 = false := by simp only [Numerics.t_340, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_336, hnc_t_338, hnc_t_339, hnc_t_319, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_340 := hnc_ev Numerics.t_340 hnm_t_340 hnc_t_340
        have hnm_t_341 : noMathOps Numerics.t_341 = true := by simp only [Numerics.t_341, noMathOps, hnm_t_340, hnm_t_336, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_341 : hasCallTerm Numerics.t_341 = false := by simp only [Numerics.t_341, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_340, hnc_t_336, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_341 := hnc_ev Numerics.t_341 hnm_t_341 hnc_t_341
        have hnm_t_342 : noMathOps Numerics.t_342 = true := by simp only [Numerics.t_342, noMathOps, hnm_t_341, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_342 : hasCallTerm Numerics.t_342 = false := by simp only [Numerics.t_342, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_341, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_342 := hnc_ev Numerics.t_342 hnm_t_342 hnc_t_342
        have hnm_t_344 : noMathOps Numerics.t_344 = true := by decide
        have hnc_t_344 : hasCallTerm Numerics.t_344 = false := by decide
        have hc_t_344 := hnc_ev Numerics.t_344 hnm_t_344 hnc_t_344
        have hnm_t_346 : noMathOps Numerics.t_346 = true := by decide
        have hnc_t_346 : hasCallTerm Numerics.t_346 = false := by decide
        have hc_t_346 := hnc_ev Numerics.t_346 hnm_t_346 hnc_t_346
        have hnm_t_347 : noMathOps Numerics.t_347 = true := by decide
        have hnc_t_347 : hasCallTerm Numerics.t_347 = false := by decide
        have hc_t_347 := hnc_ev Numerics.t_347 hnm_t_347 hnc_t_347
        have hnm_t_348 : noMathOps Numerics.t_348 = true := by simp only [Numerics.t_348, noMathOps, hnm_t_344, hnm_t_346, hnm_t_347, hnm_t_319, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_348 : hasCallTerm Numerics.t_348 = false := by simp only [Numerics.t_348, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_344, hnc_t_346, hnc_t_347, hnc_t_319, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_348 := hnc_ev Numerics.t_348 hnm_t_348 hnc_t_348
        have hnm_t_349 : noMathOps Numerics.t_349 = true := by simp only [Numerics.t_349, noMathOps, hnm_t_348, hnm_t_344, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_349 : hasCallTerm Numerics.t_349 = false := by simp only [Numerics.t_349, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_348, hnc_t_344, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_349 := hnc_ev Numerics.t_349 hnm_t_349 hnc_t_349
        have hnm_t_350 : noMathOps Numerics.t_350 = true := by simp only [Numerics.t_350, noMathOps, hnm_t_349, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_350 : hasCallTerm Numerics.t_350 = false := by simp only [Numerics.t_350, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_349, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_350 := hnc_ev Numerics.t_350 hnm_t_350 hnc_t_350
        have hc_t_351 : exactVal (envAtIndices env1NegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_351 = exactVal (envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_351 := (hro_congr 114 hc_t_321 hiter_c (by intro tv' kv'; simp only [envAtIndices, Numerics.fd_0, List.zip_cons_cons, List.zip_nil_right, List.lookup, envAt]; rfl))
        have hc_t_352_g := hnc_ev (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (Numerics.t_323) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (Numerics.t_101) (Numerics.t_324))) (by simp only [noMathOps, hnm_t_323, hnm_t_101, hnm_t_324, Bool.and_self, Bool.and_true, Bool.true_and]) (by simp only [hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_323, hnc_t_101, hnc_t_324, Bool.or_self, Bool.or_false, Bool.false_or])
        have hc_t_352 : exactVal (envAtIndices env1NegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_352 = exactVal (envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_352 := exactVal_congr_selp hc_t_352_g rfl hc_t_351
        have hnm_t_353 : noMathOps Numerics.t_353 = true := by simp only [Numerics.t_353, noMathOps, hnm_t_326, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_353 : hasCallTerm Numerics.t_353 = false := by simp only [Numerics.t_353, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_326, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_353 := hnc_ev Numerics.t_353 hnm_t_353 hnc_t_353
        have hc_t_354 : exactVal (envAtIndices env1NegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_354 = exactVal (envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_354 := (hro_congr 133 hc_t_328 hiter_c (by intro tv' kv'; simp only [envAtIndices, Numerics.fd_0, List.zip_cons_cons, List.zip_nil_right, List.lookup, envAt]; rfl))
        have hc_t_355_g := hnc_ev (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_330) (SymTerm.const 32)) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (Numerics.t_101) (Numerics.t_331))) (by simp only [noMathOps, hnm_t_330, hnm_t_101, hnm_t_331, Bool.and_self, Bool.and_true, Bool.true_and]) (by simp only [hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_330, hnc_t_101, hnc_t_331, Bool.or_self, Bool.or_false, Bool.false_or])
        have hc_t_355 : exactVal (envAtIndices env1NegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_355 = exactVal (envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_355 := exactVal_congr_selp hc_t_355_g rfl hc_t_354
        have hc_t_356 : exactVal (envAtIndices env1NegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_356 = exactVal (envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_356 := (hro_congr 147 hc_t_336 hiter_c (by intro tv' kv'; simp only [envAtIndices, Numerics.fd_0, List.zip_cons_cons, List.zip_nil_right, List.lookup, envAt]; rfl))
        have hc_t_357_g := hnc_ev (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_338) (SymTerm.const 64)) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (Numerics.t_101) (Numerics.t_339))) (by simp only [noMathOps, hnm_t_338, hnm_t_101, hnm_t_339, Bool.and_self, Bool.and_true, Bool.true_and]) (by simp only [hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_338, hnc_t_101, hnc_t_339, Bool.or_self, Bool.or_false, Bool.false_or])
        have hc_t_357 : exactVal (envAtIndices env1NegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_357 = exactVal (envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_357 := exactVal_congr_selp hc_t_357_g rfl hc_t_356
        have hc_t_358 : exactVal (envAtIndices env1NegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_358 = exactVal (envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_358 := (hro_congr 161 hc_t_344 hiter_c (by intro tv' kv'; simp only [envAtIndices, Numerics.fd_0, List.zip_cons_cons, List.zip_nil_right, List.lookup, envAt]; rfl))
        have hc_t_359_g := hnc_ev (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (Numerics.t_346) (SymTerm.const 96)) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (Numerics.t_101) (Numerics.t_347))) (by simp only [noMathOps, hnm_t_346, hnm_t_101, hnm_t_347, Bool.and_self, Bool.and_true, Bool.true_and]) (by simp only [hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_346, hnc_t_101, hnc_t_347, Bool.or_self, Bool.or_false, Bool.false_or])
        have hc_t_359 : exactVal (envAtIndices env1NegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_359 = exactVal (envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_359 := exactVal_congr_selp hc_t_359_g rfl hc_t_358
        have hnm_t_360 : noMathOps Numerics.t_360 = true := by decide
        have hnc_t_360 : hasCallTerm Numerics.t_360 = false := by decide
        have hc_t_360 := hnc_ev Numerics.t_360 hnm_t_360 hnc_t_360
        have hc_t_361_g := hnc_ev (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (Numerics.t_349) (SymTerm.app2 (Fn2.pbin (PBin.or)) (Numerics.t_353) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (Numerics.t_321) (Numerics.t_344)))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (Numerics.t_334) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (Numerics.t_328) (Numerics.t_344)))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (Numerics.t_342) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (Numerics.t_336) (Numerics.t_344)))) (by simp only [noMathOps, hnm_t_349, hnm_t_353, hnm_t_321, hnm_t_344, hnm_t_334, hnm_t_328, hnm_t_342, hnm_t_336, Bool.and_self, Bool.and_true, Bool.true_and]) (by simp only [hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_349, hnc_t_353, hnc_t_321, hnc_t_344, hnc_t_334, hnc_t_328, hnc_t_342, hnc_t_336, Bool.or_self, Bool.or_false, Bool.false_or])
        have hc_t_361 : exactVal (envAtIndices env1NegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_361 = exactVal (envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_361 := exactVal_congr_selp hc_t_361_g hc_t_359 hc_t_360
        have hc_t_362_g := hnc_ev (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (Numerics.t_341) (SymTerm.app2 (Fn2.pbin (PBin.or)) (Numerics.t_353) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (Numerics.t_321) (Numerics.t_336)))) (SymTerm.app2 (Fn2.pbin (PBin.or)) (Numerics.t_334) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (Numerics.t_328) (Numerics.t_336)))) (Numerics.t_350)) (by simp only [noMathOps, hnm_t_341, hnm_t_353, hnm_t_321, hnm_t_336, hnm_t_334, hnm_t_328, hnm_t_350, Bool.and_self, Bool.and_true, Bool.true_and]) (by simp only [hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_341, hnc_t_353, hnc_t_321, hnc_t_336, hnc_t_334, hnc_t_328, hnc_t_350, Bool.or_self, Bool.or_false, Bool.false_or])
        have hc_t_362 : exactVal (envAtIndices env1NegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_362 = exactVal (envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_362 := exactVal_congr_selp hc_t_362_g hc_t_357 hc_t_361
        have hc_t_363_g := hnc_ev (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (Numerics.t_333) (SymTerm.app2 (Fn2.pbin (PBin.or)) (Numerics.t_353) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (Numerics.t_321) (Numerics.t_328)))) (Numerics.t_342)) (Numerics.t_350)) (by simp only [noMathOps, hnm_t_333, hnm_t_353, hnm_t_321, hnm_t_328, hnm_t_342, hnm_t_350, Bool.and_self, Bool.and_true, Bool.true_and]) (by simp only [hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_333, hnc_t_353, hnc_t_321, hnc_t_328, hnc_t_342, hnc_t_350, Bool.or_self, Bool.or_false, Bool.false_or])
        have hc_t_363 : exactVal (envAtIndices env1NegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_363 = exactVal (envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_363 := exactVal_congr_selp hc_t_363_g hc_t_355 hc_t_362
        have hc_t_364_g := hnc_ev (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (Numerics.t_326) (Numerics.t_334)) (Numerics.t_342)) (Numerics.t_350)) (by simp only [noMathOps, hnm_t_326, hnm_t_334, hnm_t_342, hnm_t_350, Bool.and_self, Bool.and_true, Bool.true_and]) (by simp only [hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_326, hnc_t_334, hnc_t_342, hnc_t_350, Bool.or_self, Bool.or_false, Bool.false_or])
        have hc_t_364 : exactVal (envAtIndices env1NegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_364 = exactVal (envAtIndices envNegInf 0 tv kv Numerics.fd_0.indices [i0]) MNegInf Numerics.t_364 := exactVal_congr_selp hc_t_364_g hc_t_352 hc_t_363
        exact hc_t_364

set_option maxHeartbeats 2000000 in
private theorem neginf_rd0_congr (tv kv : ℤ) :
    exactVal (envAt env3NegInf 0 tv kv) MNegInf Numerics.rd_0.body =
      exactVal (envAt envNegInf 0 tv kv) MNegInf Numerics.rd_0.body := by
        have hnc_agree : EnvCtaAgree (envAt env3NegInf 0 tv kv) (envAt envNegInf 0 tv kv) := by
          intro v hv _; simp only [envAt]
          split_ifs
          · rfl
          · rfl
          · cases v <;> first | rfl | cases hv
        have hnc_ev : ∀ x : SymTerm, noMathOps x = true → hasCallTerm x = false →
            exactVal (envAt env3NegInf 0 tv kv) MNegInf x = exactVal (envAt envNegInf 0 tv kv) MNegInf x := by
          intro x hnm hnc; rw [exactVal, exactVal, readExp_of_noMathOps hnm]; exact (hnc_agree.evalVal_eq hnc).symm
        have htid_c := hnc_ev (.var .tid) rfl rfl
        have hiter_c := hnc_ev (.var (.iter 0)) rfl rfl
        have hro_congr : ∀ (s : Nat) {a b : SymTerm},
            exactVal (envAt env3NegInf 0 tv kv) MNegInf a = exactVal (envAt envNegInf 0 tv kv) MNegInf a →
            exactVal (envAt env3NegInf 0 tv kv) MNegInf b = exactVal (envAt envNegInf 0 tv kv) MNegInf b →
            (∀ tv' kv', envAt env3NegInf 0 tv kv (.readAt 0 s 0 tv' kv') = envAt envNegInf 0 tv kv (.readAt 0 s 0 tv' kv')) →
            exactVal (envAt env3NegInf 0 tv kv) MNegInf (.app2 (.readOf 0 s 0) a b) = exactVal (envAt envNegInf 0 tv kv) MNegInf (.app2 (.readOf 0 s 0) a b) := by
          intro s a b ha hb hslot; unfold exactVal at ha hb ⊢; rw [readExp_of_readsMath_false rfl]
          simp only [readExpChildren, SymTerm.evalVal, ha, hb]
          cases a.readExp.evalVal (envAt envNegInf 0 tv kv) MNegInf with | none => rfl | some va =>
            cases b.readExp.evalVal (envAt envNegInf 0 tv kv) MNegInf with | none => rfl | some vb =>
              cases va <;> cases vb <;> try rfl
              exact hslot _ _
        have hnm_t_4 : noMathOps Numerics.t_4 = true := by decide
        have hnc_t_4 : hasCallTerm Numerics.t_4 = false := by decide
        have hc_t_4 := hnc_ev Numerics.t_4 hnm_t_4 hnc_t_4
        have hnm_t_8 : noMathOps Numerics.t_8 = true := by decide
        have hnc_t_8 : hasCallTerm Numerics.t_8 = false := by decide
        have hc_t_8 := hnc_ev Numerics.t_8 hnm_t_8 hnc_t_8
        have hnm_t_10 : noMathOps Numerics.t_10 = true := by decide
        have hnc_t_10 : hasCallTerm Numerics.t_10 = false := by decide
        have hc_t_10 := hnc_ev Numerics.t_10 hnm_t_10 hnc_t_10
        have hnm_t_11 : noMathOps Numerics.t_11 = true := by simp only [Numerics.t_11, noMathOps, hnm_t_8, hnm_t_10, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_11 : hasCallTerm Numerics.t_11 = false := by simp only [Numerics.t_11, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_8, hnc_t_10, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_11 := hnc_ev Numerics.t_11 hnm_t_11 hnc_t_11
        have hnm_t_12 : noMathOps Numerics.t_12 = true := by simp only [Numerics.t_12, noMathOps, hnm_t_10, hnm_t_11, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_12 : hasCallTerm Numerics.t_12 = false := by simp only [Numerics.t_12, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_10, hnc_t_11, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_12 := hnc_ev Numerics.t_12 hnm_t_12 hnc_t_12
        have hnm_t_16 : noMathOps Numerics.t_16 = true := by decide
        have hnc_t_16 : hasCallTerm Numerics.t_16 = false := by decide
        have hc_t_16 := hnc_ev Numerics.t_16 hnm_t_16 hnc_t_16
        have hnm_t_18 : noMathOps Numerics.t_18 = true := by decide
        have hnc_t_18 : hasCallTerm Numerics.t_18 = false := by decide
        have hc_t_18 := hnc_ev Numerics.t_18 hnm_t_18 hnc_t_18
        have hnm_t_19 : noMathOps Numerics.t_19 = true := by simp only [Numerics.t_19, noMathOps, hnm_t_16, hnm_t_18, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_19 : hasCallTerm Numerics.t_19 = false := by simp only [Numerics.t_19, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_16, hnc_t_18, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_19 := hnc_ev Numerics.t_19 hnm_t_19 hnc_t_19
        have hnm_t_20 : noMathOps Numerics.t_20 = true := by simp only [Numerics.t_20, noMathOps, hnm_t_18, hnm_t_19, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_20 : hasCallTerm Numerics.t_20 = false := by simp only [Numerics.t_20, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_18, hnc_t_19, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_20 := hnc_ev Numerics.t_20 hnm_t_20 hnc_t_20
        have hnm_t_21 : noMathOps Numerics.t_21 = true := by simp only [Numerics.t_21, noMathOps, hnm_t_20, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_21 : hasCallTerm Numerics.t_21 = false := by simp only [Numerics.t_21, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_20, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_21 := hnc_ev Numerics.t_21 hnm_t_21 hnc_t_21
        have hnm_t_25 : noMathOps Numerics.t_25 = true := by decide
        have hnc_t_25 : hasCallTerm Numerics.t_25 = false := by decide
        have hc_t_25 := hnc_ev Numerics.t_25 hnm_t_25 hnc_t_25
        have hnm_t_27 : noMathOps Numerics.t_27 = true := by decide
        have hnc_t_27 : hasCallTerm Numerics.t_27 = false := by decide
        have hc_t_27 := hnc_ev Numerics.t_27 hnm_t_27 hnc_t_27
        have hnm_t_28 : noMathOps Numerics.t_28 = true := by simp only [Numerics.t_28, noMathOps, hnm_t_25, hnm_t_27, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_28 : hasCallTerm Numerics.t_28 = false := by simp only [Numerics.t_28, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_25, hnc_t_27, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_28 := hnc_ev Numerics.t_28 hnm_t_28 hnc_t_28
        have hnm_t_29 : noMathOps Numerics.t_29 = true := by simp only [Numerics.t_29, noMathOps, hnm_t_27, hnm_t_28, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_29 : hasCallTerm Numerics.t_29 = false := by simp only [Numerics.t_29, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_27, hnc_t_28, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_29 := hnc_ev Numerics.t_29 hnm_t_29 hnc_t_29
        have hnm_t_30 : noMathOps Numerics.t_30 = true := by simp only [Numerics.t_30, noMathOps, hnm_t_29, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_30 : hasCallTerm Numerics.t_30 = false := by simp only [Numerics.t_30, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_29, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_30 := hnc_ev Numerics.t_30 hnm_t_30 hnc_t_30
        have hnm_t_34 : noMathOps Numerics.t_34 = true := by decide
        have hnc_t_34 : hasCallTerm Numerics.t_34 = false := by decide
        have hc_t_34 := hnc_ev Numerics.t_34 hnm_t_34 hnc_t_34
        have hnm_t_36 : noMathOps Numerics.t_36 = true := by decide
        have hnc_t_36 : hasCallTerm Numerics.t_36 = false := by decide
        have hc_t_36 := hnc_ev Numerics.t_36 hnm_t_36 hnc_t_36
        have hnm_t_37 : noMathOps Numerics.t_37 = true := by simp only [Numerics.t_37, noMathOps, hnm_t_34, hnm_t_36, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_37 : hasCallTerm Numerics.t_37 = false := by simp only [Numerics.t_37, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_34, hnc_t_36, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_37 := hnc_ev Numerics.t_37 hnm_t_37 hnc_t_37
        have hnm_t_38 : noMathOps Numerics.t_38 = true := by simp only [Numerics.t_38, noMathOps, hnm_t_36, hnm_t_37, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_38 : hasCallTerm Numerics.t_38 = false := by simp only [Numerics.t_38, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_36, hnc_t_37, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_38 := hnc_ev Numerics.t_38 hnm_t_38 hnc_t_38
        have hnm_t_39 : noMathOps Numerics.t_39 = true := by simp only [Numerics.t_39, noMathOps, hnm_t_38, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_39 : hasCallTerm Numerics.t_39 = false := by simp only [Numerics.t_39, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_38, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_39 := hnc_ev Numerics.t_39 hnm_t_39 hnc_t_39
        have hnm_t_40 : noMathOps Numerics.t_40 = true := by decide
        have hnc_t_40 : hasCallTerm Numerics.t_40 = false := by decide
        have hc_t_40 := hnc_ev Numerics.t_40 hnm_t_40 hnc_t_40
        have hnm_t_43 : noMathOps Numerics.t_43 = true := by decide
        have hnc_t_43 : hasCallTerm Numerics.t_43 = false := by decide
        have hc_t_43 := hnc_ev Numerics.t_43 hnm_t_43 hnc_t_43
        have hnm_t_44 : noMathOps Numerics.t_44 = true := by simp only [Numerics.t_44, noMathOps, hnm_t_40, hnm_t_43, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_44 : hasCallTerm Numerics.t_44 = false := by simp only [Numerics.t_44, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_40, hnc_t_43, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_44 := hnc_ev Numerics.t_44 hnm_t_44 hnc_t_44
        have hnm_t_45 : noMathOps Numerics.t_45 = true := by simp only [Numerics.t_45, noMathOps, hnm_t_43, hnm_t_44, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_45 : hasCallTerm Numerics.t_45 = false := by simp only [Numerics.t_45, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_43, hnc_t_44, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_45 := hnc_ev Numerics.t_45 hnm_t_45 hnc_t_45
        have hnm_t_46 : noMathOps Numerics.t_46 = true := by simp only [Numerics.t_46, noMathOps, hnm_t_45, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_46 : hasCallTerm Numerics.t_46 = false := by simp only [Numerics.t_46, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_45, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_46 := hnc_ev Numerics.t_46 hnm_t_46 hnc_t_46
        have hnm_t_47 : noMathOps Numerics.t_47 = true := by decide
        have hnc_t_47 : hasCallTerm Numerics.t_47 = false := by decide
        have hc_t_47 := hnc_ev Numerics.t_47 hnm_t_47 hnc_t_47
        have hnm_t_50 : noMathOps Numerics.t_50 = true := by decide
        have hnc_t_50 : hasCallTerm Numerics.t_50 = false := by decide
        have hc_t_50 := hnc_ev Numerics.t_50 hnm_t_50 hnc_t_50
        have hnm_t_51 : noMathOps Numerics.t_51 = true := by simp only [Numerics.t_51, noMathOps, hnm_t_47, hnm_t_50, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_51 : hasCallTerm Numerics.t_51 = false := by simp only [Numerics.t_51, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_47, hnc_t_50, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_51 := hnc_ev Numerics.t_51 hnm_t_51 hnc_t_51
        have hnm_t_52 : noMathOps Numerics.t_52 = true := by simp only [Numerics.t_52, noMathOps, hnm_t_50, hnm_t_51, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_52 : hasCallTerm Numerics.t_52 = false := by simp only [Numerics.t_52, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_50, hnc_t_51, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_52 := hnc_ev Numerics.t_52 hnm_t_52 hnc_t_52
        have hnm_t_53 : noMathOps Numerics.t_53 = true := by simp only [Numerics.t_53, noMathOps, hnm_t_52, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_53 : hasCallTerm Numerics.t_53 = false := by simp only [Numerics.t_53, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_52, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_53 := hnc_ev Numerics.t_53 hnm_t_53 hnc_t_53
        have hnm_t_54 : noMathOps Numerics.t_54 = true := by decide
        have hnc_t_54 : hasCallTerm Numerics.t_54 = false := by decide
        have hc_t_54 := hnc_ev Numerics.t_54 hnm_t_54 hnc_t_54
        have hnm_t_57 : noMathOps Numerics.t_57 = true := by decide
        have hnc_t_57 : hasCallTerm Numerics.t_57 = false := by decide
        have hc_t_57 := hnc_ev Numerics.t_57 hnm_t_57 hnc_t_57
        have hnm_t_58 : noMathOps Numerics.t_58 = true := by simp only [Numerics.t_58, noMathOps, hnm_t_54, hnm_t_57, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_58 : hasCallTerm Numerics.t_58 = false := by simp only [Numerics.t_58, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_54, hnc_t_57, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_58 := hnc_ev Numerics.t_58 hnm_t_58 hnc_t_58
        have hnm_t_59 : noMathOps Numerics.t_59 = true := by simp only [Numerics.t_59, noMathOps, hnm_t_57, hnm_t_58, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_59 : hasCallTerm Numerics.t_59 = false := by simp only [Numerics.t_59, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_57, hnc_t_58, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_59 := hnc_ev Numerics.t_59 hnm_t_59 hnc_t_59
        have hnm_t_60 : noMathOps Numerics.t_60 = true := by simp only [Numerics.t_60, noMathOps, hnm_t_59, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_60 : hasCallTerm Numerics.t_60 = false := by simp only [Numerics.t_60, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_59, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_60 := hnc_ev Numerics.t_60 hnm_t_60 hnc_t_60
        have hnm_t_61 : noMathOps Numerics.t_61 = true := by decide
        have hnc_t_61 : hasCallTerm Numerics.t_61 = false := by decide
        have hc_t_61 := hnc_ev Numerics.t_61 hnm_t_61 hnc_t_61
        have hnm_t_64 : noMathOps Numerics.t_64 = true := by decide
        have hnc_t_64 : hasCallTerm Numerics.t_64 = false := by decide
        have hc_t_64 := hnc_ev Numerics.t_64 hnm_t_64 hnc_t_64
        have hnm_t_65 : noMathOps Numerics.t_65 = true := by simp only [Numerics.t_65, noMathOps, hnm_t_61, hnm_t_64, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_65 : hasCallTerm Numerics.t_65 = false := by simp only [Numerics.t_65, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_61, hnc_t_64, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_65 := hnc_ev Numerics.t_65 hnm_t_65 hnc_t_65
        have hnm_t_66 : noMathOps Numerics.t_66 = true := by simp only [Numerics.t_66, noMathOps, hnm_t_64, hnm_t_65, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_66 : hasCallTerm Numerics.t_66 = false := by simp only [Numerics.t_66, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_64, hnc_t_65, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_66 := hnc_ev Numerics.t_66 hnm_t_66 hnc_t_66
        have hnm_t_67 : noMathOps Numerics.t_67 = true := by simp only [Numerics.t_67, noMathOps, hnm_t_66, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_67 : hasCallTerm Numerics.t_67 = false := by simp only [Numerics.t_67, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_66, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_67 := hnc_ev Numerics.t_67 hnm_t_67 hnc_t_67
        have hnm_t_68 : noMathOps Numerics.t_68 = true := by simp only [Numerics.t_68, noMathOps, hnm_t_12, hnm_t_21, hnm_t_30, hnm_t_39, hnm_t_46, hnm_t_53, hnm_t_60, hnm_t_67, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_68 : hasCallTerm Numerics.t_68 = false := by simp only [Numerics.t_68, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_12, hnc_t_21, hnc_t_30, hnc_t_39, hnc_t_46, hnc_t_53, hnc_t_60, hnc_t_67, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_68 := hnc_ev Numerics.t_68 hnm_t_68 hnc_t_68
        have hnm_t_69 : noMathOps Numerics.t_69 = true := by simp only [Numerics.t_69, noMathOps, hnm_t_12, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_69 : hasCallTerm Numerics.t_69 = false := by simp only [Numerics.t_69, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_12, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_69 := hnc_ev Numerics.t_69 hnm_t_69 hnc_t_69
        have hnm_t_70 : noMathOps Numerics.t_70 = true := by simp only [Numerics.t_70, noMathOps, hnm_t_20, hnm_t_69, hnm_t_8, hnm_t_16, hnm_t_30, hnm_t_39, hnm_t_46, hnm_t_53, hnm_t_60, hnm_t_67, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_70 : hasCallTerm Numerics.t_70 = false := by simp only [Numerics.t_70, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_20, hnc_t_69, hnc_t_8, hnc_t_16, hnc_t_30, hnc_t_39, hnc_t_46, hnc_t_53, hnc_t_60, hnc_t_67, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_70 := hnc_ev Numerics.t_70 hnm_t_70 hnc_t_70
        have hnm_t_71 : noMathOps Numerics.t_71 = true := by simp only [Numerics.t_71, noMathOps, hnm_t_29, hnm_t_69, hnm_t_8, hnm_t_25, hnm_t_21, hnm_t_16, hnm_t_39, hnm_t_46, hnm_t_53, hnm_t_60, hnm_t_67, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_71 : hasCallTerm Numerics.t_71 = false := by simp only [Numerics.t_71, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_29, hnc_t_69, hnc_t_8, hnc_t_25, hnc_t_21, hnc_t_16, hnc_t_39, hnc_t_46, hnc_t_53, hnc_t_60, hnc_t_67, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_71 := hnc_ev Numerics.t_71 hnm_t_71 hnc_t_71
        have hnm_t_72 : noMathOps Numerics.t_72 = true := by simp only [Numerics.t_72, noMathOps, hnm_t_38, hnm_t_69, hnm_t_8, hnm_t_34, hnm_t_21, hnm_t_16, hnm_t_30, hnm_t_25, hnm_t_46, hnm_t_53, hnm_t_60, hnm_t_67, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_72 : hasCallTerm Numerics.t_72 = false := by simp only [Numerics.t_72, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_38, hnc_t_69, hnc_t_8, hnc_t_34, hnc_t_21, hnc_t_16, hnc_t_30, hnc_t_25, hnc_t_46, hnc_t_53, hnc_t_60, hnc_t_67, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_72 := hnc_ev Numerics.t_72 hnm_t_72 hnc_t_72
        have hnm_t_73 : noMathOps Numerics.t_73 = true := by simp only [Numerics.t_73, noMathOps, hnm_t_11, hnm_t_10, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_73 : hasCallTerm Numerics.t_73 = false := by simp only [Numerics.t_73, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_11, hnc_t_10, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_73 := hnc_ev Numerics.t_73 hnm_t_73 hnc_t_73
        have hnm_t_74 : noMathOps Numerics.t_74 = true := by simp only [Numerics.t_74, noMathOps, hnm_t_44, hnm_t_43, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_74 : hasCallTerm Numerics.t_74 = false := by simp only [Numerics.t_74, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_44, hnc_t_43, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_74 := hnc_ev Numerics.t_74 hnm_t_74 hnc_t_74
        have hnm_t_75 : noMathOps Numerics.t_75 = true := by simp only [Numerics.t_75, noMathOps, hnm_t_19, hnm_t_18, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_75 : hasCallTerm Numerics.t_75 = false := by simp only [Numerics.t_75, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_19, hnc_t_18, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_75 := hnc_ev Numerics.t_75 hnm_t_75 hnc_t_75
        have hnm_t_76 : noMathOps Numerics.t_76 = true := by simp only [Numerics.t_76, noMathOps, hnm_t_28, hnm_t_27, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_76 : hasCallTerm Numerics.t_76 = false := by simp only [Numerics.t_76, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_28, hnc_t_27, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_76 := hnc_ev Numerics.t_76 hnm_t_76 hnc_t_76
        have hnm_t_77 : noMathOps Numerics.t_77 = true := by simp only [Numerics.t_77, noMathOps, hnm_t_37, hnm_t_36, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_77 : hasCallTerm Numerics.t_77 = false := by simp only [Numerics.t_77, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_37, hnc_t_36, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_77 := hnc_ev Numerics.t_77 hnm_t_77 hnc_t_77
        have hnm_t_78 : noMathOps Numerics.t_78 = true := by simp only [Numerics.t_78, noMathOps, hnm_t_45, hnm_t_69, hnm_t_73, hnm_t_74, hnm_t_10, hnm_t_8, hnm_t_40, hnm_t_21, hnm_t_75, hnm_t_18, hnm_t_16, hnm_t_30, hnm_t_76, hnm_t_27, hnm_t_25, hnm_t_39, hnm_t_77, hnm_t_36, hnm_t_34, hnm_t_53, hnm_t_60, hnm_t_67, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_78 : hasCallTerm Numerics.t_78 = false := by simp only [Numerics.t_78, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_45, hnc_t_69, hnc_t_73, hnc_t_74, hnc_t_10, hnc_t_8, hnc_t_40, hnc_t_21, hnc_t_75, hnc_t_18, hnc_t_16, hnc_t_30, hnc_t_76, hnc_t_27, hnc_t_25, hnc_t_39, hnc_t_77, hnc_t_36, hnc_t_34, hnc_t_53, hnc_t_60, hnc_t_67, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_78 := hnc_ev Numerics.t_78 hnm_t_78 hnc_t_78
        have hc_t_79 : exactVal (envAt env3NegInf 0 tv kv) MNegInf Numerics.t_79 = exactVal (envAt envNegInf 0 tv kv) MNegInf Numerics.t_79 := (hro_congr 480 hc_t_40 hiter_c (fun _ _ => rfl))
        have hnm_t_80 : noMathOps Numerics.t_80 = true := by simp only [Numerics.t_80, noMathOps, hnm_t_51, hnm_t_50, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_80 : hasCallTerm Numerics.t_80 = false := by simp only [Numerics.t_80, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_51, hnc_t_50, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_80 := hnc_ev Numerics.t_80 hnm_t_80 hnc_t_80
        have hnm_t_81 : noMathOps Numerics.t_81 = true := by simp only [Numerics.t_81, noMathOps, hnm_t_52, hnm_t_69, hnm_t_73, hnm_t_80, hnm_t_10, hnm_t_8, hnm_t_47, hnm_t_21, hnm_t_75, hnm_t_18, hnm_t_16, hnm_t_30, hnm_t_76, hnm_t_27, hnm_t_25, hnm_t_39, hnm_t_77, hnm_t_36, hnm_t_34, hnm_t_46, hnm_t_40, hnm_t_60, hnm_t_67, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_81 : hasCallTerm Numerics.t_81 = false := by simp only [Numerics.t_81, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_52, hnc_t_69, hnc_t_73, hnc_t_80, hnc_t_10, hnc_t_8, hnc_t_47, hnc_t_21, hnc_t_75, hnc_t_18, hnc_t_16, hnc_t_30, hnc_t_76, hnc_t_27, hnc_t_25, hnc_t_39, hnc_t_77, hnc_t_36, hnc_t_34, hnc_t_46, hnc_t_40, hnc_t_60, hnc_t_67, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_81 := hnc_ev Numerics.t_81 hnm_t_81 hnc_t_81
        have hc_t_82 : exactVal (envAt env3NegInf 0 tv kv) MNegInf Numerics.t_82 = exactVal (envAt envNegInf 0 tv kv) MNegInf Numerics.t_82 := (hro_congr 488 hc_t_47 hiter_c (fun _ _ => rfl))
        have hnm_t_83 : noMathOps Numerics.t_83 = true := by simp only [Numerics.t_83, noMathOps, hnm_t_58, hnm_t_57, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_83 : hasCallTerm Numerics.t_83 = false := by simp only [Numerics.t_83, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_58, hnc_t_57, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_83 := hnc_ev Numerics.t_83 hnm_t_83 hnc_t_83
        have hnm_t_84 : noMathOps Numerics.t_84 = true := by simp only [Numerics.t_84, noMathOps, hnm_t_59, hnm_t_69, hnm_t_73, hnm_t_83, hnm_t_10, hnm_t_8, hnm_t_54, hnm_t_21, hnm_t_75, hnm_t_18, hnm_t_16, hnm_t_30, hnm_t_76, hnm_t_27, hnm_t_25, hnm_t_39, hnm_t_77, hnm_t_36, hnm_t_34, hnm_t_46, hnm_t_40, hnm_t_53, hnm_t_47, hnm_t_67, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_84 : hasCallTerm Numerics.t_84 = false := by simp only [Numerics.t_84, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_59, hnc_t_69, hnc_t_73, hnc_t_83, hnc_t_10, hnc_t_8, hnc_t_54, hnc_t_21, hnc_t_75, hnc_t_18, hnc_t_16, hnc_t_30, hnc_t_76, hnc_t_27, hnc_t_25, hnc_t_39, hnc_t_77, hnc_t_36, hnc_t_34, hnc_t_46, hnc_t_40, hnc_t_53, hnc_t_47, hnc_t_67, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_84 := hnc_ev Numerics.t_84 hnm_t_84 hnc_t_84
        have hc_t_85 : exactVal (envAt env3NegInf 0 tv kv) MNegInf Numerics.t_85 = exactVal (envAt envNegInf 0 tv kv) MNegInf Numerics.t_85 := (hro_congr 496 hc_t_54 hiter_c (fun _ _ => rfl))
        have hnm_t_86 : noMathOps Numerics.t_86 = true := by simp only [Numerics.t_86, noMathOps, hnm_t_65, hnm_t_64, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_86 : hasCallTerm Numerics.t_86 = false := by simp only [Numerics.t_86, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_65, hnc_t_64, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_86 := hnc_ev Numerics.t_86 hnm_t_86 hnc_t_86
        have hnm_t_87 : noMathOps Numerics.t_87 = true := by simp only [Numerics.t_87, noMathOps, hnm_t_66, hnm_t_69, hnm_t_73, hnm_t_86, hnm_t_10, hnm_t_8, hnm_t_61, hnm_t_21, hnm_t_75, hnm_t_18, hnm_t_16, hnm_t_30, hnm_t_76, hnm_t_27, hnm_t_25, hnm_t_39, hnm_t_77, hnm_t_36, hnm_t_34, hnm_t_46, hnm_t_40, hnm_t_53, hnm_t_47, hnm_t_60, hnm_t_54, Bool.and_self, Bool.and_true, Bool.true_and]
        have hnc_t_87 : hasCallTerm Numerics.t_87 = false := by simp only [Numerics.t_87, hasCallTerm, isCallFn2, isCallTableVar, isThreadLocalSreg, hnc_t_66, hnc_t_69, hnc_t_73, hnc_t_86, hnc_t_10, hnc_t_8, hnc_t_61, hnc_t_21, hnc_t_75, hnc_t_18, hnc_t_16, hnc_t_30, hnc_t_76, hnc_t_27, hnc_t_25, hnc_t_39, hnc_t_77, hnc_t_36, hnc_t_34, hnc_t_46, hnc_t_40, hnc_t_53, hnc_t_47, hnc_t_60, hnc_t_54, Bool.or_self, Bool.or_false, Bool.false_or]
        have hc_t_87 := hnc_ev Numerics.t_87 hnm_t_87 hnc_t_87
        have hc_t_88 : exactVal (envAt env3NegInf 0 tv kv) MNegInf Numerics.t_88 = exactVal (envAt envNegInf 0 tv kv) MNegInf Numerics.t_88 := (hro_congr 504 hc_t_61 hiter_c (fun _ _ => rfl))
        have hc_t_89 : exactVal (envAt env3NegInf 0 tv kv) MNegInf Numerics.t_89 = exactVal (envAt envNegInf 0 tv kv) MNegInf Numerics.t_89 := (exactVal_congr_selp hc_t_87 hc_t_88 (exactVal_congr_noMath_app1 (Fn1.initShared (Width.w32)) rfl hc_t_4))
        have hc_t_90 : exactVal (envAt env3NegInf 0 tv kv) MNegInf Numerics.t_90 = exactVal (envAt envNegInf 0 tv kv) MNegInf Numerics.t_90 := (exactVal_congr_selp hc_t_84 hc_t_85 hc_t_89)
        have hc_t_91 : exactVal (envAt env3NegInf 0 tv kv) MNegInf Numerics.t_91 = exactVal (envAt envNegInf 0 tv kv) MNegInf Numerics.t_91 := (exactVal_congr_selp hc_t_81 hc_t_82 hc_t_90)
        have hc_t_92 : exactVal (envAt env3NegInf 0 tv kv) MNegInf Numerics.t_92 = exactVal (envAt envNegInf 0 tv kv) MNegInf Numerics.t_92 := (exactVal_congr_selp hc_t_78 hc_t_79 hc_t_91)
        have hc_t_93 : exactVal (envAt env3NegInf 0 tv kv) MNegInf Numerics.t_93 = exactVal (envAt envNegInf 0 tv kv) MNegInf Numerics.t_93 := (exactVal_congr_selp hc_t_72 (hro_congr 164 hc_t_34 hiter_c (fun _ _ => rfl)) hc_t_92)
        have hc_t_94 : exactVal (envAt env3NegInf 0 tv kv) MNegInf Numerics.t_94 = exactVal (envAt envNegInf 0 tv kv) MNegInf Numerics.t_94 := (exactVal_congr_selp hc_t_71 (hro_congr 150 hc_t_25 hiter_c (fun _ _ => rfl)) hc_t_93)
        have hc_t_95 : exactVal (envAt env3NegInf 0 tv kv) MNegInf Numerics.t_95 = exactVal (envAt envNegInf 0 tv kv) MNegInf Numerics.t_95 := (exactVal_congr_selp hc_t_70 (hro_congr 136 hc_t_16 hiter_c (fun _ _ => rfl)) hc_t_94)
        have hc_t_96 : exactVal (envAt env3NegInf 0 tv kv) MNegInf Numerics.t_96 = exactVal (envAt envNegInf 0 tv kv) MNegInf Numerics.t_96 := (exactVal_congr_selp hc_t_68 (hro_congr 122 hc_t_8 hiter_c (fun _ _ => rfl)) hc_t_95)
        exact hc_t_96

set_option maxHeartbeats 2000000 in
private theorem neginf_runs : Numerics.summary.ExactDefsRun envNegInf MNegInf := by
    refine ⟨?_, (by
      intro d hd tv kv is hlen
      simp only [Numerics.summary, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      rcases is with _ | ⟨i0, _ | _⟩
      · cases hlen
      · exact neginf_fd0_congr tv kv i0
      · cases hlen), ?_, (fun _ hd => by cases hd)⟩
    · intro d hd tv kv
      simp only [Numerics.summary, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact neginf_rd0_congr tv kv
      · -- rd_1: references global site 114 (in env1NegInf = envNegInf)
        exact neginf_rd_layer (fun v => match v with | .readAt g s pt _ _ => (g == 0 && s == 114 && pt == 0) | .carriedAt .. | .familyAt .. | .wgElemAt .. => false | _ => true)
          env1NegInf envNegInf Numerics.rd_1.body tv kv
          (fun v hv => by
            cases v with
            | readAt g s pt _ _ => simp only [Bool.and_eq_true, beq_iff_eq] at hv; rcases hv with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
            | carriedAt _ _ _ _ _ => cases hv
            | familyAt _ _ _ _ _ _ => cases hv
            | wgElemAt _ _ _ _ _ _ => cases hv
            | _ => simp only [envAt]; split_ifs <;> rfl)
          (fun g s pt _ _ hv => by simp only [Bool.and_eq_true, beq_iff_eq] at hv; rcases hv with ⟨⟨rfl, rfl⟩, rfl⟩; rfl)
          (fun _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ hv => by cases hv) (by decide)
      · -- rd_2 (global lse read): no call refs
        exact neginf_rd_layer (fun v => match v with | .readAt .. | .carriedAt .. | .familyAt .. | .wgElemAt .. => false | _ => true)
          baseEnvNegInf envNegInf Numerics.rd_2.body tv kv
          (fun v hv => by
            cases v with
            | readAt _ _ _ _ _ => cases hv
            | carriedAt _ _ _ _ _ => cases hv
            | familyAt _ _ _ _ _ _ => cases hv
            | wgElemAt _ _ _ _ _ _ => cases hv
            | _ => simp only [envAt]; split_ifs <;> rfl)
          (fun _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ hv => by cases hv) (by decide)
      · -- rd_3: references global site 133 (in env1NegInf = envNegInf)
        exact neginf_rd_layer (fun v => match v with | .readAt g s pt _ _ => (g == 0 && s == 133 && pt == 0) | .carriedAt .. | .familyAt .. | .wgElemAt .. => false | _ => true)
          env1NegInf envNegInf Numerics.rd_3.body tv kv
          (fun v hv => by
            cases v with
            | readAt g s pt _ _ => simp only [Bool.and_eq_true, beq_iff_eq] at hv; rcases hv with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
            | carriedAt _ _ _ _ _ => cases hv
            | familyAt _ _ _ _ _ _ => cases hv
            | wgElemAt _ _ _ _ _ _ => cases hv
            | _ => simp only [envAt]; split_ifs <;> rfl)
          (fun g s pt _ _ hv => by simp only [Bool.and_eq_true, beq_iff_eq] at hv; rcases hv with ⟨⟨rfl, rfl⟩, rfl⟩; rfl)
          (fun _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ hv => by cases hv) (by decide)
      · -- rd_4 (global lse read): no call refs
        exact neginf_rd_layer (fun v => match v with | .readAt .. | .carriedAt .. | .familyAt .. | .wgElemAt .. => false | _ => true)
          baseEnvNegInf envNegInf Numerics.rd_4.body tv kv
          (fun v hv => by
            cases v with
            | readAt _ _ _ _ _ => cases hv
            | carriedAt _ _ _ _ _ => cases hv
            | familyAt _ _ _ _ _ _ => cases hv
            | wgElemAt _ _ _ _ _ _ => cases hv
            | _ => simp only [envAt]; split_ifs <;> rfl)
          (fun _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ hv => by cases hv) (by decide)
      · -- rd_5: references global site 147 (in env1NegInf = envNegInf)
        exact neginf_rd_layer (fun v => match v with | .readAt g s pt _ _ => (g == 0 && s == 147 && pt == 0) | .carriedAt .. | .familyAt .. | .wgElemAt .. => false | _ => true)
          env1NegInf envNegInf Numerics.rd_5.body tv kv
          (fun v hv => by
            cases v with
            | readAt g s pt _ _ => simp only [Bool.and_eq_true, beq_iff_eq] at hv; rcases hv with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
            | carriedAt _ _ _ _ _ => cases hv
            | familyAt _ _ _ _ _ _ => cases hv
            | wgElemAt _ _ _ _ _ _ => cases hv
            | _ => simp only [envAt]; split_ifs <;> rfl)
          (fun g s pt _ _ hv => by simp only [Bool.and_eq_true, beq_iff_eq] at hv; rcases hv with ⟨⟨rfl, rfl⟩, rfl⟩; rfl)
          (fun _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ hv => by cases hv) (by decide)
      · -- rd_6 (global lse read): no call refs
        exact neginf_rd_layer (fun v => match v with | .readAt .. | .carriedAt .. | .familyAt .. | .wgElemAt .. => false | _ => true)
          baseEnvNegInf envNegInf Numerics.rd_6.body tv kv
          (fun v hv => by
            cases v with
            | readAt _ _ _ _ _ => cases hv
            | carriedAt _ _ _ _ _ => cases hv
            | familyAt _ _ _ _ _ _ => cases hv
            | wgElemAt _ _ _ _ _ _ => cases hv
            | _ => simp only [envAt]; split_ifs <;> rfl)
          (fun _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ hv => by cases hv) (by decide)
      · -- rd_7: references global site 161 (in env1NegInf = envNegInf)
        exact neginf_rd_layer (fun v => match v with | .readAt g s pt _ _ => (g == 0 && s == 161 && pt == 0) | .carriedAt .. | .familyAt .. | .wgElemAt .. => false | _ => true)
          env1NegInf envNegInf Numerics.rd_7.body tv kv
          (fun v hv => by
            cases v with
            | readAt g s pt _ _ => simp only [Bool.and_eq_true, beq_iff_eq] at hv; rcases hv with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
            | carriedAt _ _ _ _ _ => cases hv
            | familyAt _ _ _ _ _ _ => cases hv
            | wgElemAt _ _ _ _ _ _ => cases hv
            | _ => simp only [envAt]; split_ifs <;> rfl)
          (fun g s pt _ _ hv => by simp only [Bool.and_eq_true, beq_iff_eq] at hv; rcases hv with ⟨⟨rfl, rfl⟩, rfl⟩; rfl)
          (fun _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ hv => by cases hv) (by decide)
      · -- rd_8 (global lse read): no call refs
        exact neginf_rd_layer (fun v => match v with | .readAt .. | .carriedAt .. | .familyAt .. | .wgElemAt .. => false | _ => true)
          baseEnvNegInf envNegInf Numerics.rd_8.body tv kv
          (fun v hv => by
            cases v with
            | readAt _ _ _ _ _ => cases hv
            | carriedAt _ _ _ _ _ => cases hv
            | familyAt _ _ _ _ _ _ => cases hv
            | wgElemAt _ _ _ _ _ _ => cases hv
            | _ => simp only [envAt]; split_ifs <;> rfl)
          (fun _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ hv => by cases hv) (fun _ _ _ _ _ _ hv => by cases hv) (by decide)
      · -- rd_9 (scale read part 0): DAG-stepped via hoisted `LeafSpec`
        exact exactVal_congr_ex2_sub ((neginf_scale_congr tv kv).1 0 (by decide)) (neginf_scale_congr tv kv).2
      · -- rd_10 (scale read part 1): DAG-stepped via hoisted `LeafSpec`
        exact exactVal_congr_ex2_sub ((neginf_scale_congr tv kv).1 1 (by decide)) (neginf_scale_congr tv kv).2
      · -- rd_11 (scale read part 2): DAG-stepped via hoisted `LeafSpec`
        exact exactVal_congr_ex2_sub ((neginf_scale_congr tv kv).1 2 (by decide)) (neginf_scale_congr tv kv).2
      · -- rd_12 (scale read part 3): DAG-stepped via hoisted `LeafSpec`
        exact exactVal_congr_ex2_sub ((neginf_scale_congr tv kv).1 3 (by decide)) (neginf_scale_congr tv kv).2
    · intro f hf _ tv
      have hfold_step : ∀ (f' : FoldSummary) (r2 : Nat),
          f'.site = 540 → f'.reg = (3, r2) → f'.depth = 0 → f'.init = .const 0 →
          (∀ v, envNegInf (.carriedAt 540 3 r2 tv v) = if 0 ≤ v then foldVal_NegInf env4NegInf f' tv v.toNat else none) →
          (∀ k : ℕ,
            let envPrev : Var → Option (Val ℝ) := fun v =>
              match v with
              | .carriedAt s' c' i' tv' kv' =>
                if s' == f'.site && c' == f'.reg.1 && i' == f'.reg.2 && tv' == tv && kv' == (k : ℤ)
                then foldVal_NegInf env4NegInf f' tv k else env4NegInf v
              | _ => env4NegInf v
            exactVal (envAt envPrev 0 tv (k : ℤ)) MNegInf f'.update =
              exactVal (envAt envNegInf 0 tv (k : ℤ)) MNegInf f'.update) →
          envNegInf (.carriedAt f'.site f'.reg.1 f'.reg.2 tv 0) = exactVal (envAt envNegInf f'.depth tv 0) MNegInf f'.init ∧
          ∀ k : ℤ, 0 ≤ k →
            (∀ n, (f'.trips.bind fun c => c.evalVal (envAt envNegInf f'.depth tv k) MNegInf) = some (.int n) → k < n) →
            envNegInf (.carriedAt f'.site f'.reg.1 f'.reg.2 tv (k + 1)) =
              exactVal (envAt envNegInf f'.depth tv k) MNegInf f'.update := by
        intro f' r2 hs hr hd hi henv hupd_eq
        rw [hs, hr, hd, hi]
        refine ⟨by rw [henv 0]; simp only [le_refl, ↓reduceIte, Int.toNat_zero, foldVal_NegInf, hi, exactVal_const], fun k hk _ => ?_⟩
        have hkn : (k + 1).toNat = k.toNat + 1 := by omega
        have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
        have hnn1 : 0 ≤ k + 1 := by omega
        rw [henv (k + 1)]; simp only [hnn1, ↓reduceIte, hkn]
        dsimp only [foldVal_NegInf]
        rw [hupd_eq k.toNat, hk_eq]
      simp only [Numerics.summary, List.mem_cons, List.not_mem_nil, or_false] at hf
      have hupd_eq_gen : ∀ (f' : FoldSummary) (r2 : Nat) (k : ℕ),
          f'.site = 540 → f'.reg = (3, r2) → f'.depth = 0 →
          (∀ kv', envNegInf (.carriedAt 540 3 r2 tv kv') = if 0 ≤ kv' then foldVal_NegInf env4NegInf f' tv kv'.toNat else none) →
          f'.update.readExp = .app3 (.ffma fMod .f32) (.app2 (.readOf 0 549 0) (.var .tid) (.var (.iter 0)))
            (match f'.update with | .app3 _ _ vT _ => vT | _ => .unknown)
            (.app2 (.carried 540 3 r2) (.var .tid) (.var (.iter 0))) →
          (let vT := match f'.update with | .app3 _ _ vT _ => vT | _ => .unknown
           hasCallTerm vT = false ∧ noMathOps vT = true) →
          exactVal (envAt (fun v => match v with
            | .carriedAt s' c' i' tv' kv' =>
              if s' == f'.site && c' == f'.reg.1 && i' == f'.reg.2 && tv' == tv && kv' == (k : ℤ)
              then foldVal_NegInf env4NegInf f' tv k else env4NegInf v
            | _ => env4NegInf v) 0 tv (k : ℤ)) MNegInf f'.update =
          exactVal (envAt envNegInf 0 tv (k : ℤ)) MNegInf f'.update := by
        intro f' r2 k hs hr hd henv hre ⟨hvT_nc, hvT_nm⟩
        set eP : Var → Option (Val ℝ) := fun v => match v with
          | .carriedAt s' c' i' tv' kv' =>
            if s' == f'.site && c' == f'.reg.1 && i' == f'.reg.2 && tv' == tv && kv' == (k : ℤ)
            then foldVal_NegInf env4NegInf f' tv k else env4NegInf v
          | _ => env4NegInf v
        unfold exactVal; rw [hre]
        have h1 : (SymTerm.app2 (.readOf 0 549 0) (.var .tid) (.var (.iter 0))).evalVal (envAt eP 0 tv (k : ℤ)) MNegInf =
            (SymTerm.app2 (.readOf 0 549 0) (.var .tid) (.var (.iter 0))).evalVal (envAt envNegInf 0 tv (k : ℤ)) MNegInf := by
          simp only [SymTerm.evalVal, envAt, ↓reduceIte, reduceCtorEq, Option.bind_some]; rfl
        have h2 : (match f'.update with | .app3 _ _ vT _ => vT | _ => .unknown).evalVal (envAt eP 0 tv (k : ℤ)) MNegInf =
            (match f'.update with | .app3 _ _ vT _ => vT | _ => .unknown).evalVal (envAt envNegInf 0 tv (k : ℤ)) MNegInf := by
          refine EnvCtaAgree.evalVal_eq ?_ hvT_nc
          intro v hv _; simp only [envAt]
          split_ifs
          · rfl
          · rfl
          · cases v <;> first | rfl | cases hv
        have h3 : (SymTerm.app2 (.carried 540 3 r2) (.var .tid) (.var (.iter 0))).evalVal (envAt eP 0 tv (k : ℤ)) MNegInf =
            (SymTerm.app2 (.carried 540 3 r2) (.var .tid) (.var (.iter 0))).evalVal (envAt envNegInf 0 tv (k : ℤ)) MNegInf := by
          simp only [SymTerm.evalVal, envAt, ↓reduceIte, reduceCtorEq, Option.bind_some]
          change eP (.carriedAt 540 3 r2 tv (k : ℤ)) = envNegInf (.carriedAt 540 3 r2 tv (k : ℤ))
          rw [henv (k : ℤ)]; simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
          simp only [eP, hs, hr, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        change (do let a ← (SymTerm.app2 (.readOf 0 549 0) (.var .tid) (.var (.iter 0))).evalVal (envAt eP 0 tv (k : ℤ)) MNegInf
                   let b ← (match f'.update with | .app3 _ _ vT _ => vT | _ => .unknown).evalVal (envAt eP 0 tv (k : ℤ)) MNegInf
                   let c ← (SymTerm.app2 (.carried 540 3 r2) (.var .tid) (.var (.iter 0))).evalVal (envAt eP 0 tv (k : ℤ)) MNegInf
                   (Fn3.ffma fMod .f32).evalVal a b c) =
               (do let a ← (SymTerm.app2 (.readOf 0 549 0) (.var .tid) (.var (.iter 0))).evalVal (envAt envNegInf 0 tv (k : ℤ)) MNegInf
                   let b ← (match f'.update with | .app3 _ _ vT _ => vT | _ => .unknown).evalVal (envAt envNegInf 0 tv (k : ℤ)) MNegInf
                   let c ← (SymTerm.app2 (.carried 540 3 r2) (.var .tid) (.var (.iter 0))).evalVal (envAt envNegInf 0 tv (k : ℤ)) MNegInf
                   (Fn3.ffma fMod .f32).evalVal a b c)
        rw [h1, h2, h3]
      rcases hf with rfl | rfl | rfl | rfl
      · exact hfold_step Numerics.fold_0 144 rfl rfl rfl rfl (fun _ => rfl) (fun k => hupd_eq_gen Numerics.fold_0 144 k rfl rfl rfl (fun _ => rfl) (symEq_eq (by decide)) (by decide))
      · exact hfold_step Numerics.fold_1 145 rfl rfl rfl rfl (fun _ => rfl) (fun k => hupd_eq_gen Numerics.fold_1 145 k rfl rfl rfl (fun _ => rfl) (symEq_eq (by decide)) (by decide))
      · exact hfold_step Numerics.fold_2 142 rfl rfl rfl rfl (fun _ => rfl) (fun k => hupd_eq_gen Numerics.fold_2 142 k rfl rfl rfl (fun _ => rfl) (symEq_eq (by decide)) (by decide))
      · exact hfold_step Numerics.fold_3 143 rfl rfl rfl rfl (fun _ => rfl) (fun k => hupd_eq_gen Numerics.fold_3 143 k rfl rfl rfl (fun _ => rfl) (symEq_eq (by decide)) (by decide))

set_option maxHeartbeats 2000000 in
/-- Formal disproof of unconditional `AllFinalValuesUnder` under `Structural.SafeCombineAll` alone
(over `ℝ`): when all splits of a query row have `softmax_lseaccum = -∞` (`B = 1, H = 1, Lq = 4,
Nsplit = 2`), thread `0` in CTA `⟨0, 0, 0⟩` writes `0x7f800000` (`+∞`) to `output.softmax_lse`,
contradicting `Tensor.logsumexp` which specifies `-∞`. -/
theorem not_lse_final_values_all_neginf :
    ¬ AllFinalValuesUnder (memSpec (𝕜 := ℝ)) Structural.summary Numerics.summary Structural.SafeCombineAll := by
  intro hAFV
  have hbase : EnvBaseAgree baseEnvNegInf envNegInf := by
    intro v hv; cases v <;> first | rfl | cases hv
  have hruns : Numerics.summary.ExactDefsRun envNegInf MNegInf := neginf_runs
  have hgrid : InGrid LNegInf Structural.summary.ntid ⟨0, 0, 0⟩ 0 := ⟨by decide, by decide, by decide, by decide⟩
  have hcuts : Structural.summary.CutValSatisfies LNegInf MNegInf zeroCutVal := by
    intro c hc; cases hc
  have cf := extract_coreFacts safeCombineAll_LNegInf launchFits_LNegInf pre_NegInf (by decide)
  have hguard0 : HoldsIn (cutIterEnv zeroCutVal LNegInf ⟨0, 0, 0⟩ 0 none 0) MNegInf (Structural.summary.writes[0]'(by decide)).guard := by
    have heq : (Structural.summary.writes[0]'(by decide)).guard = .app2 (.pbin .and) Numerics.t_382 Numerics.t_383 := symEq_eq (by decide)
    rw [heq]
    set envW := cutIterEnv zeroCutVal LNegInf ⟨0, 0, 0⟩ 0 none 0
    have ht71 : exactVal envW MNegInf Numerics.t_382 = some (.int 1) := by
      refine exactVal_of_evalPureIntOver (env := envW) (vval := fun v => if v == .tid then some 0 else none) (over := fun _ => none)
        (fun v z hv => by split_ifs at hv with h; cases hv; rw [beq_iff_eq.mp h]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv])
        (fun _ _ h => by cases h) (by decide)
    have hcta := eval_cta_ints (M₀ := MNegInf) (cuts := zeroCutVal) (t := 0) (env := envW) cf (by decide) (fun _ _ _ _ _ _ => rfl)
    have hg_ex : exactVal envW MNegInf (.app2 (.pbin .and) Numerics.t_382 Numerics.t_383) = some (.int 1) :=
      exactVal_app2_int rfl ht71 hcta.2.2.2.2.2.2.1 rfl
    rwa [exactVal, readExp_of_noMathOps (by decide)] at hg_ex
  have hidx0 : (Structural.summary.writes[0]'(by decide)).elem.indicesAt (cutIterEnv zeroCutVal LNegInf ⟨0, 0, 0⟩ 0 none 0) MNegInf = some [0, 0, 0] := by
    set envW := cutIterEnv zeroCutVal LNegInf ⟨0, 0, 0⟩ 0 none 0
    obtain ⟨r96, _, _, _, _, _, _, _, r176, r180, _, _, _, r464, r465⟩ := paramNegInf_rd
    let vAll : Var → Option ℤ := fun v => match v with
      | .tid => some 0 | .sreg .ctaidX => some 0 | .param 96 .w32 => some 1
      | .param 176 .w32 => some 1 | .param 180 .w32 => some 4
      | .param 464 .w8 => some 0 | .param 465 .w8 => some 0 | _ => none
    have hv_all : ∀ v z, vAll v = some z → envW v = some (.int z) := by
      intro v z hv; dsimp only [vAll] at hv; split at hv <;> cases hv <;>
        simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, Launch.sreg,
          cf.hload_96, cf.hload_176, cf.hload_180, cf.hload_464, cf.hload_465, szNegInf]
    have he0 := evalInt_of_exactVal_noMath (t := (Structural.summary.writes[0]'(by decide)).elem.indices[0]'(by decide)) (by decide)
      (exactVal_of_evalPureIntOver (env := envW) (M₀ := MNegInf) hv_all (fun _ _ h => by cases h)
        (by decide : evalPureIntOver vAll (fun _ => none) ((Structural.summary.writes[0]'(by decide)).elem.indices[0]'(by decide)) = some 0))
    have he1 := evalInt_of_exactVal_noMath (t := (Structural.summary.writes[0]'(by decide)).elem.indices[1]'(by decide)) (by decide)
      (exactVal_of_evalPureIntOver (env := envW) (M₀ := MNegInf) hv_all (fun _ _ h => by cases h)
        (by decide : evalPureIntOver vAll (fun _ => none) ((Structural.summary.writes[0]'(by decide)).elem.indices[1]'(by decide)) = some 0))
    have he2 := evalInt_of_exactVal_noMath (t := (Structural.summary.writes[0]'(by decide)).elem.indices[2]'(by decide)) (by decide)
      (exactVal_of_evalPureIntOver (env := envW) (M₀ := MNegInf) hv_all (fun _ _ h => by cases h)
        (by decide : evalPureIntOver vAll (fun _ => none) ((Structural.summary.writes[0]'(by decide)).elem.indices[2]'(by decide)) = some 0))
    have hlst : (Structural.summary.writes[0]'(by decide)).elem.indices =
        [(Structural.summary.writes[0]'(by decide)).elem.indices[0]'(by decide),
         (Structural.summary.writes[0]'(by decide)).elem.indices[1]'(by decide),
         (Structural.summary.writes[0]'(by decide)).elem.indices[2]'(by decide)] := rfl
    change List.mapM (evalInt envW MNegInf) (Structural.summary.writes[0]'(by decide)).elem.indices = some [0, 0, 0]
    rw [hlst, List.mapM_cons, he0, List.mapM_cons, he1, List.mapM_cons, he2]; rfl
  obtain ⟨v, hv, hcheck⟩ := hAFV.write_values 0 (by decide) LNegInf MNegInf szNegInf sNegInf iNegInf zeroCutVal envNegInf
    safeCombineAll_LNegInf launchFits_LNegInf memIntFits_MNegInf cellsDisjoint_MNegInf
    memSpec_pre_NegInf pre_NegInf hcuts ⟨0, 0, 0⟩ 0 0 hgrid rfl hguard0 hbase hruns
    _ rfl _ (by dsimp [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec]; rfl) [0, 0, 0] hidx0
  have ht_lse_top := (eval_lse_and_scale (tv := 0) (kv := 0) cf safeCombineAll_LNegInf launchFits_LNegInf
    memIntFits_MNegInf memSpec_pre_NegInf pre_NegInf hcuts (by decide) (by decide) (by decide) (by decide) hbase hruns).1
  have hkeep_empty : ¬ (Finset.univ.filter (fun j : Fin szNegInf.Nsplit => iNegInf.softmax_lseaccum j ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ ⊥)).Nonempty := by
    rintro ⟨j, hj⟩; simp [iNegInf] at hj
  simp only [hkeep_empty, ↓reduceIte] at ht_lse_top
  have henv_eq : envAt envNegInf 0 ((0 : ℕ) : ℤ) 0 = envNegInf := by
    funext w; simp only [envAt]
    by_cases h1 : w = .tid
    · subst h1; rw [hbase .tid rfl]; simp [baseEnvNegInf, writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : w = .iter 0
      · subst h2; rw [hbase (.iter 0) rfl]; simp [baseEnvNegInf, writeBaseEnv, envAt]
      · simp [h2]
  rw [henv_eq] at ht_lse_top
  change exactVal envNegInf MNegInf Numerics.t_313 = some v at hv
  rw [ht_lse_top, Option.some.injEq] at hv; subst hv
  let e0 : (Shape.dim 1 fun _ => Shape.dim 1 fun _ => Shape.dim 4 fun _ => Shape.scalar).Index :=
    ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ()⟩
  obtain ⟨u, hu, hsame_fn⟩ := hcheck 0 (by decide) e0 rfl
  change valElementOf 1 0 _ = some u at hu
  simp only [valElementOf_span1, Option.some.injEq] at hu; subst hu
  obtain ⟨r96, _, _, _, _, _, r160, _, r176, r180, _, _, _, r464, r465⟩ := paramNegInf_rd
  have i96 := (intAt?_of_rd_int r96).2; have i160 := (intAt?_of_rd_int r160).2
  have i176 := (intAt?_of_rd_int r176).2; have i180 := (intAt?_of_rd_int r180).2
  have i464 := (intAt?_of_rd_int r464).2; have i465 := (intAt?_of_rd_int r465).2
  have hsame := hsame_fn _ rfl 65536 (.float .fp32) (by
    dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec,
      Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, e0]
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LNegInf,
      signedBits, i160, i465, i464, i176, i96, i180])
  dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
    Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, e0,
    Tensor.logsumexp, Tensor.Rows.reduceRows, Tensor.LogSumExp.lse, Tensor.memo, Tensor.memoBox, Tensor.Memo.get] at hsame
  simp only [decodeVal, FP.ofVal_fp32_posinf, Option.map_some, cast_eq,
    Spec.Lowering.srcValue_extendedReal, SrcValue.Same] at hsame
  split_ifs at hsame with hcond
  · obtain ⟨j, hj⟩ := hcond; simp [iNegInf] at hj
  · simp at hsame

end Helpers

#print axioms o_final_values
#print axioms final_values
#print axioms not_lse_final_values_all_neginf

end FA_2.flash_fwd_splitkv_combine_kernel.f85840f010.Functional
