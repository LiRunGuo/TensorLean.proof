import FA2.flash_fwd_splitkv_combine_kernel.sm100_5917d5459a.Internal.Functional.Summary
import Reconstruct.FinalValue

/-!
# Standalone, Decoupled, Release-Clean Functional Correctness Proof (`FinalValues`) for
`flash_fwd_splitkv_combine_kernel` (sm100, `sm100_5917d5459a`, `Log_max_splits = 5`, `M = 32`)

Pure `ProofCore`-only (zero `Structural/`, zero `Numerics/`, zero `Check`, zero `ErrorBound`,
zero SMT, zero `sorryAx`, zero `native_decide`) functional correctness proof over `ℝ`:
1. `o_final_values`: exact value correctness of `output.o` (`w_2`, `w_3`) unconditionally under
   `SafeCombineAll` (for ALL `1 < Nsplit ≤ 32`, including all-`-∞` rows where `scale = 0`).
2. `final_values`: full `summary.AllFinalValuesUnder (memSpec (𝕜 := ℝ)) SafeCombineFinalValues`
   (`output.o` and `output.softmax_lse`, all 4 global writes `w_0..w_3`).
-/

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
open _ZN5flash32flash_fwd_splitkv_combine_kernelI23Flash_fwd_kernel_traitsILi128ELi64ELi128ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi4ES3_EELi4ELi5ELb1EEEvNS_16Flash_fwd_paramsE
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template
  (flash_fwd_splitkv_combine_kernel_spec flash_fwd_splitkv_combine_kernel_In flash_fwd_splitkv_combine_kernel_Out)

namespace FA_2.flash_fwd_splitkv_combine_kernel.sm100_5917d5459a.Functional

/-- Domain avoiding upstream Issue #3190 (`softmax_lse` tail OOB write when `(B * H * Lq) % 4 ≠ 0`)
and Issue #3096 (32-bit signed `shl.b32 cid.x, 2` / `b * h * seqlen_q` overflow), on standard
non-varlen split-KV launches (`unpadded_lse = 0, seqlenq_ngroups_swapped = 0`). -/
def SafeCombineWrites (L : Launch ℝ) (sz : Sizes) : Prop :=
  paramInt L 464 .w8 = 0 ∧
  paramInt L 465 .w8 = 0 ∧
  ((sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ)) % 4 = 0 ∧
  (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) < 2 ^ 31

/-- Full combine safe domain (`SafeCombineWrites` together with `B ≤ 1 ∧ H ≤ 1` and absence of
32-bit signed `oaccum` split-stride overflow `B * H * Lq * 128 < 2 ^ 31`). Holds for all
`1 < Nsplit ≤ 32`. -/
def SafeCombineAll (L : Launch ℝ) (_M₀ : Mem ℝ) (sz : Sizes) : Prop :=
  SafeCombineWrites L sz ∧ sz.B ≤ 1 ∧ sz.H ≤ 1 ∧
  (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) * 128 < 2 ^ 31

/-- Functional safe domain (`SafeCombineAll` plus non-all-`-∞` rows in `M₀` so `output.softmax_lse`
matches `Tensor.logsumexp`). -/
def SafeCombineFinalValues (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) : Prop :=
  SafeCombineAll L M₀ sz ∧
  ∀ (r : Nat), r < sz.Lq →
    ∃ (s : Nat), s < sz.Nsplit ∧ ∃ (v : Val ℝ) (x : ℝ),
      MemRead.load M₀ (paramInt L 168 .w64 + ((s * sz.Lq + r : Nat) : ℤ) * 4).toNat .w32 = some v ∧
      FP.ofVal .fp32 v = some (x : ExtReal ℝ)

private def asNumerics : KernelNumericsSummary :=
  { ntid := summary.ntid, inputViews := [], inputRanges := [], floatParams := [],
    intParams := [], sregRanges := [],
    readDefs := summary.readDefs, familyDefs := summary.familyDefs,
    wgDefs := summary.wgDefs, folds := summary.folds, writes := [] }

private theorem exactDefsRun_asNumerics {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    (h : summary.ExactDefsRun env M₀) : asNumerics.ExactDefsRun env M₀ := by
  refine ⟨h.1, h.2.1, fun f hf hth t => ?_, h.2.2.2⟩
  have hd : f.depth = 0 := by
    have hall : (summary.folds.all fun f => f.depth == 0) = true := rfl
    exact beq_iff_eq.mp (List.all_eq_true.mp hall f hf)
  have hf' := h.2.2.1 f hf hth t
  rw [hd] at hf' ⊢
  exact hf'

section Helpers

private abbrev fMod : FMods := { rnd := none, ftz := true, sat := false, approx := false, full := false }
private abbrev exMod : FMods := { rnd := none, ftz := true, sat := false, approx := true, full := false }

private theorem envAtIndices_singleton (env : Var → Option (Val ℝ)) (d : Nat) (tv kv : ℤ) (v0 : Var) (z0 : ℤ) :
    envAtIndices env d tv kv [v0] [z0] = fun v => if v == v0 then some (.int z0) else envAt env d tv kv v := by
  funext v; dsimp only [envAtIndices, List.zip_cons_cons, List.zip_nil_right, List.lookup]; cases h : (v == v0) <;> simp [h]

private theorem envGlobalAgree_envAtIndices_partIndex (env : Var → Option (Val ℝ)) (d : Nat) (tv kv : ℤ) (site idx : Nat) (z0 : ℤ) :
    EnvGlobalAgree env (envAtIndices env d tv kv [Var.partIndex site idx] [z0]) := by
  intro v hv; rw [envAtIndices_singleton]
  cases v <;> simp [isLocalVar, envAt] at hv ⊢

/-! ## 1. Pure Structural, Integer, Bitwise, `MaxOk` / `SumOk`, & Fold Combinators -/

private abbrev toExt (x : WithBot ℝ) : ExtReal ℝ := WithBot.map (fun y : ℝ => (y : WithTop ℝ)) x
private theorem toExt_bot : toExt ⊥ = (⊥ : ExtReal ℝ) := rfl
private theorem toExt_coe (x : ℝ) : toExt (x : WithBot ℝ) = (x : ExtReal ℝ) := rfl

private theorem congrArg2 {α β γ : Sort _} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ := by subst ha; subst hb; rfl

private def symEq : SymTerm → SymTerm → Bool
  | .const a, .const b => a == b
  | .var a, .var b => a == b
  | .app1 f1 a1, .app1 f2 a2 => f1 == f2 && symEq a1 a2
  | .app2 f1 a1 b1, .app2 f2 a2 b2 => f1 == f2 && symEq a1 a2 && symEq b1 b2
  | .app3 f1 a1 b1 c1, .app3 f2 a2 b2 c2 => f1 == f2 && symEq a1 a2 && symEq b1 b2 && symEq c1 c2
  | .unknown, .unknown => true
  | _, _ => false

private theorem symEq_eq : ∀ {a b : SymTerm}, symEq a b = true → a = b
  | .const _, .const _, h => by simp [symEq] at h; rw [h]
  | .var _, .var _, h => by simp [symEq] at h; rw [h]
  | .app1 .., .app1 .., h => by simp only [symEq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, symEq_eq h.2]
  | .app2 .., .app2 .., h => by simp only [symEq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, symEq_eq h.1.2, symEq_eq h.2]
  | .app3 .., .app3 .., h => by simp only [symEq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1.1, symEq_eq h.1.1.2, symEq_eq h.1.2, symEq_eq h.2]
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

private theorem exactVal_madLo_s32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b c : SymTerm} {x y z : ℤ}
    (ha : exactVal env M₀ a = some (.int x)) (hb : exactVal env M₀ b = some (.int y))
    (hc : exactVal env M₀ c = some (.int z))
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31)
    (hz0 : 0 ≤ z) (hz1 : z < 2 ^ 31) (hr : x * y + z < 2 ^ 32) :
    exactVal env M₀ (.app3 (.madLo { basic := .s, width := .w32 }) a b c) = some (.int (x * y + z)) := by
  unfold exactVal at ha hb hc ⊢
  rw [readExp_of_readsMath_false rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, hb, hc, Option.bind_some,
    Fn3.evalVal_int (f := .madLo { basic := .s, width := .w32 }) (𝕜 := ℝ) rfl, Fn3.eval, ITy.read, Width.bits, ↓reduceIte, Option.map_some]
  congr 2; exact Int.emod_eq_of_lt (by nlinarith) hr

private theorem evalInt_of_exactVal_noMath {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {t : SymTerm} {z : ℤ} (hnm : noMathOps t = true) (h : exactVal env M₀ t = some (.int z)) :
    evalInt env M₀ t = some z := by
  unfold exactVal at h; rw [readExp_of_noMathOps hnm] at h; simp [evalInt, h]

private theorem exactVal_cvt_w32_to_w64 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a : SymTerm} {x : ℤ} {srcS dstS : Bool}
    (ha : exactVal env M₀ a = some (.int x)) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    exactVal env M₀ (.app1 (.cvt srcS .w32 dstS .w64 .w64) a) = some (.int x) := by
  refine exactVal_app1_int rfl ha ?_
  dsimp only [Fn1.eval]
  have h32 : x % 2 ^ Width.w32.bits = x := by simp [Width.bits]; omega
  have h64 : x % 2 ^ Width.w64.bits = x := by simp [Width.bits]; omega
  have hts : toSigned .w32 x = x := toSigned_of_lt (by simp [Width.bits]; omega)
  cases srcS <;> cases dstS <;> simp only [↓reduceIte, h32, hts, h64, ne_eq, not_true_eq_false, and_false, Bool.false_eq_true, false_and]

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

private theorem exactVal_setp_u32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {c : Cmp}
    {a b : SymTerm} {x y : ℤ}
    (ha : exactVal env M₀ a = some (.int x)) (hb : exactVal env M₀ b = some (.int y)) :
    exactVal env M₀ (.app2 (.setp c { basic := .u, width := .w32 }) a b) =
      some (.int (if c.eval x y then 1 else 0)) := by
  refine exactVal_app2_int rfl ha hb ?_
  simp only [Fn2.eval, ITy.read, reduceCtorEq, ↓reduceIte, Option.some.injEq]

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

private theorem exactVal_setp_s64_01 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b : SymTerm}
    (ha : ∃ x, exactVal env M₀ a = some (.int x) ∧ 0 ≤ x ∧ x < 2 ^ 63)
    (hb : ∃ y, exactVal env M₀ b = some (.int y) ∧ 0 ≤ y ∧ y < 2 ^ 63) :
    ∃ z, exactVal env M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) a b) = some (.int z) ∧ (z = 0 ∨ z = 1) := by
  obtain ⟨x, hx, hx0, hx1⟩ := ha; obtain ⟨y, hy, hy0, hy1⟩ := hb
  exact ⟨_, exactVal_setp_s64 hx hy hx0 hx1 hy0 hy1, by split_ifs <;> simp⟩

private theorem exactVal_pnot_zero {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a : SymTerm}
    (ha : exactVal env M₀ a = some (.int 0)) : exactVal env M₀ (.app1 .pnot a) = some (.int 1) :=
  exactVal_app1_int rfl ha rfl

private theorem exactVal_pnot_one {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a : SymTerm}
    (ha : exactVal env M₀ a = some (.int 1)) : exactVal env M₀ (.app1 .pnot a) = some (.int 0) :=
  exactVal_app1_int rfl ha rfl

private theorem exactVal_pnot_01 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a : SymTerm}
    (ha : ∃ z, exactVal env M₀ a = some (.int z) ∧ (z = 0 ∨ z = 1)) :
    ∃ z, exactVal env M₀ (.app1 .pnot a) = some (.int z) ∧ (z = 0 ∨ z = 1) := by
  obtain ⟨z, hz, rfl | rfl⟩ := ha
  · exact ⟨1, exactVal_pnot_zero hz, Or.inr rfl⟩
  · exact ⟨0, exactVal_pnot_one hz, Or.inl rfl⟩

private theorem exactVal_pbin_and_11 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm}
    (ha : exactVal env M₀ a = some (.int 1)) (hb : exactVal env M₀ b = some (.int 1)) :
    exactVal env M₀ (.app2 (.pbin .and) a b) = some (.int 1) :=
  exactVal_app2_int rfl ha hb rfl

private theorem exactVal_pbin_and_0l {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm}
    (ha : exactVal env M₀ a = some (.int 0))
    (hb : ∃ z, exactVal env M₀ b = some (.int z) ∧ (z = 0 ∨ z = 1)) :
    exactVal env M₀ (.app2 (.pbin .and) a b) = some (.int 0) := by
  obtain ⟨z, hz, rfl | rfl⟩ := hb <;> exact exactVal_app2_int rfl ha hz rfl

private theorem exactVal_pbin_and_0r {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm}
    (ha : ∃ z, exactVal env M₀ a = some (.int z) ∧ (z = 0 ∨ z = 1))
    (hb : exactVal env M₀ b = some (.int 0)) :
    exactVal env M₀ (.app2 (.pbin .and) a b) = some (.int 0) := by
  obtain ⟨z, hz, rfl | rfl⟩ := ha <;> exact exactVal_app2_int rfl hz hb rfl

private theorem exactVal_pbin_and_01 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm}
    (ha : ∃ z, exactVal env M₀ a = some (.int z) ∧ (z = 0 ∨ z = 1))
    (hb : ∃ z, exactVal env M₀ b = some (.int z) ∧ (z = 0 ∨ z = 1)) :
    ∃ z, exactVal env M₀ (.app2 (.pbin .and) a b) = some (.int z) ∧ (z = 0 ∨ z = 1) := by
  obtain ⟨x, hx, rfl | rfl⟩ := ha <;> obtain ⟨y, hy, rfl | rfl⟩ := hb
  · exact ⟨0, exactVal_app2_int rfl hx hy rfl, Or.inl rfl⟩
  · exact ⟨0, exactVal_app2_int rfl hx hy rfl, Or.inl rfl⟩
  · exact ⟨0, exactVal_app2_int rfl hx hy rfl, Or.inl rfl⟩
  · exact ⟨1, exactVal_app2_int rfl hx hy rfl, Or.inr rfl⟩

private theorem exactVal_pbin_or_00 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm}
    (ha : exactVal env M₀ a = some (.int 0)) (hb : exactVal env M₀ b = some (.int 0)) :
    exactVal env M₀ (.app2 (.pbin .or) a b) = some (.int 0) :=
  exactVal_app2_int rfl ha hb rfl

private theorem exactVal_pbin_or_1l {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm}
    (ha : exactVal env M₀ a = some (.int 1))
    (hb : ∃ z, exactVal env M₀ b = some (.int z) ∧ (z = 0 ∨ z = 1)) :
    exactVal env M₀ (.app2 (.pbin .or) a b) = some (.int 1) := by
  obtain ⟨z, hz, rfl | rfl⟩ := hb <;> exact exactVal_app2_int rfl ha hz rfl

private theorem exactVal_pbin_or_1r {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm}
    (ha : ∃ z, exactVal env M₀ a = some (.int z) ∧ (z = 0 ∨ z = 1))
    (hb : exactVal env M₀ b = some (.int 1)) :
    exactVal env M₀ (.app2 (.pbin .or) a b) = some (.int 1) := by
  obtain ⟨z, hz, rfl | rfl⟩ := ha <;> exact exactVal_app2_int rfl hz hb rfl

private theorem exactVal_pbin_or_01 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm}
    (ha : ∃ z, exactVal env M₀ a = some (.int z) ∧ (z = 0 ∨ z = 1))
    (hb : ∃ z, exactVal env M₀ b = some (.int z) ∧ (z = 0 ∨ z = 1)) :
    ∃ z, exactVal env M₀ (.app2 (.pbin .or) a b) = some (.int z) ∧ (z = 0 ∨ z = 1) := by
  obtain ⟨x, hx, rfl | rfl⟩ := ha <;> obtain ⟨y, hy, rfl | rfl⟩ := hb
  · exact ⟨0, exactVal_app2_int rfl hx hy rfl, Or.inl rfl⟩
  · exact ⟨1, exactVal_app2_int rfl hx hy rfl, Or.inr rfl⟩
  · exact ⟨1, exactVal_app2_int rfl hx hy rfl, Or.inr rfl⟩
  · exact ⟨1, exactVal_app2_int rfl hx hy rfl, Or.inr rfl⟩

private theorem exactVal_sc_hit_one {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {g c l r : SymTerm}
    (hg : exactVal env M₀ g = some (.int 0)) (hc : exactVal env M₀ c = some (.int 0))
    (hl : exactVal env M₀ l = some (.int 1)) (hr : exactVal env M₀ r = some (.int 1)) :
    exactVal env M₀ (.app2 (.pbin .and) (.app2 (.pbin .and) (.app1 .pnot (.app2 (.pbin .or) g c)) l) r) =
      some (.int 1) :=
  exactVal_pbin_and_11 (exactVal_pbin_and_11 (exactVal_pnot_zero (exactVal_pbin_or_00 hg hc)) hl) hr

private theorem exactVal_sc_hit_zero {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {g c l r : SymTerm} {vg vl vr : ℤ}
    (hg : exactVal env M₀ g = some (.int vg))
    (hc : ∃ vc, exactVal env M₀ c = some (.int vc) ∧ (vc = 0 ∨ vc = 1))
    (hl : exactVal env M₀ l = some (.int vl)) (hr : exactVal env M₀ r = some (.int vr))
    (hg01 : vg = 0 ∨ vg = 1) (hl01 : vl = 0 ∨ vl = 1) (hr01 : vr = 0 ∨ vr = 1)
    (hfail : vg = 1 ∨ vl = 0 ∨ vr = 0) :
    exactVal env M₀ (.app2 (.pbin .and) (.app2 (.pbin .and) (.app1 .pnot (.app2 (.pbin .or) g c)) l) r) =
      some (.int 0) := by
  have hor := exactVal_pbin_or_01 ⟨vg, hg, hg01⟩ hc
  have hnot := exactVal_pnot_01 hor
  have ha1 := exactVal_pbin_and_01 hnot ⟨vl, hl, hl01⟩
  rcases hfail with rfl | rfl | rfl
  · exact exactVal_pbin_and_0l (exactVal_pbin_and_0l (exactVal_pnot_one (exactVal_pbin_or_1l hg hc)) ⟨vl, hl, hl01⟩) ⟨vr, hr, hr01⟩
  · exact exactVal_pbin_and_0l (exactVal_pbin_and_0r hnot hl) ⟨vr, hr, hr01⟩
  · exact exactVal_pbin_and_0r ha1 hr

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

private theorem exactVal_add_w64_mod {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : exactVal env M₀ a = some (.int x)) (hb : exactVal env M₀ b = some (.int y))
    (h0 : 0 ≤ x + y) (h64 : x + y < 2 ^ 64) :
    exactVal env M₀ (.app2 (.ibin .add { basic := bas, width := .w64 }) a b) = some (.int (x + y)) := by
  refine exactVal_app2_int rfl ha hb ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]
  have hmod : ∀ u : ℤ, toSigned .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
    intro u; unfold toSigned; split_ifs
    · rw [show u - 2 ^ Width.w64.bits = u + (-1) * 2 ^ 64 by simp [Width.bits]; ring, Int.add_mul_emod_self_right]
    · rfl
  cases bas <;> simp only [reduceCtorEq, ↓reduceIte, Width.bits, Option.some.injEq] <;>
    (try rw [Int.add_emod, hmod, hmod, ← Int.add_emod]) <;>
    exact Int.emod_eq_of_lt h0 h64

private theorem exactVal_shl_w32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {bas : Basic} {a : SymTerm} {x k : ℤ}
    (ha : exactVal env M₀ a = some (.int x)) (hx0 : 0 ≤ x) (hk0 : 0 ≤ k) (hk1 : k < 32)
    (hprod : x * 2 ^ k.toNat < 2 ^ 32) :
    exactVal env M₀ (.app2 (.shl { basic := bas, width := .w32 }) a (.const k)) = some (.int (x * 2 ^ k.toNat)) := by
  refine exactVal_app2_int rfl ha (exactVal_const _ _ _) ?_
  simp only [Fn2.eval, Width.bits, show ¬ (k < 0) by omega, show k < 32 by omega, Option.some.injEq]
  rw [show min k.toNat 32 = k.toNat by omega, Int.emod_eq_of_lt (by positivity) hprod]

private theorem exactVal_shl_w64 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {bas : Basic} {a : SymTerm} {x k : ℤ}
    (ha : exactVal env M₀ a = some (.int x)) (hx0 : 0 ≤ x) (hk0 : 0 ≤ k) (hk1 : k < 64)
    (hprod : x * 2 ^ k.toNat < 2 ^ 64) :
    exactVal env M₀ (.app2 (.shl { basic := bas, width := .w64 }) a (.const k)) = some (.int (x * 2 ^ k.toNat)) := by
  refine exactVal_app2_int rfl ha (exactVal_const _ _ _) ?_
  simp only [Fn2.eval, Width.bits, show ¬ (k < 0) by omega, show k < 64 by omega, Option.some.injEq]
  rw [show min k.toNat 64 = k.toNat by omega, Int.emod_eq_of_lt (by positivity) hprod]

private theorem exactVal_and_b32_c {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a : SymTerm} {x m : Nat}
    (ha : exactVal env M₀ a = some (.int x)) (hx : x < 2 ^ 32) (hm : m < 2 ^ 32) :
    exactVal env M₀ (.app2 (.ibin .and { basic := .b, width := .w32 }) a (.const m)) =
      some (.int ((x &&& m : Nat) : ℤ)) := by
  refine exactVal_app2_int rfl ha (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Option.map]
  simp only [Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
  have hx' : (x : ℤ) % 2 ^ 32 = x := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hx)
  have hm' : (m : ℤ) % 2 ^ 32 = m := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hm)
  rw [hx', hm', Int.toNat_natCast, Int.toNat_natCast]
  have hlt : (x &&& m : Nat) < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left hx
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt)

private theorem exactVal_shr5_xor {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a : SymTerm} {tv m : Nat}
    (ha : exactVal env M₀ a = some (.int ((tv ^^^ m : Nat) : ℤ)))
    (htv : tv < 128) (hm_b : Nat.blt m 32 = true) :
    exactVal env M₀ (.app2 (.shr { basic := .u, width := .w32 }) a (.const 5)) =
      some (.int ((tv / 32 : Nat) : ℤ)) := by
  have hm : m < 32 := Nat.blt_eq.mp hm_b
  have hdiv : ((tv ^^^ m) : Nat) / 32 = tv / 32 := by
    rw [show (32 : Nat) = 2 ^ 5 by decide, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow m 5, Nat.div_eq_of_lt (by omega : m < 2 ^ 5), Nat.xor_zero, Nat.shiftRight_eq_div_pow]
  refine exactVal_app2_int rfl ha (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, ITy.read, Width.bits]
  simp only [reduceCtorEq, ↓reduceIte, Option.some.injEq]
  have hlt : tv ^^^ m < 128 := Nat.xor_lt_two_pow (n := 7) htv (by omega)
  have h1 : (((tv ^^^ m : Nat) : ℤ) / (2 : ℤ) ^ (min (5 : ℤ).toNat 32)) = (((tv ^^^ m) / 32 : Nat) : ℤ) := by
    have : (min (5 : ℤ).toNat 32) = 5 := rfl
    rw [this]; push_cast; rfl
  rw [h1, hdiv]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)

private theorem exactVal_shl5_div32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a : SymTerm} {tv : Nat}
    (ha : exactVal env M₀ a = some (.int ((tv / 32 : Nat) : ℤ))) (htv : tv < 128) :
    exactVal env M₀ (.app2 (.shl { basic := .u, width := .w32 }) a (.const 5)) =
      some (.int ((tv / 32 * 32 : Nat) : ℤ)) := by
  have h := exactVal_shl_w32 (bas := .u) (k := 5) ha (Nat.cast_nonneg _) (by decide) (by decide) (by simp; omega)
  simpa only [show ((tv / 32 : Nat) : ℤ) * 2 ^ (5 : ℤ).toNat = ((tv / 32 * 32 : Nat) : ℤ) by push_cast; ring] using h

private theorem exactVal_shfl_step_shl {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {shlT par : SymTerm} {tv m bit m' : Nat}
    (hshl : exactVal env M₀ shlT = some (.int ((tv / 32 * 32 : Nat) : ℤ)))
    (hpar : exactVal env M₀ par = some (.int ((tv ^^^ m : Nat) : ℤ)))
    (htv : tv < 128) (hm_b : Nat.blt m 32 = true) (hbit_b : Nat.blt bit 32 = true) (hm'_b : ((m ^^^ bit) == m') = true) :
    exactVal env M₀
      (.app2 (.ibin .add { basic := .u, width := .w32 }) shlT
        (.app2 (.ibin .and { basic := .u, width := .w32 })
          (.app2 (.ibin .xor { basic := .b, width := .w32 }) par (.const bit))
          (.const 31))) =
      some (.int ((tv ^^^ m' : Nat) : ℤ)) := by
  have hm : m < 32 := Nat.blt_eq.mp hm_b
  have hbit : bit < 32 := Nat.blt_eq.mp hbit_b
  have hm' : (m ^^^ bit) = m' := beq_iff_eq.mp hm'_b
  have hxor_id : tv / 32 * 32 + (((tv ^^^ m) ^^^ bit) &&& 31) = tv ^^^ m' := by
    have hm'_lt : m' < 32 := by subst hm'; exact Nat.xor_lt_two_pow (n := 5) hm hbit
    have hdiv : (tv ^^^ m') / 32 = tv / 32 := by
      rw [show (32 : Nat) = 2 ^ 5 by decide, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
          Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow m' 5, Nat.div_eq_of_lt (by omega : m' < 2 ^ 5), Nat.xor_zero, Nat.shiftRight_eq_div_pow]
    have hmod : ((tv ^^^ m') &&& 31) = (tv ^^^ m') % 32 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod (tv ^^^ m') 5
    rw [Nat.xor_assoc, hm', hmod, ← hdiv, mul_comm, Nat.div_add_mod]
  have hp_lt : tv ^^^ m < 128 := Nat.xor_lt_two_pow (n := 7) htv (by omega)
  have hpb_lt : (tv ^^^ m) ^^^ bit < 128 := Nat.xor_lt_two_pow (n := 7) hp_lt (by omega)
  have hxor : exactVal env M₀ (.app2 (.ibin .xor { basic := .b, width := .w32 }) par (.const bit)) =
      some (.int ((((tv ^^^ m) ^^^ bit : Nat) : ℤ))) := by
    refine exactVal_app2_int rfl hpar (exactVal_const _ _ _) ?_
    dsimp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Option.map]
    simp only [Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
    have h1 : (((tv ^^^ m : Nat) : ℤ) % 2 ^ 32) = ((tv ^^^ m : Nat) : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
    have h2 : ((bit : ℤ) % 2 ^ 32) = (bit : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
    rw [h1, h2, Int.toNat_natCast, Int.toNat_natCast]
    exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
  have hand : exactVal env M₀ (.app2 (.ibin .and { basic := .u, width := .w32 })
      (.app2 (.ibin .xor { basic := .b, width := .w32 }) par (.const bit)) (.const 31)) =
      some (.int (((((tv ^^^ m) ^^^ bit) &&& 31 : Nat) : ℤ))) := by
    refine exactVal_app2_int rfl hxor (exactVal_const _ _ _) ?_
    dsimp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Option.map]
    simp only [Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
    have h1 : ((((tv ^^^ m) ^^^ bit : Nat) : ℤ) % 2 ^ 32) = (((tv ^^^ m) ^^^ bit : Nat) : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
    have h2 : ((31 : ℤ) % 2 ^ 32) = 31 := by decide
    have h3 : (31 : ℤ).toNat = 31 := rfl
    rw [h1, h2, Int.toNat_natCast, h3]
    have h31 : (((tv ^^^ m) ^^^ bit) &&& 31) < 32 := Nat.lt_succ_of_le Nat.and_le_right
    exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
  refine exactVal_app2_int rfl hshl hand ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]
  simp only [Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
  have hcast : ((tv / 32 * 32 : Nat) : ℤ) + (((((tv ^^^ m) ^^^ bit) &&& 31 : Nat) : ℤ)) = ((tv ^^^ m' : Nat) : ℤ) := by
    exact_mod_cast hxor_id
  rw [hcast]
  have hlt' : tv ^^^ m' < 128 := by rw [← hxor_id]; have := Nat.and_le_right (n := (tv ^^^ m) ^^^ bit) (m := 31); omega
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)

private theorem exactVal_gt_active {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {idxT : SymTerm} {tv m : Nat}
    (hidx : exactVal env M₀ idxT = some (.int ((tv ^^^ m : Nat) : ℤ)))
    (htv : tv < 128) (hm_b : Nat.blt m 32 = true) :
    exactVal env M₀ (.app2 (.setp .gt { basic := .u, width := .w32 }) idxT (.const 127)) =
      some (.int 0) := by
  have hm : m < 32 := Nat.blt_eq.mp hm_b
  have hlt : tv ^^^ m < 128 :=
    Nat.xor_lt_two_pow (n := 7) htv (by omega)
  have h := exactVal_setp_u32 (c := .gt) hidx (exactVal_const env M₀ 127)
  simp only [Cmp.eval, decide_eq_true_eq, show ¬ (127 < ((tv ^^^ m : Nat) : ℤ)) by omega, ↓reduceIte] at h
  exact h

private theorem FP.ofVal_fp32_neginf :
    FP.ofVal (𝕜 := ℝ) .fp32 (.int 4286578688) = some (⊥ : ExtReal ℝ) := by
  change FP.ofBits (𝕜 := ℝ) .fp32 4286578688 = some ⊥
  unfold FP.ofBits
  have h1 : FloatFormat.fp32.nonFinite = .ieee ∧
      (4286578688 : ℤ) % 2 ^ FloatBits.width FloatFormat.fp32 = (FP.negInf FloatFormat.fp32 : ℤ) := by decide
  simp [h1]

private theorem FP.ofVal_fp32_posinf :
    FP.ofVal (𝕜 := ℝ) .fp32 (.int 2139095040) = some (⊤ : ExtReal ℝ) := by
  change FP.ofBits (𝕜 := ℝ) .fp32 2139095040 = some ⊤
  unfold FP.ofBits
  have h1 : ¬(FloatFormat.fp32.nonFinite = .ieee ∧
      (2139095040 : ℤ) % 2 ^ FloatBits.width FloatFormat.fp32 = (FP.negInf FloatFormat.fp32 : ℤ)) := by decide
  have h2 : FloatFormat.fp32.nonFinite = .ieee ∧
      (2139095040 : ℤ) % 2 ^ FloatBits.width FloatFormat.fp32 = (FP.posInf FloatFormat.fp32 : ℤ) := by decide
  have h3 : FP.posInf FloatFormat.fp32 ≠ FP.negInf FloatFormat.fp32 := by decide
  simp [h1, h2, h3]

/-! ### Bitmask `MaxOk` & `SumOk` Butterfly Combinators (O(1) per DAG node) -/

private def MaxOk (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (f : Nat → ExtReal ℝ) (m : ExtReal ℝ)
    (bits : Nat) (t : SymTerm) : Prop :=
  ∃ v : Val ℝ, ∃ x : ExtReal ℝ,
    exactVal env M₀ t = some v ∧ FP.ofVal .fp32 v = some x ∧
    x ≤ m ∧ ∀ k : Nat, bits.testBit k = true → f k ≤ x

private theorem maxOk_leaf {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {f : Nat → ExtReal ℝ}
    {m : ExtReal ℝ} {k : Nat} {t : SymTerm}
    (hv : ∃ v, exactVal env M₀ t = some v ∧ FP.ofVal .fp32 v = some (f k))
    (hle : f k ≤ m) :
    MaxOk env M₀ f m (1 <<< k) t := by
  obtain ⟨v, hve, hfp⟩ := hv
  refine ⟨v, f k, hve, hfp, hle, fun j hj => ?_⟩
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hj
  have hkj : k = j := beq_iff_eq.mp hj
  subst hkj; exact le_refl _

private theorem maxOk_max {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {f : Nat → ExtReal ℝ}
    {m : ExtReal ℝ} {ba bb bc : Nat} {a b : SymTerm}
    (ha : MaxOk env M₀ f m ba a) (hb : MaxOk env M₀ f m bb b) (hbc_b : ((ba ||| bb) == bc) = true) :
    MaxOk env M₀ f m bc (.app2 (.fbin .max fMod .f32) a b) := by
  have hbc : (ba ||| bb) = bc := beq_iff_eq.mp hbc_b
  obtain ⟨va, xa, hva, hfpa, hale, hage⟩ := ha
  obtain ⟨vb, xb, hvb, hfpb, hble, hbge⟩ := hb
  refine ⟨.num .fp32 (max xa xb), max xa xb,
    exactVal_fbin_max_f32 (m := fMod) rfl hva hvb hfpa hfpb, rfl, max_le hale hble, ?_⟩
  intro k hk
  rw [← hbc, Nat.testBit_or, Bool.or_eq_true] at hk
  rcases hk with hka | hkb
  · exact le_max_of_le_left (hage k hka)
  · exact le_max_of_le_right (hbge k hkb)

private theorem maxOk_msafe_fin {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {f : Nat → ExtReal ℝ} {m : ℝ} {M : Nat} {bits : Nat} {t : SymTerm}
    (ht : MaxOk env M₀ f (m : ExtReal ℝ) bits t)
    (hatt : ∃ k < M, f k = (m : ExtReal ℝ))
    (hbits : ((List.range M).all fun k => bits.testBit k) = true) :
    ∃ v, exactVal env M₀ (.app3 .selp (.app2 (.fsetp .eq false .f32 false) t (.const 4286578688)) (.const 0) t) = some v ∧
      FP.ofVal .fp32 v = some (m : ExtReal ℝ) := by
  obtain ⟨v, x, hv, hfp, hle, hge⟩ := ht
  obtain ⟨k, hkM, hfk⟩ := hatt
  have htb : bits.testBit k = true := List.all_eq_true.mp hbits k (List.mem_range.mpr hkM)
  have hxm : x = (m : ExtReal ℝ) := le_antisymm hle (hfk ▸ hge k htb)
  subst hxm
  have hcmp := exactVal_fsetp_f32 .eq false hv (exactVal_const _ _ 4286578688) hfp FP.ofVal_fp32_neginf
  simp only [Cmp.eval, decide_eq_true_eq, show ((m : ℝ) : ExtReal ℝ) ≠ ⊥ by simp, ↓reduceIte] at hcmp
  rw [exactVal_selp_false hcmp (by decide)]
  exact ⟨v, hv, hfp⟩

private theorem exactVal_max_bot {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm}
    (ha : ∃ v, exactVal env M₀ a = some v ∧ FP.ofVal .fp32 v = some ⊥)
    (hb : ∃ v, exactVal env M₀ b = some v ∧ FP.ofVal .fp32 v = some ⊥) :
    ∃ v, exactVal env M₀ (.app2 (.fbin .max fMod .f32) a b) = some v ∧ FP.ofVal .fp32 v = some ⊥ := by
  obtain ⟨va, hva, hfpa⟩ := ha; obtain ⟨vb, hvb, hfpb⟩ := hb
  exact ⟨.num .fp32 ⊥, by simpa using exactVal_fbin_max_f32 (m := fMod) rfl hva hvb hfpa hfpb, rfl⟩

private theorem exactVal_msafe_bot {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : SymTerm}
    (ht : ∃ v, exactVal env M₀ t = some v ∧ FP.ofVal .fp32 v = some ⊥) :
    exactVal env M₀ (.app3 .selp (.app2 (.fsetp .eq false .f32 false) t (.const 4286578688)) (.const 0) t) =
      some (.int 0) := by
  obtain ⟨vt, hvt, hfpt⟩ := ht
  have hcmp := exactVal_fsetp_f32 .eq false hvt (exactVal_const _ _ 4286578688) hfpt FP.ofVal_fp32_neginf
  simp only [Cmp.eval, decide_eq_true_eq, ↓reduceIte] at hcmp
  rw [exactVal_selp_true hcmp, exactVal_const]

private theorem exactVal_exp_bot {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm}
    (ha : ∃ v, exactVal env M₀ a = some v ∧ FP.ofVal .fp32 v = some ⊥)
    (hb : exactVal env M₀ b = some (.int 0)) :
    exactVal env M₀ (.app1 (.fun1 .ex2 exMod .f32) (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) a b) (.const 1069066811))) =
      some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) := by
  obtain ⟨va, hva, hfpa⟩ := ha
  simpa [fp32Log2e] using exactVal_exp_f32_mulR_bot (m := exMod) (m' := fMod)
    (exactVal_fbin_sub_f32_ext (m := fMod) rfl hva hb hfpa FP.ofVal_fp32_int_zero (FP.sub_bot_coe 0)) rfl

private theorem exactVal_add_zero {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {a b : SymTerm}
    (ha : exactVal env M₀ a = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)))
    (hb : exactVal env M₀ b = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ))) :
    exactVal env M₀ (.app2 (.fbin .add fMod .f32) a b) = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) := by
  simpa only [add_zero] using exactVal_fbin_add_f32 (m := fMod) rfl ha hb rfl rfl

private def SumOk (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (M : Nat) (g : Nat → ℝ)
    (bits : Nat) (t : SymTerm) : Prop :=
  exactVal env M₀ t = some (.num .fp32 (((∑ k ∈ (Finset.range M).filter (fun k => bits.testBit k), g k : ℝ) : ExtReal ℝ)))

private theorem sumOk_leaf_fin {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {M k : Nat} {f : Nat → WithBot ℝ} {m : ℝ} {a b : SymTerm}
    (hk_b : Nat.blt k M = true)
    (ha : ∃ va, exactVal env M₀ a = some va ∧ FP.ofVal .fp32 va = some (toExt (f k)))
    (hb : ∃ vb, exactVal env M₀ b = some vb ∧ FP.ofVal .fp32 vb = some (m : ExtReal ℝ)) :
    SumOk env M₀ M (fun j => if f j = ⊥ then 0 else Real.exp (WithBot.unbotD 0 (f j) - m)) (1 <<< k)
      (.app1 (.fun1 .ex2 exMod .f32) (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) a b) (.const 1069066811))) := by
  have hk : k < M := Nat.blt_eq.mp hk_b
  obtain ⟨va, hva, hfpa⟩ := ha
  obtain ⟨vb, hvb, hfpb⟩ := hb
  have hfilt : (Finset.range M).filter (fun j => (1 <<< k).testBit j) = {k} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro ⟨_, h⟩; exact h.symm
    · rintro rfl; exact ⟨hk, rfl⟩
  unfold SumOk
  rw [hfilt, Finset.sum_singleton]
  cases hfk : f k with
  | bot =>
    rw [hfk, toExt_bot] at hfpa
    simpa [hfk, fp32Log2e] using exactVal_exp_f32_mulR_bot (m := exMod) (m' := fMod)
      (exactVal_fbin_sub_f32_ext (m := fMod) rfl hva hvb hfpa hfpb (FP.sub_bot_coe m)) rfl
  | coe x =>
    rw [hfk, toExt_coe] at hfpa
    simpa [hfk, Spec.exp, fp32Log2e] using exactVal_exp_f32_mulR (m := exMod) (m' := fMod)
      (exactVal_fbin_sub_f32 (m := fMod) rfl hva hvb hfpa hfpb) rfl

private theorem sumOk_add {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {M ba bb bc : Nat} {g : Nat → ℝ} {a b : SymTerm}
    (ha : SumOk env M₀ M g ba a) (hb : SumOk env M₀ M g bb b)
    (hdisj_b : ((ba &&& bb) == 0) = true) (hor_b : ((ba ||| bb) == bc) = true) :
    SumOk env M₀ M g bc (.app2 (.fbin .add fMod .f32) a b) := by
  have hdisj : (ba &&& bb) = 0 := beq_iff_eq.mp hdisj_b
  have hor : (ba ||| bb) = bc := beq_iff_eq.mp hor_b
  unfold SumOk at ha hb ⊢
  rw [exactVal_fbin_add_f32 (m := fMod) rfl ha hb rfl rfl]
  congr 2; apply congrArg (fun x : ℝ => (x : ExtReal ℝ))
  have hd : Disjoint ((Finset.range M).filter (fun k => ba.testBit k)) ((Finset.range M).filter (fun k => bb.testBit k)) := by
    rw [Finset.disjoint_left]
    intro k hka hkb
    simp only [Finset.mem_filter] at hka hkb
    have h0 : (ba &&& bb).testBit k = false := by rw [hdisj]; simp
    rw [Nat.testBit_and, hka.2, hkb.2] at h0; cases h0
  rw [← Finset.sum_union hd]
  congr 1; ext k
  simp only [Finset.mem_union, Finset.mem_filter, ← hor, Nat.testBit_or, Bool.or_eq_true]
  tauto

private theorem sumOk_range {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {M bits : Nat} {g : Nat → ℝ} {t : SymTerm}
    (ht : SumOk env M₀ M g bits t)
    (hbits : ((List.range M).all fun k => bits.testBit k) = true) :
    exactVal env M₀ t = some (.num .fp32 (((∑ k ∈ Finset.range M, g k : ℝ) : ExtReal ℝ))) := by
  unfold SumOk at ht
  have heq : (Finset.range M).filter (fun k => bits.testBit k) = Finset.range M := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    intro hk; exact List.all_eq_true.mp hbits k (List.mem_range.mpr hk)
  rwa [heq] at ht

/-! ### Exact 4×-Unrolled & General-Init FMA Fold Lemmas -/

private theorem exactVal_fmaFold4_fp32 {N_sum : KernelNumericsSummary}
    {env0 env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {f : FoldSummary} {m : FMods} {w0 w1 w2 w3 v0 v1 v2 v3 tripsTerm tArg : SymTerm}
    {tv : ℤ} {N : ℕ} {wFn vFn : ℕ → ℝ}
    (hruns : N_sum.ExactDefsRun env0 M₀)
    (hagree : EnvGlobalAgree env0 env)
    (hf : f ∈ N_sum.folds)
    (hth : f.thread = .var .tid)
    (hinit : f.init = .const 0)
    (hupd : f.update =
      .app3 (.ffma m .f32) w3 v3
        (.app3 (.ffma m .f32) w2 v2
          (.app3 (.ffma m .f32) w1 v1
            (.app3 (.ffma m .f32) w0 v0
              (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth)))))))
    (hrm0 : readsMath (.app3 (.ffma m .f32) w0 v0 (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth)))) = false)
    (hrm1 : readsMath (.app3 (.ffma m .f32) w1 v1 (.app3 (.ffma m .f32) w0 v0 (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))))) = false)
    (hrm2 : readsMath (.app3 (.ffma m .f32) w2 v2 (.app3 (.ffma m .f32) w1 v1 (.app3 (.ffma m .f32) w0 v0 (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth)))))) = false)
    (hrm3 : readsMath (.app3 (.ffma m .f32) w3 v3 (.app3 (.ffma m .f32) w2 v2 (.app3 (.ffma m .f32) w1 v1 (.app3 (.ffma m .f32) w0 v0 (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))))))) = false)
    (hsat : m.sat = false)
    (htrips_eq : f.trips = some tripsTerm)
    (hN_pos : 1 ≤ N)
    (htArg : exactVal env M₀ tArg = some (.int tv))
    (htrips_eval : exactVal env M₀ tripsTerm = some (.int (N : ℤ)))
    (htrips_loop : ∀ k : ℕ, k < N →
      tripsTerm.evalVal (envAt env0 f.depth tv (k : ℤ)) M₀ = some (.int (N : ℤ)))
    (hw0 : ∀ k < N, ∃ vk, exactVal (envAt env0 f.depth tv (k : ℤ)) M₀ w0 = some vk ∧ FP.ofVal .fp32 vk = some ((wFn (4 * k) : ℝ) : ExtReal ℝ))
    (hw1 : ∀ k < N, ∃ vk, exactVal (envAt env0 f.depth tv (k : ℤ)) M₀ w1 = some vk ∧ FP.ofVal .fp32 vk = some ((wFn (4 * k + 1) : ℝ) : ExtReal ℝ))
    (hw2 : ∀ k < N, ∃ vk, exactVal (envAt env0 f.depth tv (k : ℤ)) M₀ w2 = some vk ∧ FP.ofVal .fp32 vk = some ((wFn (4 * k + 2) : ℝ) : ExtReal ℝ))
    (hw3 : ∀ k < N, ∃ vk, exactVal (envAt env0 f.depth tv (k : ℤ)) M₀ w3 = some vk ∧ FP.ofVal .fp32 vk = some ((wFn (4 * k + 3) : ℝ) : ExtReal ℝ))
    (hv0 : ∀ k < N, ∃ vk, exactVal (envAt env0 f.depth tv (k : ℤ)) M₀ v0 = some vk ∧ FP.ofVal .fp32 vk = some ((vFn (4 * k) : ℝ) : ExtReal ℝ))
    (hv1 : ∀ k < N, ∃ vk, exactVal (envAt env0 f.depth tv (k : ℤ)) M₀ v1 = some vk ∧ FP.ofVal .fp32 vk = some ((vFn (4 * k + 1) : ℝ) : ExtReal ℝ))
    (hv2 : ∀ k < N, ∃ vk, exactVal (envAt env0 f.depth tv (k : ℤ)) M₀ v2 = some vk ∧ FP.ofVal .fp32 vk = some ((vFn (4 * k + 2) : ℝ) : ExtReal ℝ))
    (hv3 : ∀ k < N, ∃ vk, exactVal (envAt env0 f.depth tv (k : ℤ)) M₀ v3 = some vk ∧ FP.ofVal .fp32 vk = some ((vFn (4 * k + 3) : ℝ) : ExtReal ℝ))
    (hd0 : f.depth = 0 := by first | rfl | assumption) :
    exactVal env M₀ (.app2 (.carried f.site f.reg.1 f.reg.2) tArg tripsTerm) =
      some (.num .fp32 (((∑ s ∈ Finset.range (4 * N), wFn s * vFn s : ℝ) : ExtReal ℝ))) := by
  have hstep : ∀ k : ℕ, k ≤ N →
      ∃ vk : Val ℝ, env0 (.carriedAt f.site f.reg.1 f.reg.2 tv (k : ℤ)) = some vk ∧
        FP.ofVal .fp32 vk = some (((∑ s ∈ Finset.range (4 * k), wFn s * vFn s : ℝ) : ExtReal ℝ)) ∧
        (1 ≤ k → vk = .num .fp32 (((∑ s ∈ Finset.range (4 * k), wFn s * vFn s : ℝ) : ExtReal ℝ))) := by
    intro k; induction k with
    | zero =>
      intro _
      have h0 := (hruns.2.2.1 f hf hth tv).1
      rw [hinit, hd0] at h0
      exact ⟨.int 0, h0, by simpa using FP.ofVal_fp32_int_zero (𝕜 := ℝ), fun h => by omega⟩
    | succ k ih =>
      intro hle
      have hklt : k < N := by omega
      obtain ⟨vk, hvk, hfpk, -⟩ := ih (by omega)
      have hsucc := (hruns.2.2.1 f hf hth tv).2 (k : ℤ) (Nat.cast_nonneg k) (by
        intro n hn; rw [htrips_eq, Option.bind_some, htrips_loop k hklt] at hn; cases hn; exact_mod_cast hklt)
      rw [hupd, hd0] at hsucc
      have hcar : exactVal (envAt env0 0 tv (k : ℤ)) M₀
          (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter 0))) = some vk := by
        rw [exactVal_carried (tv := tv) (kv := (k : ℤ)) ((EnvGlobalAgree.refl env0).envAt 0 tv (k : ℤ))
          (by rw [exactVal_var]; simp [envAt]) (by rw [exactVal_var]; simp [envAt])]
        exact hvk
      obtain ⟨vw0, hvw0, hfpw0⟩ := hw0 k hklt; obtain ⟨vv0, hvv0, hfpv0⟩ := hv0 k hklt
      obtain ⟨vw1, hvw1, hfpw1⟩ := hw1 k hklt; obtain ⟨vv1, hvv1, hfpv1⟩ := hv1 k hklt
      obtain ⟨vw2, hvw2, hfpw2⟩ := hw2 k hklt; obtain ⟨vv2, hvv2, hfpv2⟩ := hv2 k hklt
      obtain ⟨vw3, hvw3, hfpw3⟩ := hw3 k hklt; obtain ⟨vv3, hvv3, hfpv3⟩ := hv3 k hklt
      rw [hd0] at hvw0 hvv0 hvw1 hvv1 hvw2 hvv2 hvw3 hvv3 hrm0 hrm1 hrm2 hrm3
      have hf0 := exactVal_ffma_f32 hrm0 hsat hvw0 hvv0 hcar hfpw0 hfpv0 hfpk
      have hf1 := exactVal_ffma_f32 hrm1 hsat hvw1 hvv1 hf0 hfpw1 hfpv1 rfl
      have hf2 := exactVal_ffma_f32 hrm2 hsat hvw2 hvv2 hf1 hfpw2 hfpv2 rfl
      have hf3 := exactVal_ffma_f32 hrm3 hsat hvw3 hvv3 hf2 hfpw3 hfpv3 rfl
      rw [hf3] at hsucc
      have hsum : wFn (4 * k + 3) * vFn (4 * k + 3) +
          (wFn (4 * k + 2) * vFn (4 * k + 2) +
            (wFn (4 * k + 1) * vFn (4 * k + 1) +
              (wFn (4 * k) * vFn (4 * k) + ∑ s ∈ Finset.range (4 * k), wFn s * vFn s))) =
          ∑ s ∈ Finset.range (4 * (k + 1)), wFn s * vFn s := by
        rw [show 4 * (k + 1) = ((((4 * k) + 1) + 1) + 1) + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      rw [hsum] at hsucc
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
      rw [hcast]
      exact ⟨.num .fp32 (((∑ s ∈ Finset.range (4 * (k + 1)), wFn s * vFn s : ℝ) : ExtReal ℝ)), hsucc, rfl, fun _ => rfl⟩
  rw [exactVal_carried hagree htArg htrips_eval]
  obtain ⟨vN, hvN, -, hnum⟩ := hstep N (le_refl N)
  rw [hvN, hnum hN_pos]

private theorem exactVal_fmaFold_init_fp32 {N_sum : KernelNumericsSummary}
    {env0 env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {f : FoldSummary} {m : FMods} {wTerm vTerm tripsTerm tArg : SymTerm}
    {tv : ℤ} {N : ℕ} {initVal : ℝ} {wFn vFn : ℕ → ℝ}
    (hruns : N_sum.ExactDefsRun env0 M₀)
    (hagree : EnvGlobalAgree env0 env)
    (hf : f ∈ N_sum.folds)
    (hth : f.thread = .var .tid)
    (hinit : ∃ vi, exactVal (envAt env0 f.depth tv 0) M₀ f.init = some vi ∧ FP.ofVal .fp32 vi = some (initVal : ExtReal ℝ))
    (hupd : f.update = .app3 (.ffma m .f32) wTerm vTerm (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))))
    (hrm : readsMath (.app3 (.ffma m .f32) wTerm vTerm (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth)))) = false)
    (hsat : m.sat = false)
    (htrips_eq : f.trips = some tripsTerm)
    (hN_pos : 1 ≤ N)
    (htArg : exactVal env M₀ tArg = some (.int tv))
    (htrips_eval : exactVal env M₀ tripsTerm = some (.int (N : ℤ)))
    (htrips_loop : ∀ k : ℕ, k < N →
      tripsTerm.evalVal (envAt env0 f.depth tv (k : ℤ)) M₀ = some (.int (N : ℤ)))
    (hwTerm : ∀ k < N, ∃ vk, exactVal (envAt env0 f.depth tv (k : ℤ)) M₀ wTerm = some vk ∧ FP.ofVal .fp32 vk = some ((wFn k : ℝ) : ExtReal ℝ))
    (hvTerm : ∀ k < N, ∃ vk, exactVal (envAt env0 f.depth tv (k : ℤ)) M₀ vTerm = some vk ∧ FP.ofVal .fp32 vk = some ((vFn k : ℝ) : ExtReal ℝ))
    (hd0 : f.depth = 0 := by first | rfl | assumption) :
    exactVal env M₀ (.app2 (.carried f.site f.reg.1 f.reg.2) tArg tripsTerm) =
      some (.num .fp32 (((initVal + ∑ k ∈ Finset.range N, wFn k * vFn k : ℝ) : ExtReal ℝ))) := by
  have hstep : ∀ k : ℕ, k ≤ N →
      ∃ vk : Val ℝ, env0 (.carriedAt f.site f.reg.1 f.reg.2 tv (k : ℤ)) = some vk ∧
        FP.ofVal .fp32 vk = some (((initVal + ∑ j ∈ Finset.range k, wFn j * vFn j : ℝ) : ExtReal ℝ)) ∧
        (1 ≤ k → vk = .num .fp32 (((initVal + ∑ j ∈ Finset.range k, wFn j * vFn j : ℝ) : ExtReal ℝ))) := by
    intro k; induction k with
    | zero =>
      intro _
      obtain ⟨vi, hvi, hfpi⟩ := hinit
      have h0 := (hruns.2.2.1 f hf hth tv).1
      rw [hvi, hd0] at h0
      exact ⟨vi, h0, by simpa using hfpi, fun h => by omega⟩
    | succ k ih =>
      intro hle
      have hklt : k < N := by omega
      obtain ⟨vk, hvk, hfpk, -⟩ := ih (by omega)
      have hsucc := (hruns.2.2.1 f hf hth tv).2 (k : ℤ) (Nat.cast_nonneg k) (by
        intro n hn; rw [htrips_eq, Option.bind_some, htrips_loop k hklt] at hn; cases hn; exact_mod_cast hklt)
      rw [hupd, hd0] at hsucc
      have hcar : exactVal (envAt env0 0 tv (k : ℤ)) M₀
          (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter 0))) = some vk := by
        rw [exactVal_carried (tv := tv) (kv := (k : ℤ)) ((EnvGlobalAgree.refl env0).envAt 0 tv (k : ℤ))
          (by rw [exactVal_var]; simp [envAt]) (by rw [exactVal_var]; simp [envAt])]
        exact hvk
      obtain ⟨vw, hvw, hfpw⟩ := hwTerm k hklt
      obtain ⟨vv, hvv, hfpv⟩ := hvTerm k hklt
      rw [hd0] at hvw hvv hrm
      have hfma := exactVal_ffma_f32 hrm hsat hvw hvv hcar hfpw hfpv hfpk
      rw [hfma] at hsucc
      have hsum : wFn k * vFn k + (initVal + ∑ j ∈ Finset.range k, wFn j * vFn j) =
          initVal + ∑ j ∈ Finset.range (k + 1), wFn j * vFn j := by
        rw [Finset.sum_range_succ]; ring
      rw [hsum] at hsucc
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
      rw [hcast]
      exact ⟨.num .fp32 (((initVal + ∑ j ∈ Finset.range (k + 1), wFn j * vFn j : ℝ) : ExtReal ℝ)), hsucc, rfl, fun _ => rfl⟩
  rw [exactVal_carried hagree htArg htrips_eval]
  obtain ⟨vN, hvN, -, hnum⟩ := hstep N (le_refl N)
  rw [hvN, hnum hN_pos]

/-! ## 2. Decoupled `CoreFacts` & Direct `softmax_lseaccum` / `oaccum` Memory Loads -/

private structure CoreFacts (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq) : Prop where
  hB        : sz.B = 1
  hH        : sz.H = 1
  hD        : sz.D = 128
  hLq_pos   : 0 < sz.Lq
  hLq_mod4  : sz.Lq % 4 = 0
  hLq_128   : (sz.Lq : ℤ) * 128 < 2 ^ 31
  hNsplit   : 1 < sz.Nsplit ∧ sz.Nsplit ≤ 32
  hgx       : (L.nctaid.x : ℤ) = (sz.Lq : ℤ) / 4
  hload_96  : MemRead.load L.param 96  .w32 = some (.int 1)
  hload_176 : MemRead.load L.param 176 .w32 = some (.int 1)
  hload_180 : MemRead.load L.param 180 .w32 = some (.int (sz.Lq : ℤ))
  hload_204 : MemRead.load L.param 204 .w32 = some (.int 128)
  hload_444 : MemRead.load L.param 444 .w32 = some (.int (sz.Nsplit : ℤ))
  hload_464 : MemRead.load L.param 464 .w8  = some (.int 0)
  hload_465 : MemRead.load L.param 465 .w8  = some (.int 0)
  hload_168 : MemRead.load L.param 168 .w64 = some (.int (paramInt L 168 .w64))
  hload_120 : MemRead.load L.param 120 .w64 = some (.int (paramInt L 120 .w64))
  hp168_b   : 0 ≤ paramInt L 168 .w64 ∧ paramInt L 168 .w64 < 2 ^ 64
  hp120_b   : 0 ≤ paramInt L 120 .w64 ∧ paramInt L 120 .w64 < 2 ^ 64
  hint_168  : MemRead.intAt? L.param 168 .w64 = some (paramInt L 168 .w64)
  hint_120  : MemRead.intAt? L.param 120 .w64 = some (paramInt L 120 .w64)
  hlse_load : ∀ (sp : Fin sz.Nsplit) (r : Fin sz.Lq),
    let addr := paramInt L 168 .w64 + (((sp : ℕ) * sz.Lq + (r : ℕ) : Nat) : ℤ) * 4
    0 ≤ addr ∧ addr + 4 ≤ 2 ^ 64 ∧
    MemRead.load M₀ addr.toNat .w32 =
      some (.num .fp32 (toExt (i.softmax_lseaccum sp ⟨0, by omega⟩ ⟨0, by omega⟩ r)))
  ho_load   : ∀ (sp : Fin sz.Nsplit) (r : Fin sz.Lq) (d : Fin sz.D),
    let addr := paramInt L 120 .w64 + ((((sp : ℕ) * sz.Lq + (r : ℕ)) * 128 + (d : ℕ) : Nat) : ℤ) * 4
    0 ≤ addr ∧ addr + 4 ≤ 2 ^ 64 ∧
    MemRead.load M₀ addr.toNat .w32 =
      some (.num .fp32 ((i.oaccum sp ⟨0, by omega⟩ ⟨0, by omega⟩ r d : ℝ) : ExtReal ℝ))

private theorem extract_lse_load {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    (hB : sz.B = 1) (hH : sz.H = 1)
    (hvim : ViewsInMemory ((memSpec (𝕜 := ℝ)).spec sz) params binding L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀)
    (hp168 : MemRead.intAt? L.param 168 .w64 = some (paramInt L 168 .w64))
    (hp176 : MemRead.intAt? L.param 176 .w32 = some 1)
    (hp96  : MemRead.intAt? L.param 96  .w32 = some 1)
    (hp180 : MemRead.intAt? L.param 180 .w32 = some (sz.Lq : ℤ))
    (hsLq  : signedBits .w32 (sz.Lq : ℤ) = (sz.Lq : ℤ))
    (sp : Fin sz.Nsplit) (r : Fin sz.Lq) :
    let addr := paramInt L 168 .w64 + (((sp : ℕ) * sz.Lq + (r : ℕ) : Nat) : ℤ) * 4
    0 ≤ addr ∧ addr + 4 ≤ 2 ^ 64 ∧
    MemRead.load M₀ addr.toNat .w32 =
      some (.num .fp32 (toExt (i.softmax_lseaccum sp ⟨0, by omega⟩ ⟨0, by omega⟩ r))) := by
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_splitkv_combine_kernel_spec,
    Spec.Lowering.lower] at hpre hvim
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons] at hLow
  have hraw_lse := hLow.2.1
  clear hLow
  have hmem_l := (hvim _ rfl).1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ rfl
    ⟨sp, ⟨0, by omega⟩, ⟨0, by omega⟩, r, ()⟩
  clear hvim
  dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
    Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil,
    Spec.Lowering.instHasSpecEntryTypeα] at hmem_l
  have hs1 : signedBits .w32 1 = 1 := by decide
  have hev : eval binding params L M₀ (Layout.Expr.var "params.softmax_lseaccum_ptr" +
      (((((sp : ℕ) : Layout.Expr) * Layout.Expr.var "params.b" + (0 : ℕ)) * Layout.Expr.var "params.h" + (0 : ℕ)) *
        Layout.Expr.var "params.seqlen_q" + (r : ℕ))) =
      some (.pointer (paramInt L 168 .w64 + (((sp : ℕ) * sz.Lq + (r : ℕ) : Nat) : ℤ) * 4) (.float .fp32)) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      hp168, hp176, hp96, hp180, hs1, hsLq,
      SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32]
    push_cast; ring
  have hbnds := hmem_l _ (.float .fp32) .w32 hev rfl
  simp only [Width.bytes] at hbnds
  refine ⟨hbnds.1, hbnds.2, ?_⟩
  dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar] at hraw_lse
  rw [Spec.Lowering.Tolerance.holds_none] at hraw_lse
  have hsame := hraw_lse ⟨sp, ⟨0, by omega⟩, ⟨0, by omega⟩, r, ()⟩
  dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
    Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, Spec.Lowering.deref,
    Option.map_some, cast_eq, Spec.Lowering.Tolerance.elemHolds_none] at hsame
  simp only [Spec.Lowering.absent_extendedReal, Bool.false_eq_true, ↓reduceIte,
    Spec.Lowering.srcValue_extendedReal, Spec.Lowering.Tolerance.elemHolds_none] at hsame
  rw [hev] at hsame
  simp only [Option.bind_some] at hsame
  exact (load_of_same_float (w := .w32) (f := .fp32) rfl hsame).2

private theorem extract_o_load {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    (hB : sz.B = 1) (hH : sz.H = 1)
    (hvim : ViewsInMemory ((memSpec (𝕜 := ℝ)).spec sz) params binding L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀)
    (hp120 : MemRead.intAt? L.param 120 .w64 = some (paramInt L 120 .w64))
    (hp176 : MemRead.intAt? L.param 176 .w32 = some 1)
    (hp96  : MemRead.intAt? L.param 96  .w32 = some 1)
    (hp180 : MemRead.intAt? L.param 180 .w32 = some (sz.Lq : ℤ))
    (hp204 : MemRead.intAt? L.param 204 .w32 = some 128)
    (hsLq  : signedBits .w32 (sz.Lq : ℤ) = (sz.Lq : ℤ))
    (sp : Fin sz.Nsplit) (r : Fin sz.Lq) (d : Fin sz.D) :
    let addr := paramInt L 120 .w64 + ((((sp : ℕ) * sz.Lq + (r : ℕ)) * 128 + (d : ℕ) : Nat) : ℤ) * 4
    0 ≤ addr ∧ addr + 4 ≤ 2 ^ 64 ∧
    MemRead.load M₀ addr.toNat .w32 =
      some (.num .fp32 ((i.oaccum sp ⟨0, by omega⟩ ⟨0, by omega⟩ r d : ℝ) : ExtReal ℝ)) := by
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_splitkv_combine_kernel_spec,
    Spec.Lowering.lower] at hpre hvim
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons] at hLow
  have hraw_o := hLow.1
  clear hLow
  have hmem_o := (hvim _ rfl).1 _ (List.mem_cons_self ..) _ rfl
    ⟨sp, ⟨0, by omega⟩, ⟨0, by omega⟩, r, d, ()⟩
  clear hvim
  dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
    Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil,
    Spec.Lowering.instHasSpecEntryTypeα] at hmem_o
  have hs1 : signedBits .w32 1 = 1 := by decide
  have hs128 : signedBits .w32 128 = 128 := by decide
  have hev : eval binding params L M₀ (Layout.Expr.var "params.oaccum_ptr" +
      ((((((sp : ℕ) : Layout.Expr) * Layout.Expr.var "params.b" + (0 : ℕ)) * Layout.Expr.var "params.h" + (0 : ℕ)) *
        Layout.Expr.var "params.seqlen_q" + (r : ℕ)) * Layout.Expr.var "params.d_rounded" + (d : ℕ))) =
      some (.pointer (paramInt L 120 .w64 + ((((sp : ℕ) * sz.Lq + (r : ℕ)) * 128 + (d : ℕ) : Nat) : ℤ) * 4) (.float .fp32)) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      hp120, hp176, hp96, hp180, hp204, hs1, hsLq, hs128,
      SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32]
    push_cast; ring
  have hbnds := hmem_o _ (.float .fp32) .w32 hev rfl
  simp only [Width.bytes] at hbnds
  refine ⟨hbnds.1, hbnds.2, ?_⟩
  dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar] at hraw_o
  rw [Spec.Lowering.Tolerance.holds_none] at hraw_o
  have hsame := hraw_o ⟨sp, ⟨0, by omega⟩, ⟨0, by omega⟩, r, d, ()⟩
  dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
    Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, Spec.Lowering.deref,
    Option.map_some, cast_eq, Spec.Lowering.Tolerance.elemHolds_none] at hsame
  simp only [Spec.Lowering.absent_real, Bool.false_eq_true, ↓reduceIte,
    Spec.Lowering.srcValue_real, Spec.Lowering.Tolerance.elemHolds_none] at hsame
  rw [hev] at hsame
  simp only [Option.bind_some] at hsame
  exact (load_of_same_float (w := .w32) (f := .fp32) rfl hsame).2

set_option maxHeartbeats 8000000 in
private theorem extract_coreFacts {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    (hsafe : SafeCombineAll L M₀ sz)
    (hL : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (hspec : (memSpec (𝕜 := ℝ)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀)
    (hcx_pos : 0 < L.nctaid.x) :
    CoreFacts L M₀ sz i := by
  have hpre_orig := hpre
  have hvim : ViewsInMemory ((memSpec (𝕜 := ℝ)).spec sz) params binding L M₀ := (hspec.2.2.2.2.2 sz s i hpre).1
  have p444 := hL.intParam_facts (off := 444) (w := .w32) (by decide) (by decide)
  have p96  := hL.intParam_facts (off := 96)  (w := .w32) (by decide) (by decide)
  have p176 := hL.intParam_facts (off := 176) (w := .w32) (by decide) (by decide)
  have p180 := hL.intParam_facts (off := 180) (w := .w32) (by decide) (by decide)
  have p168 := hL.intParam_facts (off := 168) (w := .w64) (by decide) (by decide)
  have p120 := hL.intParam_facts (off := 120) (w := .w64) (by decide) (by decide)
  have p204 := hL.intParam_facts (off := 204) (w := .w32) (by decide) (by decide)
  have p464 := hL.intParam_facts (off := 464) (w := .w8)  (by decide) (by decide)
  have p465 := hL.intParam_facts (off := 465) (w := .w8)  (by decide) (by decide)
  rcases hsafe with ⟨⟨h464_0, h465_0, hmod4, hlt31⟩, hBle, hHle, h128⟩
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_splitkv_combine_kernel_spec,
    Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨hraw_o, hraw_lse, h_b, h_h, h_d, h_lq, h_nsplit, h_drnd, h_kt, _, _, _, h_ns_b, h_grid, _⟩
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
  have hN_b : 1 < sz.Nsplit ∧ sz.Nsplit ≤ 32 := by omega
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
  have hp96_m : MemRead.intAt? L.param 96 .w32 = some 1 := by rw [h_h_eq, hH_eq, Nat.cast_one] at p96; exact p96.2.1
  have hp176_m : MemRead.intAt? L.param 176 .w32 = some 1 := by rw [h_b_eq, hB_eq, Nat.cast_one] at p176; exact p176.2.1
  have hp180_m : MemRead.intAt? L.param 180 .w32 = some (sz.Lq : ℤ) := by rw [h_lq_eq] at p180; exact p180.2.1
  have hp204_m : MemRead.intAt? L.param 204 .w32 = some 128 := by rw [h_drnd_eq] at p204; exact p204.2.1
  have hsLq : signedBits .w32 (sz.Lq : ℤ) = (sz.Lq : ℤ) := h_lq_eq ▸ h_lq
  have h_lse_load := extract_lse_load hB_eq hH_eq hvim hpre_orig p168.2.1 hp176_m hp96_m hp180_m hsLq
  have h_o_load := extract_o_load hB_eq hH_eq hvim hpre_orig p120.2.1 hp176_m hp96_m hp180_m hp204_m hsLq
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
    hload_168 := p168.1, hload_120 := p120.1,
    hp168_b := p168.2.2, hp120_b := p120.2.2,
    hint_168 := p168.2.1, hint_120 := p120.2.1,
    hlse_load := h_lse_load, ho_load := h_o_load }

/-! ## 3. Shared CTA-Level Pure-Integer Evaluation -/

private theorem eval_cta_ints
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t : Nat}
    (cf : CoreFacts L M₀ sz i) (hcx : cid.x < L.nctaid.x)
    (hagree : ∀ v : Var, isCallTableVar v = false → isThreadLocalSreg v = false →
      v ≠ .tid → (∀ d, v ≠ .iter d) → (∀ s idx, v ≠ .partIndex s idx) → env v = cutThreadEnv cuts L cid t v) :
    exactVal env M₀ t_1 = some (.int (sz.Lq : ℤ)) ∧
    exactVal env M₀ t_2 = some (.int (sz.Lq : ℤ)) ∧
    exactVal env M₀ t_3 = some (.int (sz.Lq : ℤ)) ∧
    exactVal env M₀ t_4 = some (.int ((4 * cid.x : Nat) : ℤ)) ∧
    exactVal env M₀ t_5 = some (.int ((sz.Lq - 4 * cid.x : Nat) : ℤ)) ∧
    exactVal env M₀ t_850 = some (.int (sz.Lq : ℤ)) ∧
    exactVal env M₀ t_851 = some (.int ((4 * cid.x : Nat) : ℤ)) ∧
    exactVal env M₀ t_819 = some (.int (if sz.Nsplit < 4 then 1 else 0)) ∧
    (4 ≤ sz.Nsplit → exactVal env M₀ t_820 = some (.int ((sz.Nsplit / 4 : Nat) : ℤ))) ∧
    exactVal env M₀ t_867 = some (.int ((sz.Nsplit % 4 : Nat) : ℤ)) ∧
    exactVal env M₀ t_868 = some (.int ((sz.Nsplit % 4 : Nat) : ℤ)) ∧
    exactVal env M₀ t_1368 = some (.int 0) ∧
    exactVal env M₀ t_1369 = some (.int (if sz.Nsplit % 4 = 0 then 1 else 0)) ∧
    exactVal env M₀ t_873 = some (.int 1) ∧
    exactVal env M₀ t_854 = some (.int ((sz.Lq * 128 : Nat) : ℤ)) ∧
    exactVal env M₀ t_861 = some (.int ((4 * (sz.Lq * 128) : Nat) : ℤ)) ∧
    exactVal env M₀ t_855 = some (.int ((16 * (sz.Lq * 128) : Nat) : ℤ)) := by
  have hcx4_lt : 4 * cid.x + 3 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
  have hLq_lt31 : (sz.Lq : ℤ) < 2 ^ 31 := by have := cf.hLq_128; omega
  have hN_b := cf.hNsplit
  have h96 : exactVal env M₀ (.var (.param 96 .w32)) = some (.int 1) := by
    rw [exactVal_var, hagree _ rfl rfl (by decide) (fun _ h => by cases h) (fun _ _ h => by cases h)]
    simp [cutThreadEnv, withCutVal, threadEnv, cf.hload_96]
  have h176 : exactVal env M₀ (.var (.param 176 .w32)) = some (.int 1) := by
    rw [exactVal_var, hagree _ rfl rfl (by decide) (fun _ h => by cases h) (fun _ _ h => by cases h)]
    simp [cutThreadEnv, withCutVal, threadEnv, cf.hload_176]
  have h180 : exactVal env M₀ (.var (.param 180 .w32)) = some (.int (sz.Lq : ℤ)) := by
    rw [exactVal_var, hagree _ rfl rfl (by decide) (fun _ h => by cases h) (fun _ _ h => by cases h)]
    simp [cutThreadEnv, withCutVal, threadEnv, cf.hload_180]
  have h204 : exactVal env M₀ (.var (.param 204 .w32)) = some (.int 128) := by
    rw [exactVal_var, hagree _ rfl rfl (by decide) (fun _ h => by cases h) (fun _ _ h => by cases h)]
    simp [cutThreadEnv, withCutVal, threadEnv, cf.hload_204]
  have h444 : exactVal env M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)) := by
    rw [exactVal_var, hagree _ rfl rfl (by decide) (fun _ h => by cases h) (fun _ _ h => by cases h)]
    simp [cutThreadEnv, withCutVal, threadEnv, cf.hload_444]
  have h464 : exactVal env M₀ (.var (.param 464 .w8)) = some (.int 0) := by
    rw [exactVal_var, hagree _ rfl rfl (by decide) (fun _ h => by cases h) (fun _ _ h => by cases h)]
    simp [cutThreadEnv, withCutVal, threadEnv, cf.hload_464]
  have hcx_ev : exactVal env M₀ (.var (.sreg .ctaidX)) = some (.int (cid.x : ℤ)) := by
    rw [exactVal_var, hagree _ rfl rfl (by decide) (fun _ h => by cases h) (fun _ _ h => by cases h)]
    simp [cutThreadEnv, withCutVal, threadEnv, Launch.sreg]
  have ht1 : exactVal env M₀ t_1 = some (.int (sz.Lq : ℤ)) :=
    exactVal_ibin_s32 h96 h180 (by decide) (by decide) (Nat.cast_nonneg _) hLq_lt31 (by
      simp only [IBin.eval, one_mul, Option.map_some, Option.some.injEq]
      exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega))
  have ht2 : exactVal env M₀ t_2 = some (.int (sz.Lq : ℤ)) :=
    exactVal_ibin_s32 ht1 h176 (Nat.cast_nonneg _) hLq_lt31 (by decide) (by decide) (by
      simp only [IBin.eval, mul_one, Option.map_some, Option.some.injEq]
      exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega))
  have ht3 : exactVal env M₀ t_3 = some (.int (sz.Lq : ℤ)) :=
    exactVal_cvt_w32_to_w64 ht2 (Nat.cast_nonneg _) hLq_lt31
  have hsh4 : exactVal env M₀ (.app2 (.shl { basic := .b, width := .w32 }) (.var (.sreg .ctaidX)) (.const 2)) =
      some (.int ((4 * cid.x : Nat) : ℤ)) := by
    have h := exactVal_shl_w32 (bas := .b) (k := 2) hcx_ev (Nat.cast_nonneg _) (by decide) (by decide) (by simp; omega)
    simpa only [show (cid.x : ℤ) * 2 ^ (2 : ℤ).toNat = ((4 * cid.x : Nat) : ℤ) by push_cast; ring] using h
  have ht4 : exactVal env M₀ t_4 = some (.int ((4 * cid.x : Nat) : ℤ)) :=
    exactVal_cvt_w32_to_w64 hsh4 (Nat.cast_nonneg _) (by omega)
  have ht5 : exactVal env M₀ t_5 = some (.int ((sz.Lq - 4 * cid.x : Nat) : ℤ)) := by
    refine exactVal_ibin_s64 ht3 ht4 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    have hsub : (sz.Lq : ℤ) - ((4 * cid.x : Nat) : ℤ) = ((sz.Lq - 4 * cid.x : Nat) : ℤ) := by omega
    rw [hsub, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  have hLq32 : exactVal env M₀ t_850 = some (.int (sz.Lq : ℤ)) :=
    exactVal_cvt_w64_to_w32 ht3 (Nat.cast_nonneg _) (by omega)
  have h4cx32 : exactVal env M₀ t_851 = some (.int ((4 * cid.x : Nat) : ℤ)) :=
    exactVal_cvt_w64_to_w32 ht4 (Nat.cast_nonneg _) (by omega)
  have hns_lt4 : exactVal env M₀ t_819 = some (.int (if sz.Nsplit < 4 then 1 else 0)) := by
    have h := exactVal_setp_u32 (c := .lt) h444 (exactVal_const env M₀ 4)
    simp only [Cmp.eval, decide_eq_true_eq] at h
    dsimp only [t_819]
    simpa only [show ((sz.Nsplit : ℤ) < 4) ↔ (sz.Nsplit < 4) by omega] using h
  have htrips_main : 4 ≤ sz.Nsplit → exactVal env M₀ t_820 = some (.int ((sz.Nsplit / 4 : Nat) : ℤ)) := by
    intro hge4
    have hand := exactVal_and_b32_c (m := 2147483644) h444 (by omega) (by decide)
    have hand_eq : (sz.Nsplit &&& 2147483644) = 4 * (sz.Nsplit / 4) := by
      have : ∀ n ≤ 32, (n &&& 2147483644) = 4 * (n / 4) := by decide
      exact this sz.Nsplit hN_b.2
    rw [hand_eq] at hand
    have hcvt := exactVal_cvt_w32_to_w64 (srcS := false) (dstS := false) hand (Nat.cast_nonneg _) (by omega)
    have hsub : exactVal env M₀ (.app2 (.ibin .sub { basic := .s, width := .w64 })
        (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .and { basic := .b, width := .w32 }) (.var (.param 444 .w32)) (.const 2147483644))) (.const 4)) =
        some (.int ((4 * (sz.Nsplit / 4) - 4 : Nat) : ℤ)) := by
      refine exactVal_ibin_s64 hcvt (exactVal_const env M₀ 4) (Nat.cast_nonneg _) (by omega) (by decide) (by decide) ?_
      simp only [IBin.eval, Option.map_some, Option.some.injEq]
      have hs : ((4 * (sz.Nsplit / 4) : Nat) : ℤ) - 4 = ((4 * (sz.Nsplit / 4) - 4 : Nat) : ℤ) := by omega
      rw [hs, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
    have hdiv : exactVal env M₀ (.app2 (.ibin .div { basic := .s, width := .w64 }) (.app2 (.ibin .sub { basic := .s, width := .w64 })
        (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .and { basic := .b, width := .w32 }) (.var (.param 444 .w32)) (.const 2147483644))) (.const 4)) (.const 4)) =
        some (.int ((sz.Nsplit / 4 - 1 : Nat) : ℤ)) := by
      refine exactVal_ibin_s64 hsub (exactVal_const env M₀ 4) (Nat.cast_nonneg _) (by omega) (by decide) (by decide) ?_
      simp only [IBin.eval, show (4 : ℤ) ≠ 0 by decide, show (4 : ℤ) ≠ -1 by decide,
        false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
      rw [Int.tdiv_eq_ediv_of_nonneg (Nat.cast_nonneg _),
          show ((4 * (sz.Nsplit / 4) - 4 : Nat) : ℤ) / 4 = ((sz.Nsplit / 4 - 1 : Nat) : ℤ) by omega,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
    refine exactVal_ibin_s64 hdiv (exactVal_const env M₀ 1) (Nat.cast_nonneg _) (by omega) (by decide) (by decide) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    have ha : ((sz.Nsplit / 4 - 1 : Nat) : ℤ) + 1 = ((sz.Nsplit / 4 : Nat) : ℤ) := by omega
    rw [ha, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  have hrem4 : exactVal env M₀ t_867 = some (.int ((sz.Nsplit % 4 : Nat) : ℤ)) := by
    have h := exactVal_and_b32_c (m := 3) h444 (by omega) (by decide)
    have heq : (sz.Nsplit &&& 3) = sz.Nsplit % 4 := by
      have : ∀ n ≤ 32, (n &&& 3) = n % 4 := by decide
      exact this sz.Nsplit hN_b.2
    rwa [heq] at h
  have htrips_rem : exactVal env M₀ t_868 = some (.int ((sz.Nsplit % 4 : Nat) : ℤ)) := by
    have hcvt := exactVal_cvt_w32_to_w64 (srcS := false) (dstS := false) hrem4 (Nat.cast_nonneg _) (by omega)
    have hsub : exactVal env M₀ (.app2 (.ibin .sub { basic := .s, width := .w64 })
        (.app1 (.cvt false .w32 false .w64 .w64) t_867) (.const 1)) =
        some (.int ((((sz.Nsplit % 4 : Nat) : ℤ) - 1) % 2 ^ 64)) :=
      exactVal_ibin_s64 hcvt (exactVal_const env M₀ 1) (Nat.cast_nonneg _) (by omega) (by decide) (by decide) rfl
    by_cases hr0 : sz.Nsplit % 4 = 0
    · rw [hr0] at hsub ⊢
      have hsub' : exactVal env M₀ (.app2 (.ibin .sub { basic := .s, width := .w64 })
          (.app1 (.cvt false .w32 false .w64 .w64) t_867) (.const 1)) = some (.int (2 ^ 64 - 1)) := by
        simpa using hsub
      exact exactVal_app2_int rfl hsub' (exactVal_const env M₀ 1) (by decide)
    · have hsub' : exactVal env M₀ (.app2 (.ibin .sub { basic := .s, width := .w64 })
          (.app1 (.cvt false .w32 false .w64 .w64) t_867) (.const 1)) = some (.int ((sz.Nsplit % 4 - 1 : Nat) : ℤ)) := by
        have hs : (((sz.Nsplit % 4 : Nat) : ℤ) - 1) % 2 ^ 64 = ((sz.Nsplit % 4 - 1 : Nat) : ℤ) := by
          rw [show ((sz.Nsplit % 4 : Nat) : ℤ) - 1 = ((sz.Nsplit % 4 - 1 : Nat) : ℤ) by omega]
          exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
        rwa [hs] at hsub
      have ha := exactVal_add_w64_mod (bas := .s) hsub' (exactVal_const env M₀ 1) (by omega) (by omega)
      dsimp only [t_868]
      simpa only [show ((sz.Nsplit % 4 - 1 : Nat) : ℤ) + 1 = ((sz.Nsplit % 4 : Nat) : ℤ) by omega] using ha
  have hns_lt1 : exactVal env M₀ t_1368 = some (.int 0) := by
    have h := exactVal_setp_s32 (c := .lt) h444 (exactVal_const env M₀ 1) (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Cmp.eval, decide_eq_true_eq, show ¬ ((sz.Nsplit : ℤ) < 1) by omega, ↓reduceIte] at h
    exact h
  have hrem_eq0 : exactVal env M₀ t_1369 = some (.int (if sz.Nsplit % 4 = 0 then 1 else 0)) := by
    have h := exactVal_setp_s32 (c := .eq) hrem4 (exactVal_const env M₀ 0) (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Cmp.eval, decide_eq_true_eq] at h
    dsimp only [t_1369]
    simpa only [show (((sz.Nsplit % 4 : Nat) : ℤ) = 0) ↔ (sz.Nsplit % 4 = 0) by omega] using h
  have hunpad0 : exactVal env M₀ t_873 = some (.int 1) :=
    exactVal_app2_int rfl (exactVal_app1_int rfl h464 rfl) (exactVal_const env M₀ 0) rfl
  have hstr1_32 : exactVal env M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) t_850 (.var (.param 204 .w32))) =
      some (.int ((sz.Lq * 128 : Nat) : ℤ)) := by
    refine exactVal_ibin_s32 hLq32 h204 (Nat.cast_nonneg _) hLq_lt31 (by decide) (by decide) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    rw [show (sz.Lq : ℤ) * 128 = ((sz.Lq * 128 : Nat) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)]
  have hstr1 : exactVal env M₀ t_854 = some (.int ((sz.Lq * 128 : Nat) : ℤ)) :=
    exactVal_cvt_w32_to_w64 hstr1_32 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
  have hstr4 : exactVal env M₀ t_861 = some (.int ((4 * (sz.Lq * 128) : Nat) : ℤ)) := by
    have h := exactVal_shl_w64 (bas := .b) (k := 2) hstr1 (Nat.cast_nonneg _) (by decide) (by decide) (by have := cf.hLq_128; simp; omega)
    dsimp only [t_861]
    simpa only [show ((sz.Lq * 128 : Nat) : ℤ) * 2 ^ (2 : ℤ).toNat = ((4 * (sz.Lq * 128) : Nat) : ℤ) by push_cast; ring] using h
  have hstr16 : exactVal env M₀ t_855 = some (.int ((16 * (sz.Lq * 128) : Nat) : ℤ)) := by
    have h := exactVal_shl_w64 (bas := .b) (k := 4) hstr1 (Nat.cast_nonneg _) (by decide) (by decide) (by have := cf.hLq_128; simp; omega)
    dsimp only [t_855]
    simpa only [show ((sz.Lq * 128 : Nat) : ℤ) * 2 ^ (4 : ℤ).toNat = ((16 * (sz.Lq * 128) : Nat) : ℤ) by push_cast; ring] using h
  exact ⟨ht1, ht2, ht3, ht4, ht5, hLq32, h4cx32, hns_lt4, htrips_main, hrem4, htrips_rem, hns_lt1, hrem_eq0, hunpad0, hstr1, hstr4, hstr16⟩

/-! ## 4. Exact Global `softmax_lseaccum` & Shared-Memory `sLSE` Reads -/

private def rowLse {sz : Sizes} (i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq) (hB : sz.B = 1) (hH : sz.H = 1)
    (r : Fin sz.Lq) (s : Nat) : WithBot ℝ :=
  if hs : s < sz.Nsplit then i.softmax_lseaccum ⟨s, hs⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ r else ⊥

private theorem eval_rd1_lseaccum
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t t' : Nat} {kv : ℤ}
    (cf : CoreFacts L M₀ sz i) (hcx : cid.x < L.nctaid.x)
    (ht' : t' < 128) (hsp : t' / 4 < sz.Nsplit)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env) :
    have hr : 4 * cid.x + t' % 4 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    exactVal (envAt env 0 (t' : ℤ) kv) M₀ rd_1.body =
      some (.num .fp32 (toExt (i.softmax_lseaccum ⟨t' / 4, hsp⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ ⟨4 * cid.x + t' % 4, hr⟩))) := by
  intro hr
  set envT := envAt env 0 (t' : ℤ) kv
  have hcta := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envT) cf hcx (fun v hv hs hnt hni _ => by
    simp only [envT, envAt, hnt, hni 0, ↓reduceIte]
    rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
  have htid : envT .tid = some (.int t') := by simp [envT, envAt]
  have hv : ∀ v z, (if v == .tid then some (t' : ℤ) else none) = some z → envT v = some (.int z) := by
    intro v z hv'; split_ifs at hv' with h; cases hv'; rw [beq_iff_eq.mp h]; exact htid
  have hchk : ((List.range 128).all fun u =>
      evalPureIntOver (fun v => if v == .tid then some (u : ℤ) else none) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t_0)) == some ((u / 4 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (u : ℤ) else none) (fun _ => none) (t_6) == some ((u % 4 : Nat) : ℤ)) = true := by decide
  have hc := List.all_eq_true.mp hchk t' (List.mem_range.mpr ht')
  simp only [Bool.and_eq_true] at hc
  have ht0_64 := exactVal_of_evalPureIntOver (M₀ := M₀) hv (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1)
  have ht6 := exactVal_of_evalPureIntOver (M₀ := M₀) hv (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2)
  have h168 : exactVal envT M₀ (.var (.param 168 .w64)) = some (.int (paramInt L 168 .w64)) := by
    rw [exactVal_var]; simp only [envT, envAt, reduceCtorEq, ↓reduceIte]
    rw [hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_168]
  have hmul : exactVal envT M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) t_3 (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t_0))) =
      some (.int (((t' / 4) * sz.Lq : Nat) : ℤ)) := by
    refine exactVal_ibin_s64 hcta.2.2.1 ht0_64 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    have hm : (sz.Lq : ℤ) * ((t' / 4 : Nat) : ℤ) = (((t' / 4) * sz.Lq : Nat) : ℤ) := by push_cast; ring
    have hlt : (((t' / 4) * sz.Lq : Nat) : ℤ) < 2 ^ 64 := by have := cf.hLq_128; have h1 : (t' / 4) * sz.Lq ≤ 32 * sz.Lq := Nat.mul_le_mul_right sz.Lq (by omega); omega
    rw [hm, Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt]
  have hrow := exactVal_add_w64_mod (bas := .s) hcta.2.2.2.1 ht6 (by omega) (by have := cf.hLq_128; omega)
  have hidx := exactVal_add_w64_mod (bas := .s) hrow hmul (by omega) (by have := cf.hLq_128; have h1 : (t' / 4) * sz.Lq ≤ 32 * sz.Lq := Nat.mul_le_mul_right sz.Lq (by omega); omega)
  have hidx_eq : ((4 * cid.x : Nat) : ℤ) + ((t' % 4 : Nat) : ℤ) + (((t' / 4) * sz.Lq : Nat) : ℤ) =
      (((t' / 4) * sz.Lq + (4 * cid.x + t' % 4) : Nat) : ℤ) := by push_cast; ring
  rw [hidx_eq] at hidx
  have hsh := exactVal_shl_w64 (bas := .b) (k := 2) hidx (Nat.cast_nonneg _) (by decide) (by decide) (by have := cf.hLq_128; have h1 : (t' / 4) * sz.Lq ≤ 32 * sz.Lq := Nat.mul_le_mul_right sz.Lq (by omega); simp only [show (2 : ℤ).toNat = 2 from rfl]; omega)
  have hld := cf.hlse_load ⟨t' / 4, hsp⟩ ⟨4 * cid.x + t' % 4, hr⟩
  dsimp only at hld
  have hsh_eq : ((((t' / 4) * sz.Lq + (4 * cid.x + t' % 4) : Nat) : ℤ) * 2 ^ (2 : ℤ).toNat) =
      ((((t' / 4) * sz.Lq + (4 * cid.x + t' % 4) : Nat) : ℤ) * 4) := by norm_num
  rw [hsh_eq] at hsh
  have haddr := exactVal_add_w64_mod (bas := .s) h168 hsh hld.1 (by have := hld.2.1; omega)
  change exactVal envT M₀ (.app1 (.initCell .w32) _) = _
  rw [exactVal_initCell haddr hld.1, hld.2.2]

private theorem eval_rd3_sLSE
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t tv : Nat} {kv : ℤ}
    (cf : CoreFacts L M₀ sz i) (hcx : cid.x < L.nctaid.x)
    (htv : tv < 128)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : asNumerics.ExactDefsRun env M₀) :
    have hr : 4 * cid.x + tv / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    ∃ v : Val ℝ, exactVal (envAt env 0 (tv : ℤ) kv) M₀ rd_3.body = some v ∧
      FP.ofVal .fp32 v = some (toExt (rowLse i cf.hB cf.hH ⟨4 * cid.x + tv / 32, hr⟩ (tv % 32))) := by
  intro hr
  set envT := envAt env 0 (tv : ℤ) kv
  have htid : envT .tid = some (.int tv) := by simp [envT, envAt]
  have hv : ∀ v z, (if v == .tid then some (tv : ℤ) else none) = some z → envT v = some (.int z) := by
    intro v z hv'; split_ifs at hv' with h; cases hv'; rw [beq_iff_eq.mp h]; exact htid
  have hchk : ((List.range 128).all fun u =>
      evalPureIntOver (fun v => if v == .tid then some (u : ℤ) else none) (fun _ => none) t_816 == some ((4 * (u % 32) + u / 32 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (u : ℤ) else none) (fun _ => none) t_817 == some ((u % 32 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (u : ℤ) else none) (fun _ => none) t_818 == some 1 &&
      evalPureIntOver (fun v => if v == .tid then some (u : ℤ) else none) (fun _ => none)
        (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .and { basic := .b, width := .w32 }) t_816 (.const 3))) == some ((u / 32 : Nat) : ℤ)) = true := by decide
  have hc := List.all_eq_true.mp hchk tv (List.mem_range.mpr htv)
  simp only [Bool.and_eq_true] at hc
  have hu := exactVal_of_evalPureIntOver (M₀ := M₀) hv (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1)
  have hsp := exactVal_of_evalPureIntOver (M₀ := M₀) hv (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2)
  have hhit := exactVal_of_evalPureIntOver (M₀ := M₀) hv (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2)
  have hrow := exactVal_of_evalPureIntOver (M₀ := M₀) hv (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2)
  have htid_b : ∃ z, exactVal envT M₀ (.var .tid) = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ 63 := ⟨tv, by rw [exactVal_var]; exact htid, Nat.cast_nonneg _, by omega⟩
  have hu_b : ∃ z, exactVal envT M₀ t_816 = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ 63 := ⟨_, hu, Nat.cast_nonneg _, by omega⟩
  have hgd := exactVal_pbin_or_1l hhit (exactVal_pbin_and_01 (exactVal_setp_s64_01 hu_b htid_b) ⟨1, hhit, Or.inr rfl⟩)
  dsimp only [rd_3]
  rw [exactVal_selp_true hgd]
  have h444 : exactVal envT M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)) := by
    rw [exactVal_var]; simp only [envT, envAt, reduceCtorEq, ↓reduceIte]
    rw [hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_444]
  have hge := exactVal_setp_s32 (c := .ge) hsp h444 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
  by_cases hsp_lt : tv % 32 < sz.Nsplit
  · have hge0 : exactVal envT M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) t_817 (.var (.param 444 .w32))) = some (.int 0) := by
      simp only [Cmp.eval, decide_eq_true_eq, ge_iff_le] at hge; rw [if_neg (by omega)] at hge; exact hge
    rw [exactVal_selp_false hge0 (by decide)]
    have hcta := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envT) cf hcx (fun v hv hs hnt hni _ => by
      simp only [envT, envAt, hnt, hni 0, ↓reduceIte]
      rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
    have hle := exactVal_setp_s64 (c := .le) hcta.2.2.2.2.1 hrow (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega)
    have hle0 : exactVal envT M₀ (.app2 (.setp .le { basic := .s, width := .w64 }) t_5
        (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .and { basic := .b, width := .w32 }) t_816 (.const 3)))) = some (.int 0) := by
      simp only [Cmp.eval, decide_eq_true_eq] at hle; rw [if_neg (by omega)] at hle; exact hle
    rw [exactVal_selp_false hle0 (by decide)]
    have hrd1 := exactVal_readOf (N := asNumerics) (d := rd_1) (tTerm := t_816) (kTerm := .var (.iter 0))
      (tv := ((4 * (tv % 32) + tv / 32 : Nat) : ℤ)) (kv := kv) hruns ((EnvGlobalAgree.refl env).envAt 0 tv kv)
      (List.mem_of_getElem? (i := 1) rfl) hu (by rw [exactVal_var]; simp [envT, envAt])
    dsimp only [rd_1] at hrd1
    rw [hrd1]
    have hu_lt : 4 * (tv % 32) + tv / 32 < 128 := by omega
    have hu_div : (4 * (tv % 32) + tv / 32) / 4 = tv % 32 := by omega
    have hev1 := eval_rd1_lseaccum (t' := 4 * (tv % 32) + tv / 32) (kv := kv) cf hcx hu_lt (by omega) hbase
    dsimp only [rd_1] at hev1
    rw [hev1]
    refine ⟨_, rfl, ?_⟩
    simp only [FP.ofVal, rowLse, hsp_lt, ↓reduceDIte]
    refine congr (congrArg (fun (a : Fin sz.Nsplit) (b : Fin sz.Lq) => some (toExt (i.softmax_lseaccum a ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ b)))
      (Fin.ext hu_div)) (Fin.ext ?_)
    dsimp only; omega
  · have hge1 : exactVal envT M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) t_817 (.var (.param 444 .w32))) = some (.int 1) := by
      simp only [Cmp.eval, decide_eq_true_eq, ge_iff_le] at hge; rw [if_pos (by omega)] at hge; exact hge
    rw [exactVal_selp_true hge1, exactVal_const]
    exact ⟨.int 4286578688, rfl, by rw [FP.ofVal_fp32_neginf]; simp [rowLse, hsp_lt]⟩

/-! ## 5. Exact LSE & Softmax Scale Butterfly Reduction -/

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

private noncomputable def softmaxWeight {sz : Sizes} (i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq) (hB : sz.B = 1) (hH : sz.H = 1)
    (r : Fin sz.Lq) (s : Fin sz.Nsplit) : ℝ :=
  let keep : Finset (Fin sz.Nsplit) := Finset.univ.filter (fun j => i.softmax_lseaccum j ⟨0, by omega⟩ ⟨0, by omega⟩ r ≠ ⊥)
  if i.softmax_lseaccum s ⟨0, by omega⟩ ⟨0, by omega⟩ r = ⊥ then 0
  else Real.exp (WithBot.unbotD 0 (i.softmax_lseaccum s ⟨0, by omega⟩ ⟨0, by omega⟩ r)) /
       ∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (i.softmax_lseaccum j ⟨0, by omega⟩ ⟨0, by omega⟩ r))

private theorem softmaxWeight_eq_spec {sz : Sizes} (i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq) (hB : sz.B = 1) (hH : sz.H = 1)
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
  by_cases hs : i.softmax_lseaccum s ⟨0, by omega⟩ ⟨0, by omega⟩ r = ⊥ <;> simp [hs, hden]

private theorem exists_row_max {sz : Sizes} (i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq) (hB : sz.B = 1) (hH : sz.H = 1)
    (r : Fin sz.Lq) (hN : sz.Nsplit ≤ 32)
    (hne : (Finset.univ.filter (fun j : Fin sz.Nsplit => i.softmax_lseaccum j ⟨0, by omega⟩ ⟨0, by omega⟩ r ≠ ⊥)).Nonempty) :
    ∃ m : ℝ, (∀ s < 32, toExt (rowLse i hB hH r s) ≤ (m : ExtReal ℝ)) ∧
      (∃ s < 32, toExt (rowLse i hB hH r s) = (m : ExtReal ℝ)) := by
  set keep := Finset.univ.filter (fun j : Fin sz.Nsplit => i.softmax_lseaccum j ⟨0, by omega⟩ ⟨0, by omega⟩ r ≠ ⊥)
  set m : ℝ := keep.sup' hne (fun j => WithBot.unbotD 0 (i.softmax_lseaccum j ⟨0, by omega⟩ ⟨0, by omega⟩ r))
  refine ⟨m, ?_, ?_⟩
  · intro s _
    by_cases hs : s < sz.Nsplit
    · simp only [rowLse, hs, ↓reduceDIte]
      by_cases hbot : i.softmax_lseaccum ⟨s, hs⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ r = ⊥
      · rw [hbot, toExt_bot]; exact bot_le
      · obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.mp hbot
        have hfs : i.softmax_lseaccum ⟨s, hs⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ r = (x : WithBot ℝ) := hx.symm
        rw [hfs, toExt_coe]
        have hmem : (⟨s, hs⟩ : Fin sz.Nsplit) ∈ keep := by simp [keep, hfs]
        have hle : x ≤ m := by
          have := Finset.le_sup' (fun j : Fin sz.Nsplit => WithBot.unbotD 0 (i.softmax_lseaccum j ⟨0, by omega⟩ ⟨0, by omega⟩ r)) hmem
          simpa [hfs] using this
        exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hle)
    · simp [rowLse, hs, toExt_bot]
  · obtain ⟨j0, hj0, hjm⟩ := Finset.exists_mem_eq_sup' hne (fun j => WithBot.unbotD 0 (i.softmax_lseaccum j ⟨0, by omega⟩ ⟨0, by omega⟩ r))
    refine ⟨j0.1, by omega, ?_⟩
    simp only [rowLse, j0.2, ↓reduceDIte]
    have hne_j : i.softmax_lseaccum j0 ⟨0, by omega⟩ ⟨0, by omega⟩ r ≠ ⊥ := (Finset.mem_filter.mp hj0).2
    obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.mp hne_j
    have hfs : i.softmax_lseaccum j0 ⟨0, by omega⟩ ⟨0, by omega⟩ r = (x : WithBot ℝ) := hx.symm
    rw [hfs] at hjm ⊢; simp only [WithBot.unbotD_coe] at hjm
    rw [toExt_coe]; exact congrArg (fun y : ℝ => (y : ExtReal ℝ)) hjm.symm

private def permLane (base : Nat) (k : Nat) : Nat :=
  (k / 32) * 32 + ((base % 32) ^^^ (k % 32))

private theorem permLane_inv (base : Nat) (k : Nat) (hk : k < 32) :
    permLane base k < 32 ∧ permLane base (permLane base k) = k := by
  have hxor_lt : (base % 32) ^^^ (k % 32) < 32 :=
    Nat.xor_lt_two_pow (n := 5) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have hdiv : ((k / 32) * 32 + ((base % 32) ^^^ (k % 32))) / 32 = k / 32 := by omega
  have hmod : ((k / 32) * 32 + ((base % 32) ^^^ (k % 32))) % 32 = (base % 32) ^^^ (k % 32) := by omega
  refine ⟨by dsimp only [permLane]; omega, ?_⟩
  dsimp only [permLane]
  rw [hdiv, hmod, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, mul_comm, Nat.div_add_mod]

private theorem sum_range_permLane (base : Nat) (h : Nat → ℝ) :
    (∑ k ∈ Finset.range 32, h (permLane base k)) = ∑ s ∈ Finset.range 32, h s := by
  refine Finset.sum_bij (fun k _ => permLane base k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk; exact Finset.mem_range.mpr (permLane_inv base k (Finset.mem_range.mp hk)).1
  · intro a ha b hb hab
    have := congrArg (permLane base) hab
    rw [(permLane_inv base a (Finset.mem_range.mp ha)).2, (permLane_inv base b (Finset.mem_range.mp hb)).2] at this
    exact this
  · intro s hs
    exact ⟨permLane base s, Finset.mem_range.mpr (permLane_inv base s (Finset.mem_range.mp hs)).1, (permLane_inv base s (Finset.mem_range.mp hs)).2⟩

private theorem sum_range_M_eq_keep {sz : Sizes} (i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq) (hB : sz.B = 1) (hH : sz.H = 1)
    (r : Fin sz.Lq) (hN : sz.Nsplit ≤ 32) (m : ℝ) :
    (∑ s ∈ Finset.range 32, if rowLse i hB hH r s = ⊥ then (0 : ℝ) else Real.exp (WithBot.unbotD 0 (rowLse i hB hH r s) - m)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin sz.Nsplit => i.softmax_lseaccum j ⟨0, by omega⟩ ⟨0, by omega⟩ r ≠ ⊥),
        Real.exp (WithBot.unbotD 0 (i.softmax_lseaccum j ⟨0, by omega⟩ ⟨0, by omega⟩ r) - m) := by
  rw [show (32 : Nat) = sz.Nsplit + (32 - sz.Nsplit) by omega, Finset.sum_range_add]
  have htail : ∑ x ∈ Finset.range (32 - sz.Nsplit),
      (if rowLse i hB hH r (sz.Nsplit + x) = ⊥ then (0 : ℝ) else Real.exp (WithBot.unbotD 0 (rowLse i hB hH r (sz.Nsplit + x)) - m)) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp [rowLse, show ¬ (sz.Nsplit + x < sz.Nsplit) by omega]
  rw [htail, add_zero, Finset.sum_filter, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hlt := Finset.mem_range.mp hs
  simp only [rowLse, hlt, ↓reduceDIte]
  by_cases hb : i.softmax_lseaccum ⟨s, hlt⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ r = ⊥ <;> simp [hb]

set_option maxHeartbeats 8000000 in
private theorem eval_rd2_scale_fin
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t tv : Nat} {kv : ℤ}
    (cf : CoreFacts L M₀ sz i) (hcx : cid.x < L.nctaid.x)
    (htv_act : tv < 128) (hsp : tv % 32 < sz.Nsplit)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : asNumerics.ExactDefsRun env M₀)
    (hne : (Finset.univ.filter (fun j : Fin sz.Nsplit =>
      i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩
        ⟨4 * cid.x + tv / 32, by have := cf.hgx; have := cf.hLq_mod4; omega⟩ ≠ ⊥)).Nonempty) :
    have hr : 4 * cid.x + tv / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    exactVal (envAt env 0 (tv : ℤ) kv) M₀ rd_2.body =
      some (.num .fp32 ((softmaxWeight i cf.hB cf.hH ⟨4 * cid.x + tv / 32, hr⟩ ⟨tv % 32, hsp⟩ : ℝ) : ExtReal ℝ)) := by
  intro hr
  set envT := envAt env 0 (tv : ℤ) kv
  have htv_lt128 : tv < 128 := by omega
  let r : Fin sz.Lq := ⟨4 * cid.x + tv / 32, hr⟩
  let keep : Finset (Fin sz.Nsplit) := Finset.univ.filter (fun j => i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r ≠ ⊥)
  let fRow (k : Nat) : WithBot ℝ := rowLse i cf.hB cf.hH r (permLane tv k)
  let fExt (k : Nat) : ExtReal ℝ := toExt (fRow k)
  have htid_0 : exactVal envT M₀ (.var .tid) = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := by
    rw [exactVal_var]; simp [envT, envAt]
  have hiter_ex : exactVal envT M₀ (.var (.iter 0)) = some (.int kv) := by
    rw [exactVal_var]; simp [envT, envAt]
  have hleaf_bare : ∀ {idxT : SymTerm} {m_x : Nat},
      exactVal envT M₀ idxT = some (.int ((tv ^^^ m_x : Nat) : ℤ)) → Nat.blt m_x 32 = true →
      ∃ v, exactVal envT M₀ (.app2 (.readOf 0 151 0) idxT (.var (.iter 0))) = some v ∧
        FP.ofVal .fp32 v = some (fExt m_x) := by
    intro idxT m_x hidx hm_b
    have hm : m_x < 32 := Nat.blt_eq.mp hm_b
    have hxor_lt : tv ^^^ m_x < 128 := Nat.xor_lt_two_pow (n := 7) htv_act (by omega)
    have hxor_div : (tv ^^^ m_x) / 32 = tv / 32 := by
      rw [show (32 : Nat) = 2 ^ 5 by decide, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
          Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow m_x 5, Nat.div_eq_of_lt (by omega : m_x < 2 ^ 5), Nat.xor_zero, Nat.shiftRight_eq_div_pow]
    have hxor_mod : (tv ^^^ m_x) % 32 = (tv % 32) ^^^ m_x := by
      have h1 : (tv ^^^ m_x) % 32 = (tv ^^^ m_x) &&& 31 := (Nat.and_two_pow_sub_one_eq_mod _ 5).symm
      have h2 : tv % 32 = tv &&& 31 := (Nat.and_two_pow_sub_one_eq_mod _ 5).symm
      have h3 : m_x &&& 31 = m_x := by rw [Nat.and_two_pow_sub_one_eq_mod _ 5, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2, Nat.and_xor_distrib_right, h3]
    have hrd3 := exactVal_readOf (N := asNumerics) (d := rd_3) (tTerm := idxT) (kTerm := .var (.iter 0))
      (tv := ((tv ^^^ m_x : Nat) : ℤ)) (kv := kv) hruns ((EnvGlobalAgree.refl env).envAt 0 tv kv)
      (List.mem_of_getElem? (i := 3) rfl) hidx hiter_ex
    dsimp only [rd_3] at hrd3
    rw [hrd3]
    obtain ⟨v, hv, hfp⟩ := eval_rd3_sLSE (tv := tv ^^^ m_x) (kv := kv) cf hcx hxor_lt hbase hruns
    refine ⟨v, hv, ?_⟩
    have hpm : permLane tv m_x = (tv ^^^ m_x) % 32 := by
      simp only [permLane, Nat.div_eq_of_lt hm, zero_mul, zero_add, Nat.mod_eq_of_lt hm, hxor_mod]
    have hr_eq : (⟨4 * cid.x + (tv ^^^ m_x) / 32, by have := cf.hgx; have := cf.hLq_mod4; omega⟩ : Fin sz.Lq) = r :=
      Fin.ext (by dsimp [r]; omega)
    simpa [fExt, fRow, hpm, hr_eq] using hfp
  have hleaf_selp : ∀ {gtT idxT : SymTerm} {m_x : Nat},
      exactVal envT M₀ gtT = some (.int 0) →
      exactVal envT M₀ idxT = some (.int ((tv ^^^ m_x : Nat) : ℤ)) → Nat.blt m_x 32 = true →
      ∃ v, exactVal envT M₀ (.app3 .selp gtT (.const 4286578688) (.app2 (.readOf 0 151 0) idxT (.var (.iter 0)))) = some v ∧
        FP.ofVal .fp32 v = some (fExt m_x) := by
    intro gtT idxT m_x hgt hidx hm_b
    rw [exactVal_selp_false hgt (by decide)]
    exact hleaf_bare hidx hm_b
  obtain ⟨m, hm_le, ⟨s0, hs0_lt, hs0_eq⟩⟩ := exists_row_max i cf.hB cf.hH r cf.hNsplit.2 hne
  have hf_le : ∀ k, Nat.blt k 32 = true → fExt k ≤ (m : ExtReal ℝ) := fun k hk => hm_le _ (permLane_inv tv k (Nat.blt_eq.mp hk)).1
  have hf_att : ∃ k < 32, fExt k = (m : ExtReal ℝ) :=
    ⟨permLane tv s0, (permLane_inv tv s0 hs0_lt).1, by simp only [fExt, fRow, (permLane_inv tv s0 hs0_lt).2, hs0_eq]⟩
  let gExp (k : Nat) : ℝ := if fRow k = ⊥ then 0 else Real.exp (WithBot.unbotD 0 (fRow k) - m)
  have h_t_7 : ∃ v, exactVal envT M₀ t_7 = some v ∧ FP.ofVal .fp32 v = some (fExt 0) := (hleaf_bare htid_0 rfl)
  have h_t_8 : exactVal envT M₀ t_8 = some (.int ((tv / 32 : Nat) : ℤ)) := (exactVal_shr5_xor htid_0 htv_lt128 rfl)
  have h_t_9 : exactVal envT M₀ t_9 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 h_t_8 htv_lt128)
  have h_t_10 : exactVal envT M₀ t_10 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_9 htid_0 htv_lt128 rfl rfl rfl)
  have h_t_11 : ∃ v, exactVal envT M₀ t_11 = some v ∧ FP.ofVal .fp32 v = some (fExt 16) := (hleaf_bare h_t_10 rfl)
  have h_t_12 : exactVal envT M₀ t_12 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_9 htid_0 htv_lt128 rfl rfl rfl)
  have h_t_13 : ∃ v, exactVal envT M₀ t_13 = some v ∧ FP.ofVal .fp32 v = some (fExt 8) := (hleaf_bare h_t_12 rfl)
  have h_t_14 : exactVal envT M₀ t_14 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_12 htv_lt128 rfl) htv_lt128)
  have h_t_15 : exactVal envT M₀ t_15 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_14 h_t_12 htv_lt128 rfl rfl rfl)
  have h_t_16 : ∃ v, exactVal envT M₀ t_16 = some v ∧ FP.ofVal .fp32 v = some (fExt 24) := (hleaf_bare h_t_15 rfl)
  have h_t_17 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 16777472 t_17 := (maxOk_max (bc := 16777472) (maxOk_leaf h_t_13 (hf_le 8 rfl)) (maxOk_leaf h_t_16 (hf_le 24 rfl)) rfl)
  have h_t_18 : exactVal envT M₀ t_18 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_9 htid_0 htv_lt128 rfl rfl rfl)
  have h_t_19 : ∃ v, exactVal envT M₀ t_19 = some v ∧ FP.ofVal .fp32 v = some (fExt 4) := (hleaf_bare h_t_18 rfl)
  have h_t_20 : exactVal envT M₀ t_20 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_18 htv_lt128 rfl) htv_lt128)
  have h_t_21 : exactVal envT M₀ t_21 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_20 h_t_18 htv_lt128 rfl rfl rfl)
  have h_t_22 : ∃ v, exactVal envT M₀ t_22 = some v ∧ FP.ofVal .fp32 v = some (fExt 20) := (hleaf_bare h_t_21 rfl)
  have h_t_23 : exactVal envT M₀ t_23 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_20 h_t_18 htv_lt128 rfl rfl rfl)
  have h_t_24 : ∃ v, exactVal envT M₀ t_24 = some v ∧ FP.ofVal .fp32 v = some (fExt 12) := (hleaf_bare h_t_23 rfl)
  have h_t_25 : exactVal envT M₀ t_25 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_23 htv_lt128 rfl) htv_lt128)
  have h_t_26 : exactVal envT M₀ t_26 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_25 h_t_23 htv_lt128 rfl rfl rfl)
  have h_t_27 : ∃ v, exactVal envT M₀ t_27 = some v ∧ FP.ofVal .fp32 v = some (fExt 28) := (hleaf_bare h_t_26 rfl)
  have h_t_28 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 268439552 t_28 := (maxOk_max (bc := 268439552) (maxOk_leaf h_t_24 (hf_le 12 rfl)) (maxOk_leaf h_t_27 (hf_le 28 rfl)) rfl)
  have h_t_29 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 269488144 t_29 := (maxOk_max (bc := 269488144) (maxOk_max (bc := 1048592) (maxOk_leaf h_t_19 (hf_le 4 rfl)) (maxOk_leaf h_t_22 (hf_le 20 rfl)) rfl) h_t_28 rfl)
  have h_t_30 : exactVal envT M₀ t_30 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_9 htid_0 htv_lt128 rfl rfl rfl)
  have h_t_31 : ∃ v, exactVal envT M₀ t_31 = some v ∧ FP.ofVal .fp32 v = some (fExt 2) := (hleaf_bare h_t_30 rfl)
  have h_t_32 : exactVal envT M₀ t_32 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_30 htv_lt128 rfl) htv_lt128)
  have h_t_33 : exactVal envT M₀ t_33 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_32 h_t_30 htv_lt128 rfl rfl rfl)
  have h_t_34 : ∃ v, exactVal envT M₀ t_34 = some v ∧ FP.ofVal .fp32 v = some (fExt 18) := (hleaf_bare h_t_33 rfl)
  have h_t_35 : exactVal envT M₀ t_35 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_32 h_t_30 htv_lt128 rfl rfl rfl)
  have h_t_36 : ∃ v, exactVal envT M₀ t_36 = some v ∧ FP.ofVal .fp32 v = some (fExt 10) := (hleaf_bare h_t_35 rfl)
  have h_t_37 : exactVal envT M₀ t_37 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_35 htv_lt128 rfl) htv_lt128)
  have h_t_38 : exactVal envT M₀ t_38 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_37 h_t_35 htv_lt128 rfl rfl rfl)
  have h_t_39 : ∃ v, exactVal envT M₀ t_39 = some v ∧ FP.ofVal .fp32 v = some (fExt 26) := (hleaf_bare h_t_38 rfl)
  have h_t_40 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 67109888 t_40 := (maxOk_max (bc := 67109888) (maxOk_leaf h_t_36 (hf_le 10 rfl)) (maxOk_leaf h_t_39 (hf_le 26 rfl)) rfl)
  have h_t_41 : exactVal envT M₀ t_41 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_32 h_t_30 htv_lt128 rfl rfl rfl)
  have h_t_42 : ∃ v, exactVal envT M₀ t_42 = some v ∧ FP.ofVal .fp32 v = some (fExt 6) := (hleaf_bare h_t_41 rfl)
  have h_t_43 : exactVal envT M₀ t_43 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_41 htv_lt128 rfl) htv_lt128)
  have h_t_44 : exactVal envT M₀ t_44 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_43 h_t_41 htv_lt128 rfl rfl rfl)
  have h_t_45 : ∃ v, exactVal envT M₀ t_45 = some v ∧ FP.ofVal .fp32 v = some (fExt 22) := (hleaf_bare h_t_44 rfl)
  have h_t_46 : exactVal envT M₀ t_46 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_43 h_t_41 htv_lt128 rfl rfl rfl)
  have h_t_47 : ∃ v, exactVal envT M₀ t_47 = some v ∧ FP.ofVal .fp32 v = some (fExt 14) := (hleaf_bare h_t_46 rfl)
  have h_t_48 : exactVal envT M₀ t_48 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_46 htv_lt128 rfl) htv_lt128)
  have h_t_49 : exactVal envT M₀ t_49 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_48 h_t_46 htv_lt128 rfl rfl rfl)
  have h_t_50 : ∃ v, exactVal envT M₀ t_50 = some v ∧ FP.ofVal .fp32 v = some (fExt 30) := (hleaf_bare h_t_49 rfl)
  have h_t_51 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 1073758208 t_51 := (maxOk_max (bc := 1073758208) (maxOk_leaf h_t_47 (hf_le 14 rfl)) (maxOk_leaf h_t_50 (hf_le 30 rfl)) rfl)
  have h_t_52 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 1077952576 t_52 := (maxOk_max (bc := 1077952576) (maxOk_max (bc := 4194368) (maxOk_leaf h_t_42 (hf_le 6 rfl)) (maxOk_leaf h_t_45 (hf_le 22 rfl)) rfl) h_t_51 rfl)
  have h_t_53 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 1145324612 t_53 := (maxOk_max (bc := 1145324612) (maxOk_max (bc := 67372036) (maxOk_max (bc := 262148) (maxOk_leaf h_t_31 (hf_le 2 rfl)) (maxOk_leaf h_t_34 (hf_le 18 rfl)) rfl) h_t_40 rfl) h_t_52 rfl)
  have h_t_54 : exactVal envT M₀ t_54 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_9 htid_0 htv_lt128 rfl rfl rfl)
  have h_t_55 : ∃ v, exactVal envT M₀ t_55 = some v ∧ FP.ofVal .fp32 v = some (fExt 1) := (hleaf_bare h_t_54 rfl)
  have h_t_56 : exactVal envT M₀ t_56 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_54 htv_lt128 rfl) htv_lt128)
  have h_t_57 : exactVal envT M₀ t_57 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_56 h_t_54 htv_lt128 rfl rfl rfl)
  have h_t_58 : ∃ v, exactVal envT M₀ t_58 = some v ∧ FP.ofVal .fp32 v = some (fExt 17) := (hleaf_bare h_t_57 rfl)
  have h_t_59 : exactVal envT M₀ t_59 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_56 h_t_54 htv_lt128 rfl rfl rfl)
  have h_t_60 : ∃ v, exactVal envT M₀ t_60 = some v ∧ FP.ofVal .fp32 v = some (fExt 9) := (hleaf_bare h_t_59 rfl)
  have h_t_61 : exactVal envT M₀ t_61 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_59 htv_lt128 rfl) htv_lt128)
  have h_t_62 : exactVal envT M₀ t_62 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_61 h_t_59 htv_lt128 rfl rfl rfl)
  have h_t_63 : ∃ v, exactVal envT M₀ t_63 = some v ∧ FP.ofVal .fp32 v = some (fExt 25) := (hleaf_bare h_t_62 rfl)
  have h_t_64 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 33554944 t_64 := (maxOk_max (bc := 33554944) (maxOk_leaf h_t_60 (hf_le 9 rfl)) (maxOk_leaf h_t_63 (hf_le 25 rfl)) rfl)
  have h_t_65 : exactVal envT M₀ t_65 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_56 h_t_54 htv_lt128 rfl rfl rfl)
  have h_t_66 : ∃ v, exactVal envT M₀ t_66 = some v ∧ FP.ofVal .fp32 v = some (fExt 5) := (hleaf_bare h_t_65 rfl)
  have h_t_67 : exactVal envT M₀ t_67 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_65 htv_lt128 rfl) htv_lt128)
  have h_t_68 : exactVal envT M₀ t_68 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_67 h_t_65 htv_lt128 rfl rfl rfl)
  have h_t_69 : ∃ v, exactVal envT M₀ t_69 = some v ∧ FP.ofVal .fp32 v = some (fExt 21) := (hleaf_bare h_t_68 rfl)
  have h_t_70 : exactVal envT M₀ t_70 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_67 h_t_65 htv_lt128 rfl rfl rfl)
  have h_t_71 : ∃ v, exactVal envT M₀ t_71 = some v ∧ FP.ofVal .fp32 v = some (fExt 13) := (hleaf_bare h_t_70 rfl)
  have h_t_72 : exactVal envT M₀ t_72 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_70 htv_lt128 rfl) htv_lt128)
  have h_t_73 : exactVal envT M₀ t_73 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_72 h_t_70 htv_lt128 rfl rfl rfl)
  have h_t_74 : ∃ v, exactVal envT M₀ t_74 = some v ∧ FP.ofVal .fp32 v = some (fExt 29) := (hleaf_bare h_t_73 rfl)
  have h_t_75 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 536879104 t_75 := (maxOk_max (bc := 536879104) (maxOk_leaf h_t_71 (hf_le 13 rfl)) (maxOk_leaf h_t_74 (hf_le 29 rfl)) rfl)
  have h_t_76 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 538976288 t_76 := (maxOk_max (bc := 538976288) (maxOk_max (bc := 2097184) (maxOk_leaf h_t_66 (hf_le 5 rfl)) (maxOk_leaf h_t_69 (hf_le 21 rfl)) rfl) h_t_75 rfl)
  have h_t_77 : exactVal envT M₀ t_77 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_56 h_t_54 htv_lt128 rfl rfl rfl)
  have h_t_78 : ∃ v, exactVal envT M₀ t_78 = some v ∧ FP.ofVal .fp32 v = some (fExt 3) := (hleaf_bare h_t_77 rfl)
  have h_t_79 : exactVal envT M₀ t_79 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_77 htv_lt128 rfl) htv_lt128)
  have h_t_80 : exactVal envT M₀ t_80 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_79 h_t_77 htv_lt128 rfl rfl rfl)
  have h_t_81 : ∃ v, exactVal envT M₀ t_81 = some v ∧ FP.ofVal .fp32 v = some (fExt 19) := (hleaf_bare h_t_80 rfl)
  have h_t_82 : exactVal envT M₀ t_82 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_79 h_t_77 htv_lt128 rfl rfl rfl)
  have h_t_83 : ∃ v, exactVal envT M₀ t_83 = some v ∧ FP.ofVal .fp32 v = some (fExt 11) := (hleaf_bare h_t_82 rfl)
  have h_t_84 : exactVal envT M₀ t_84 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_82 htv_lt128 rfl) htv_lt128)
  have h_t_85 : exactVal envT M₀ t_85 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_84 h_t_82 htv_lt128 rfl rfl rfl)
  have h_t_86 : ∃ v, exactVal envT M₀ t_86 = some v ∧ FP.ofVal .fp32 v = some (fExt 27) := (hleaf_bare h_t_85 rfl)
  have h_t_87 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 134219776 t_87 := (maxOk_max (bc := 134219776) (maxOk_leaf h_t_83 (hf_le 11 rfl)) (maxOk_leaf h_t_86 (hf_le 27 rfl)) rfl)
  have h_t_88 : exactVal envT M₀ t_88 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_79 h_t_77 htv_lt128 rfl rfl rfl)
  have h_t_89 : ∃ v, exactVal envT M₀ t_89 = some v ∧ FP.ofVal .fp32 v = some (fExt 7) := (hleaf_bare h_t_88 rfl)
  have h_t_90 : exactVal envT M₀ t_90 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_88 htv_lt128 rfl) htv_lt128)
  have h_t_91 : exactVal envT M₀ t_91 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_90 h_t_88 htv_lt128 rfl rfl rfl)
  have h_t_92 : ∃ v, exactVal envT M₀ t_92 = some v ∧ FP.ofVal .fp32 v = some (fExt 23) := (hleaf_bare h_t_91 rfl)
  have h_t_93 : exactVal envT M₀ t_93 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_90 h_t_88 htv_lt128 rfl rfl rfl)
  have h_t_94 : ∃ v, exactVal envT M₀ t_94 = some v ∧ FP.ofVal .fp32 v = some (fExt 15) := (hleaf_bare h_t_93 rfl)
  have h_t_95 : exactVal envT M₀ t_95 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_93 htv_lt128 rfl) htv_lt128)
  have h_t_96 : exactVal envT M₀ t_96 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_95 h_t_93 htv_lt128 rfl rfl rfl)
  have h_t_97 : ∃ v, exactVal envT M₀ t_97 = some v ∧ FP.ofVal .fp32 v = some (fExt 31) := (hleaf_bare h_t_96 rfl)
  have h_t_98 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 2147516416 t_98 := (maxOk_max (bc := 2147516416) (maxOk_leaf h_t_94 (hf_le 15 rfl)) (maxOk_leaf h_t_97 (hf_le 31 rfl)) rfl)
  have h_t_99 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 2155905152 t_99 := (maxOk_max (bc := 2155905152) (maxOk_max (bc := 8388736) (maxOk_leaf h_t_89 (hf_le 7 rfl)) (maxOk_leaf h_t_92 (hf_le 23 rfl)) rfl) h_t_98 rfl)
  have h_t_100 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 2290649224 t_100 := (maxOk_max (bc := 2290649224) (maxOk_max (bc := 134744072) (maxOk_max (bc := 524296) (maxOk_leaf h_t_78 (hf_le 3 rfl)) (maxOk_leaf h_t_81 (hf_le 19 rfl)) rfl) h_t_87 rfl) h_t_99 rfl)
  have h_t_101 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 2863311530 t_101 := (maxOk_max (bc := 2863311530) (maxOk_max (bc := 572662306) (maxOk_max (bc := 33686018) (maxOk_max (bc := 131074) (maxOk_leaf h_t_55 (hf_le 1 rfl)) (maxOk_leaf h_t_58 (hf_le 17 rfl)) rfl) h_t_64 rfl) h_t_76 rfl) h_t_100 rfl)
  have h_t_102 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_102 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 286331153) (maxOk_max (bc := 16843009) (maxOk_max (bc := 65537) (maxOk_leaf h_t_7 (hf_le 0 rfl)) (maxOk_leaf h_t_11 (hf_le 16 rfl)) rfl) h_t_17 rfl) h_t_29 rfl) h_t_53 rfl) h_t_101 rfl)
  have h_t_103 : ∃ v, exactVal envT M₀ t_103 = some v ∧ FP.ofVal .fp32 v = some (m : ExtReal ℝ) := (maxOk_msafe_fin (M := 32) h_t_102 hf_att rfl)
  have h_t_104 : exactVal envT M₀ t_104 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_10 htv_lt128 rfl) htv_lt128)
  have h_t_105 : exactVal envT M₀ t_105 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_104 h_t_10 htv_lt128 rfl rfl rfl)
  have h_t_106 : exactVal envT M₀ t_106 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_104 h_t_10 htv_lt128 rfl rfl rfl)
  have h_t_107 : exactVal envT M₀ t_107 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_106 htv_lt128 rfl) htv_lt128)
  have h_t_108 : exactVal envT M₀ t_108 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_107 h_t_106 htv_lt128 rfl rfl rfl)
  have h_t_109 : exactVal envT M₀ t_109 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_104 h_t_10 htv_lt128 rfl rfl rfl)
  have h_t_110 : exactVal envT M₀ t_110 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_109 htv_lt128 rfl) htv_lt128)
  have h_t_111 : exactVal envT M₀ t_111 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_110 h_t_109 htv_lt128 rfl rfl rfl)
  have h_t_112 : exactVal envT M₀ t_112 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_110 h_t_109 htv_lt128 rfl rfl rfl)
  have h_t_113 : exactVal envT M₀ t_113 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_112 htv_lt128 rfl) htv_lt128)
  have h_t_114 : exactVal envT M₀ t_114 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_113 h_t_112 htv_lt128 rfl rfl rfl)
  have h_t_115 : exactVal envT M₀ t_115 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_104 h_t_10 htv_lt128 rfl rfl rfl)
  have h_t_116 : exactVal envT M₀ t_116 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_115 htv_lt128 rfl) htv_lt128)
  have h_t_117 : exactVal envT M₀ t_117 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_116 h_t_115 htv_lt128 rfl rfl rfl)
  have h_t_118 : exactVal envT M₀ t_118 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_116 h_t_115 htv_lt128 rfl rfl rfl)
  have h_t_119 : exactVal envT M₀ t_119 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_118 htv_lt128 rfl) htv_lt128)
  have h_t_120 : exactVal envT M₀ t_120 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_119 h_t_118 htv_lt128 rfl rfl rfl)
  have h_t_121 : exactVal envT M₀ t_121 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_116 h_t_115 htv_lt128 rfl rfl rfl)
  have h_t_122 : exactVal envT M₀ t_122 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_121 htv_lt128 rfl) htv_lt128)
  have h_t_123 : exactVal envT M₀ t_123 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_122 h_t_121 htv_lt128 rfl rfl rfl)
  have h_t_124 : exactVal envT M₀ t_124 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_122 h_t_121 htv_lt128 rfl rfl rfl)
  have h_t_125 : exactVal envT M₀ t_125 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_124 htv_lt128 rfl) htv_lt128)
  have h_t_126 : exactVal envT M₀ t_126 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_125 h_t_124 htv_lt128 rfl rfl rfl)
  have h_t_127 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_127 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 286331153) (maxOk_max (bc := 16843009) (maxOk_max (bc := 65537) (maxOk_leaf h_t_11 (hf_le 16 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 0) h_t_104 h_t_10 htv_lt128 rfl rfl rfl) rfl) (hf_le 0 rfl)) rfl) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_105 rfl) (hf_le 24 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 8) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_105 htv_lt128 rfl) htv_lt128) h_t_105 htv_lt128 rfl rfl rfl) rfl) (hf_le 8 rfl)) rfl) rfl) (maxOk_max (bc := 269488144) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_106 rfl) (hf_le 20 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 4) h_t_107 h_t_106 htv_lt128 rfl rfl rfl) rfl) (hf_le 4 rfl)) rfl) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_108 rfl) (hf_le 28 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 12) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_108 htv_lt128 rfl) htv_lt128) h_t_108 htv_lt128 rfl rfl rfl) rfl) (hf_le 12 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 67372036) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_109 rfl) (hf_le 18 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 2) h_t_110 h_t_109 htv_lt128 rfl rfl rfl) rfl) (hf_le 2 rfl)) rfl) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_111 rfl) (hf_le 26 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 10) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_111 htv_lt128 rfl) htv_lt128) h_t_111 htv_lt128 rfl rfl rfl) rfl) (hf_le 10 rfl)) rfl) rfl) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_112 rfl) (hf_le 22 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 6) h_t_113 h_t_112 htv_lt128 rfl rfl rfl) rfl) (hf_le 6 rfl)) rfl) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_114 rfl) (hf_le 30 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 14) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_114 htv_lt128 rfl) htv_lt128) h_t_114 htv_lt128 rfl rfl rfl) rfl) (hf_le 14 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 572662306) (maxOk_max (bc := 33686018) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_115 rfl) (hf_le 17 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 1) h_t_116 h_t_115 htv_lt128 rfl rfl rfl) rfl) (hf_le 1 rfl)) rfl) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_117 rfl) (hf_le 25 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 9) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_117 htv_lt128 rfl) htv_lt128) h_t_117 htv_lt128 rfl rfl rfl) rfl) (hf_le 9 rfl)) rfl) rfl) (maxOk_max (bc := 538976288) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_118 rfl) (hf_le 21 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 5) h_t_119 h_t_118 htv_lt128 rfl rfl rfl) rfl) (hf_le 5 rfl)) rfl) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_120 rfl) (hf_le 29 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 13) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_120 htv_lt128 rfl) htv_lt128) h_t_120 htv_lt128 rfl rfl rfl) rfl) (hf_le 13 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 134744072) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_121 rfl) (hf_le 19 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 3) h_t_122 h_t_121 htv_lt128 rfl rfl rfl) rfl) (hf_le 3 rfl)) rfl) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_123 rfl) (hf_le 27 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 11) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_123 htv_lt128 rfl) htv_lt128) h_t_123 htv_lt128 rfl rfl rfl) rfl) (hf_le 11 rfl)) rfl) rfl) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_124 rfl) (hf_le 23 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 7) h_t_125 h_t_124 htv_lt128 rfl rfl rfl) rfl) (hf_le 7 rfl)) rfl) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_126 rfl) (hf_le 31 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 15) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_126 htv_lt128 rfl) htv_lt128) h_t_126 htv_lt128 rfl rfl rfl) rfl) (hf_le 15 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_8 h_t_9 h_t_102 h_t_10 h_t_104 h_t_105 h_t_106 h_t_107 h_t_108 h_t_109 h_t_110 h_t_111 h_t_112 h_t_113 h_t_114 h_t_115 h_t_116 h_t_117 h_t_118 h_t_119 h_t_120 h_t_121 h_t_122 h_t_123 h_t_124 h_t_125 h_t_126
  have h_t_128 : exactVal envT M₀ t_128 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_14 h_t_12 htv_lt128 rfl rfl rfl)
  have h_t_129 : exactVal envT M₀ t_129 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_14 h_t_12 htv_lt128 rfl rfl rfl)
  have h_t_130 : exactVal envT M₀ t_130 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_129 htv_lt128 rfl) htv_lt128)
  have h_t_131 : exactVal envT M₀ t_131 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_130 h_t_129 htv_lt128 rfl rfl rfl)
  have h_t_132 : exactVal envT M₀ t_132 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_14 h_t_12 htv_lt128 rfl rfl rfl)
  have h_t_133 : exactVal envT M₀ t_133 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_132 htv_lt128 rfl) htv_lt128)
  have h_t_134 : exactVal envT M₀ t_134 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_133 h_t_132 htv_lt128 rfl rfl rfl)
  have h_t_135 : exactVal envT M₀ t_135 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_133 h_t_132 htv_lt128 rfl rfl rfl)
  have h_t_136 : exactVal envT M₀ t_136 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_135 htv_lt128 rfl) htv_lt128)
  have h_t_137 : exactVal envT M₀ t_137 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_136 h_t_135 htv_lt128 rfl rfl rfl)
  have h_t_138 : exactVal envT M₀ t_138 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_14 h_t_12 htv_lt128 rfl rfl rfl)
  have h_t_139 : exactVal envT M₀ t_139 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_138 htv_lt128 rfl) htv_lt128)
  have h_t_140 : exactVal envT M₀ t_140 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_139 h_t_138 htv_lt128 rfl rfl rfl)
  have h_t_141 : exactVal envT M₀ t_141 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_139 h_t_138 htv_lt128 rfl rfl rfl)
  have h_t_142 : exactVal envT M₀ t_142 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_141 htv_lt128 rfl) htv_lt128)
  have h_t_143 : exactVal envT M₀ t_143 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_142 h_t_141 htv_lt128 rfl rfl rfl)
  have h_t_144 : exactVal envT M₀ t_144 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_139 h_t_138 htv_lt128 rfl rfl rfl)
  have h_t_145 : exactVal envT M₀ t_145 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_144 htv_lt128 rfl) htv_lt128)
  have h_t_146 : exactVal envT M₀ t_146 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_145 h_t_144 htv_lt128 rfl rfl rfl)
  have h_t_147 : exactVal envT M₀ t_147 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_145 h_t_144 htv_lt128 rfl rfl rfl)
  have h_t_148 : exactVal envT M₀ t_148 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_147 htv_lt128 rfl) htv_lt128)
  have h_t_149 : exactVal envT M₀ t_149 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_148 h_t_147 htv_lt128 rfl rfl rfl)
  have h_t_150 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_150 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 286331153) (maxOk_max (bc := 16843009) h_t_17 (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_128 rfl) (hf_le 0 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 16) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_128 htv_lt128 rfl) htv_lt128) h_t_128 htv_lt128 rfl rfl rfl) rfl) (hf_le 16 rfl)) rfl) rfl) (maxOk_max (bc := 269488144) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_129 rfl) (hf_le 12 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 28) h_t_130 h_t_129 htv_lt128 rfl rfl rfl) rfl) (hf_le 28 rfl)) rfl) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_131 rfl) (hf_le 4 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 20) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_131 htv_lt128 rfl) htv_lt128) h_t_131 htv_lt128 rfl rfl rfl) rfl) (hf_le 20 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 67372036) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_132 rfl) (hf_le 10 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 26) h_t_133 h_t_132 htv_lt128 rfl rfl rfl) rfl) (hf_le 26 rfl)) rfl) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_134 rfl) (hf_le 2 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 18) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_134 htv_lt128 rfl) htv_lt128) h_t_134 htv_lt128 rfl rfl rfl) rfl) (hf_le 18 rfl)) rfl) rfl) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_135 rfl) (hf_le 14 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 30) h_t_136 h_t_135 htv_lt128 rfl rfl rfl) rfl) (hf_le 30 rfl)) rfl) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_137 rfl) (hf_le 6 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 22) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_137 htv_lt128 rfl) htv_lt128) h_t_137 htv_lt128 rfl rfl rfl) rfl) (hf_le 22 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 572662306) (maxOk_max (bc := 33686018) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_138 rfl) (hf_le 9 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 25) h_t_139 h_t_138 htv_lt128 rfl rfl rfl) rfl) (hf_le 25 rfl)) rfl) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_140 rfl) (hf_le 1 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 17) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_140 htv_lt128 rfl) htv_lt128) h_t_140 htv_lt128 rfl rfl rfl) rfl) (hf_le 17 rfl)) rfl) rfl) (maxOk_max (bc := 538976288) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_141 rfl) (hf_le 13 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 29) h_t_142 h_t_141 htv_lt128 rfl rfl rfl) rfl) (hf_le 29 rfl)) rfl) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_143 rfl) (hf_le 5 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 21) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_143 htv_lt128 rfl) htv_lt128) h_t_143 htv_lt128 rfl rfl rfl) rfl) (hf_le 21 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 134744072) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_144 rfl) (hf_le 11 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 27) h_t_145 h_t_144 htv_lt128 rfl rfl rfl) rfl) (hf_le 27 rfl)) rfl) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_146 rfl) (hf_le 3 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 19) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_146 htv_lt128 rfl) htv_lt128) h_t_146 htv_lt128 rfl rfl rfl) rfl) (hf_le 19 rfl)) rfl) rfl) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_147 rfl) (hf_le 15 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 31) h_t_148 h_t_147 htv_lt128 rfl rfl rfl) rfl) (hf_le 31 rfl)) rfl) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_149 rfl) (hf_le 7 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 23) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_149 htv_lt128 rfl) htv_lt128) h_t_149 htv_lt128 rfl rfl rfl) rfl) (hf_le 23 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_12 h_t_14 h_t_17 h_t_128 h_t_129 h_t_130 h_t_131 h_t_132 h_t_133 h_t_134 h_t_135 h_t_136 h_t_137 h_t_138 h_t_139 h_t_140 h_t_141 h_t_142 h_t_143 h_t_144 h_t_145 h_t_146 h_t_147 h_t_148 h_t_149
  have h_t_151 : exactVal envT M₀ t_151 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_15 htv_lt128 rfl) htv_lt128)
  have h_t_152 : exactVal envT M₀ t_152 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_151 h_t_15 htv_lt128 rfl rfl rfl)
  have h_t_153 : exactVal envT M₀ t_153 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_151 h_t_15 htv_lt128 rfl rfl rfl)
  have h_t_154 : exactVal envT M₀ t_154 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_153 htv_lt128 rfl) htv_lt128)
  have h_t_155 : exactVal envT M₀ t_155 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_154 h_t_153 htv_lt128 rfl rfl rfl)
  have h_t_156 : exactVal envT M₀ t_156 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_151 h_t_15 htv_lt128 rfl rfl rfl)
  have h_t_157 : exactVal envT M₀ t_157 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_156 htv_lt128 rfl) htv_lt128)
  have h_t_158 : exactVal envT M₀ t_158 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_157 h_t_156 htv_lt128 rfl rfl rfl)
  have h_t_159 : exactVal envT M₀ t_159 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_157 h_t_156 htv_lt128 rfl rfl rfl)
  have h_t_160 : exactVal envT M₀ t_160 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_159 htv_lt128 rfl) htv_lt128)
  have h_t_161 : exactVal envT M₀ t_161 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_160 h_t_159 htv_lt128 rfl rfl rfl)
  have h_t_162 : exactVal envT M₀ t_162 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_151 h_t_15 htv_lt128 rfl rfl rfl)
  have h_t_163 : exactVal envT M₀ t_163 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_162 htv_lt128 rfl) htv_lt128)
  have h_t_164 : exactVal envT M₀ t_164 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_163 h_t_162 htv_lt128 rfl rfl rfl)
  have h_t_165 : exactVal envT M₀ t_165 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_163 h_t_162 htv_lt128 rfl rfl rfl)
  have h_t_166 : exactVal envT M₀ t_166 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_165 htv_lt128 rfl) htv_lt128)
  have h_t_167 : exactVal envT M₀ t_167 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_166 h_t_165 htv_lt128 rfl rfl rfl)
  have h_t_168 : exactVal envT M₀ t_168 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_163 h_t_162 htv_lt128 rfl rfl rfl)
  have h_t_169 : exactVal envT M₀ t_169 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_168 htv_lt128 rfl) htv_lt128)
  have h_t_170 : exactVal envT M₀ t_170 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_169 h_t_168 htv_lt128 rfl rfl rfl)
  have h_t_171 : exactVal envT M₀ t_171 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_169 h_t_168 htv_lt128 rfl rfl rfl)
  have h_t_172 : exactVal envT M₀ t_172 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_171 htv_lt128 rfl) htv_lt128)
  have h_t_173 : exactVal envT M₀ t_173 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_172 h_t_171 htv_lt128 rfl rfl rfl)
  have h_t_174 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_174 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 286331153) (maxOk_max (bc := 16843009) (maxOk_max (bc := 16777472) (maxOk_leaf h_t_16 (hf_le 24 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 8) h_t_151 h_t_15 htv_lt128 rfl rfl rfl) rfl) (hf_le 8 rfl)) rfl) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_152 rfl) (hf_le 16 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 0) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_152 htv_lt128 rfl) htv_lt128) h_t_152 htv_lt128 rfl rfl rfl) rfl) (hf_le 0 rfl)) rfl) rfl) (maxOk_max (bc := 269488144) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_153 rfl) (hf_le 28 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 12) h_t_154 h_t_153 htv_lt128 rfl rfl rfl) rfl) (hf_le 12 rfl)) rfl) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_155 rfl) (hf_le 20 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 4) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_155 htv_lt128 rfl) htv_lt128) h_t_155 htv_lt128 rfl rfl rfl) rfl) (hf_le 4 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 67372036) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_156 rfl) (hf_le 26 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 10) h_t_157 h_t_156 htv_lt128 rfl rfl rfl) rfl) (hf_le 10 rfl)) rfl) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_158 rfl) (hf_le 18 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 2) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_158 htv_lt128 rfl) htv_lt128) h_t_158 htv_lt128 rfl rfl rfl) rfl) (hf_le 2 rfl)) rfl) rfl) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_159 rfl) (hf_le 30 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 14) h_t_160 h_t_159 htv_lt128 rfl rfl rfl) rfl) (hf_le 14 rfl)) rfl) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_161 rfl) (hf_le 22 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 6) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_161 htv_lt128 rfl) htv_lt128) h_t_161 htv_lt128 rfl rfl rfl) rfl) (hf_le 6 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 572662306) (maxOk_max (bc := 33686018) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_162 rfl) (hf_le 25 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 9) h_t_163 h_t_162 htv_lt128 rfl rfl rfl) rfl) (hf_le 9 rfl)) rfl) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_164 rfl) (hf_le 17 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 1) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_164 htv_lt128 rfl) htv_lt128) h_t_164 htv_lt128 rfl rfl rfl) rfl) (hf_le 1 rfl)) rfl) rfl) (maxOk_max (bc := 538976288) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_165 rfl) (hf_le 29 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 13) h_t_166 h_t_165 htv_lt128 rfl rfl rfl) rfl) (hf_le 13 rfl)) rfl) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_167 rfl) (hf_le 21 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 5) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_167 htv_lt128 rfl) htv_lt128) h_t_167 htv_lt128 rfl rfl rfl) rfl) (hf_le 5 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 134744072) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_168 rfl) (hf_le 27 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 11) h_t_169 h_t_168 htv_lt128 rfl rfl rfl) rfl) (hf_le 11 rfl)) rfl) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_170 rfl) (hf_le 19 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 3) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_170 htv_lt128 rfl) htv_lt128) h_t_170 htv_lt128 rfl rfl rfl) rfl) (hf_le 3 rfl)) rfl) rfl) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_171 rfl) (hf_le 31 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 15) h_t_172 h_t_171 htv_lt128 rfl rfl rfl) rfl) (hf_le 15 rfl)) rfl) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_173 rfl) (hf_le 23 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 7) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_173 htv_lt128 rfl) htv_lt128) h_t_173 htv_lt128 rfl rfl rfl) rfl) (hf_le 7 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_15 h_t_151 h_t_152 h_t_153 h_t_154 h_t_155 h_t_156 h_t_157 h_t_158 h_t_159 h_t_160 h_t_161 h_t_162 h_t_163 h_t_164 h_t_165 h_t_166 h_t_167 h_t_168 h_t_169 h_t_170 h_t_171 h_t_172 h_t_173
  have h_t_175 : exactVal envT M₀ t_175 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_20 h_t_18 htv_lt128 rfl rfl rfl)
  have h_t_176 : exactVal envT M₀ t_176 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_175 htv_lt128 rfl) htv_lt128)
  have h_t_177 : exactVal envT M₀ t_177 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_176 h_t_175 htv_lt128 rfl rfl rfl)
  have h_t_178 : exactVal envT M₀ t_178 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_20 h_t_18 htv_lt128 rfl rfl rfl)
  have h_t_179 : exactVal envT M₀ t_179 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_178 htv_lt128 rfl) htv_lt128)
  have h_t_180 : exactVal envT M₀ t_180 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_179 h_t_178 htv_lt128 rfl rfl rfl)
  have h_t_181 : exactVal envT M₀ t_181 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_179 h_t_178 htv_lt128 rfl rfl rfl)
  have h_t_182 : exactVal envT M₀ t_182 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_181 htv_lt128 rfl) htv_lt128)
  have h_t_183 : exactVal envT M₀ t_183 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_182 h_t_181 htv_lt128 rfl rfl rfl)
  have h_t_184 : exactVal envT M₀ t_184 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_20 h_t_18 htv_lt128 rfl rfl rfl)
  have h_t_185 : exactVal envT M₀ t_185 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_184 htv_lt128 rfl) htv_lt128)
  have h_t_186 : exactVal envT M₀ t_186 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_185 h_t_184 htv_lt128 rfl rfl rfl)
  have h_t_187 : exactVal envT M₀ t_187 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_185 h_t_184 htv_lt128 rfl rfl rfl)
  have h_t_188 : exactVal envT M₀ t_188 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_187 htv_lt128 rfl) htv_lt128)
  have h_t_189 : exactVal envT M₀ t_189 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_188 h_t_187 htv_lt128 rfl rfl rfl)
  have h_t_190 : exactVal envT M₀ t_190 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_185 h_t_184 htv_lt128 rfl rfl rfl)
  have h_t_191 : exactVal envT M₀ t_191 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_190 htv_lt128 rfl) htv_lt128)
  have h_t_192 : exactVal envT M₀ t_192 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_191 h_t_190 htv_lt128 rfl rfl rfl)
  have h_t_193 : exactVal envT M₀ t_193 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_191 h_t_190 htv_lt128 rfl rfl rfl)
  have h_t_194 : exactVal envT M₀ t_194 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_193 htv_lt128 rfl) htv_lt128)
  have h_t_195 : exactVal envT M₀ t_195 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_194 h_t_193 htv_lt128 rfl rfl rfl)
  have h_t_196 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_196 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 286331153) h_t_29 (maxOk_max (bc := 16843009) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_175 rfl) (hf_le 0 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 16) h_t_176 h_t_175 htv_lt128 rfl rfl rfl) rfl) (hf_le 16 rfl)) rfl) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_177 rfl) (hf_le 8 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 24) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_177 htv_lt128 rfl) htv_lt128) h_t_177 htv_lt128 rfl rfl rfl) rfl) (hf_le 24 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_178 rfl) (hf_le 6 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 22) h_t_179 h_t_178 htv_lt128 rfl rfl rfl) rfl) (hf_le 22 rfl)) rfl) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_180 rfl) (hf_le 14 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 30) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_180 htv_lt128 rfl) htv_lt128) h_t_180 htv_lt128 rfl rfl rfl) rfl) (hf_le 30 rfl)) rfl) rfl) (maxOk_max (bc := 67372036) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_181 rfl) (hf_le 2 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 18) h_t_182 h_t_181 htv_lt128 rfl rfl rfl) rfl) (hf_le 18 rfl)) rfl) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_183 rfl) (hf_le 10 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 26) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_183 htv_lt128 rfl) htv_lt128) h_t_183 htv_lt128 rfl rfl rfl) rfl) (hf_le 26 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 572662306) (maxOk_max (bc := 538976288) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_184 rfl) (hf_le 5 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 21) h_t_185 h_t_184 htv_lt128 rfl rfl rfl) rfl) (hf_le 21 rfl)) rfl) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_186 rfl) (hf_le 13 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 29) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_186 htv_lt128 rfl) htv_lt128) h_t_186 htv_lt128 rfl rfl rfl) rfl) (hf_le 29 rfl)) rfl) rfl) (maxOk_max (bc := 33686018) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_187 rfl) (hf_le 1 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 17) h_t_188 h_t_187 htv_lt128 rfl rfl rfl) rfl) (hf_le 17 rfl)) rfl) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_189 rfl) (hf_le 9 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 25) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_189 htv_lt128 rfl) htv_lt128) h_t_189 htv_lt128 rfl rfl rfl) rfl) (hf_le 25 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_190 rfl) (hf_le 7 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 23) h_t_191 h_t_190 htv_lt128 rfl rfl rfl) rfl) (hf_le 23 rfl)) rfl) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_192 rfl) (hf_le 15 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 31) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_192 htv_lt128 rfl) htv_lt128) h_t_192 htv_lt128 rfl rfl rfl) rfl) (hf_le 31 rfl)) rfl) rfl) (maxOk_max (bc := 134744072) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_193 rfl) (hf_le 3 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 19) h_t_194 h_t_193 htv_lt128 rfl rfl rfl) rfl) (hf_le 19 rfl)) rfl) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_195 rfl) (hf_le 11 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 27) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_195 htv_lt128 rfl) htv_lt128) h_t_195 htv_lt128 rfl rfl rfl) rfl) (hf_le 27 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_18 h_t_20 h_t_29 h_t_175 h_t_176 h_t_177 h_t_178 h_t_179 h_t_180 h_t_181 h_t_182 h_t_183 h_t_184 h_t_185 h_t_186 h_t_187 h_t_188 h_t_189 h_t_190 h_t_191 h_t_192 h_t_193 h_t_194 h_t_195
  have h_t_197 : exactVal envT M₀ t_197 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_21 htv_lt128 rfl) htv_lt128)
  have h_t_198 : exactVal envT M₀ t_198 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_197 h_t_21 htv_lt128 rfl rfl rfl)
  have h_t_199 : exactVal envT M₀ t_199 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_197 h_t_21 htv_lt128 rfl rfl rfl)
  have h_t_200 : exactVal envT M₀ t_200 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_199 htv_lt128 rfl) htv_lt128)
  have h_t_201 : exactVal envT M₀ t_201 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_200 h_t_199 htv_lt128 rfl rfl rfl)
  have h_t_202 : exactVal envT M₀ t_202 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_197 h_t_21 htv_lt128 rfl rfl rfl)
  have h_t_203 : exactVal envT M₀ t_203 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_202 htv_lt128 rfl) htv_lt128)
  have h_t_204 : exactVal envT M₀ t_204 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_203 h_t_202 htv_lt128 rfl rfl rfl)
  have h_t_205 : exactVal envT M₀ t_205 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_203 h_t_202 htv_lt128 rfl rfl rfl)
  have h_t_206 : exactVal envT M₀ t_206 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_205 htv_lt128 rfl) htv_lt128)
  have h_t_207 : exactVal envT M₀ t_207 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_206 h_t_205 htv_lt128 rfl rfl rfl)
  have h_t_208 : exactVal envT M₀ t_208 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_197 h_t_21 htv_lt128 rfl rfl rfl)
  have h_t_209 : exactVal envT M₀ t_209 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_208 htv_lt128 rfl) htv_lt128)
  have h_t_210 : exactVal envT M₀ t_210 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_209 h_t_208 htv_lt128 rfl rfl rfl)
  have h_t_211 : exactVal envT M₀ t_211 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_209 h_t_208 htv_lt128 rfl rfl rfl)
  have h_t_212 : exactVal envT M₀ t_212 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_211 htv_lt128 rfl) htv_lt128)
  have h_t_213 : exactVal envT M₀ t_213 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_212 h_t_211 htv_lt128 rfl rfl rfl)
  have h_t_214 : exactVal envT M₀ t_214 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_209 h_t_208 htv_lt128 rfl rfl rfl)
  have h_t_215 : exactVal envT M₀ t_215 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_214 htv_lt128 rfl) htv_lt128)
  have h_t_216 : exactVal envT M₀ t_216 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_215 h_t_214 htv_lt128 rfl rfl rfl)
  have h_t_217 : exactVal envT M₀ t_217 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_215 h_t_214 htv_lt128 rfl rfl rfl)
  have h_t_218 : exactVal envT M₀ t_218 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_217 htv_lt128 rfl) htv_lt128)
  have h_t_219 : exactVal envT M₀ t_219 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_218 h_t_217 htv_lt128 rfl rfl rfl)
  have h_t_220 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_220 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 286331153) (maxOk_max (bc := 269488144) (maxOk_max (bc := 1048592) (maxOk_leaf h_t_22 (hf_le 20 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 4) h_t_197 h_t_21 htv_lt128 rfl rfl rfl) rfl) (hf_le 4 rfl)) rfl) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_198 rfl) (hf_le 28 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 12) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_198 htv_lt128 rfl) htv_lt128) h_t_198 htv_lt128 rfl rfl rfl) rfl) (hf_le 12 rfl)) rfl) rfl) (maxOk_max (bc := 16843009) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_199 rfl) (hf_le 16 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 0) h_t_200 h_t_199 htv_lt128 rfl rfl rfl) rfl) (hf_le 0 rfl)) rfl) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_201 rfl) (hf_le 24 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 8) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_201 htv_lt128 rfl) htv_lt128) h_t_201 htv_lt128 rfl rfl rfl) rfl) (hf_le 8 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_202 rfl) (hf_le 22 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 6) h_t_203 h_t_202 htv_lt128 rfl rfl rfl) rfl) (hf_le 6 rfl)) rfl) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_204 rfl) (hf_le 30 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 14) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_204 htv_lt128 rfl) htv_lt128) h_t_204 htv_lt128 rfl rfl rfl) rfl) (hf_le 14 rfl)) rfl) rfl) (maxOk_max (bc := 67372036) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_205 rfl) (hf_le 18 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 2) h_t_206 h_t_205 htv_lt128 rfl rfl rfl) rfl) (hf_le 2 rfl)) rfl) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_207 rfl) (hf_le 26 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 10) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_207 htv_lt128 rfl) htv_lt128) h_t_207 htv_lt128 rfl rfl rfl) rfl) (hf_le 10 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 572662306) (maxOk_max (bc := 538976288) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_208 rfl) (hf_le 21 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 5) h_t_209 h_t_208 htv_lt128 rfl rfl rfl) rfl) (hf_le 5 rfl)) rfl) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_210 rfl) (hf_le 29 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 13) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_210 htv_lt128 rfl) htv_lt128) h_t_210 htv_lt128 rfl rfl rfl) rfl) (hf_le 13 rfl)) rfl) rfl) (maxOk_max (bc := 33686018) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_211 rfl) (hf_le 17 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 1) h_t_212 h_t_211 htv_lt128 rfl rfl rfl) rfl) (hf_le 1 rfl)) rfl) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_213 rfl) (hf_le 25 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 9) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_213 htv_lt128 rfl) htv_lt128) h_t_213 htv_lt128 rfl rfl rfl) rfl) (hf_le 9 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_214 rfl) (hf_le 23 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 7) h_t_215 h_t_214 htv_lt128 rfl rfl rfl) rfl) (hf_le 7 rfl)) rfl) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_216 rfl) (hf_le 31 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 15) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_216 htv_lt128 rfl) htv_lt128) h_t_216 htv_lt128 rfl rfl rfl) rfl) (hf_le 15 rfl)) rfl) rfl) (maxOk_max (bc := 134744072) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_217 rfl) (hf_le 19 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 3) h_t_218 h_t_217 htv_lt128 rfl rfl rfl) rfl) (hf_le 3 rfl)) rfl) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_219 rfl) (hf_le 27 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 11) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_219 htv_lt128 rfl) htv_lt128) h_t_219 htv_lt128 rfl rfl rfl) rfl) (hf_le 11 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_21 h_t_197 h_t_198 h_t_199 h_t_200 h_t_201 h_t_202 h_t_203 h_t_204 h_t_205 h_t_206 h_t_207 h_t_208 h_t_209 h_t_210 h_t_211 h_t_212 h_t_213 h_t_214 h_t_215 h_t_216 h_t_217 h_t_218 h_t_219
  have h_t_221 : exactVal envT M₀ t_221 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_25 h_t_23 htv_lt128 rfl rfl rfl)
  have h_t_222 : exactVal envT M₀ t_222 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_25 h_t_23 htv_lt128 rfl rfl rfl)
  have h_t_223 : exactVal envT M₀ t_223 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_222 htv_lt128 rfl) htv_lt128)
  have h_t_224 : exactVal envT M₀ t_224 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_223 h_t_222 htv_lt128 rfl rfl rfl)
  have h_t_225 : exactVal envT M₀ t_225 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_25 h_t_23 htv_lt128 rfl rfl rfl)
  have h_t_226 : exactVal envT M₀ t_226 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_225 htv_lt128 rfl) htv_lt128)
  have h_t_227 : exactVal envT M₀ t_227 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_226 h_t_225 htv_lt128 rfl rfl rfl)
  have h_t_228 : exactVal envT M₀ t_228 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_226 h_t_225 htv_lt128 rfl rfl rfl)
  have h_t_229 : exactVal envT M₀ t_229 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_228 htv_lt128 rfl) htv_lt128)
  have h_t_230 : exactVal envT M₀ t_230 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_229 h_t_228 htv_lt128 rfl rfl rfl)
  have h_t_231 : exactVal envT M₀ t_231 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_25 h_t_23 htv_lt128 rfl rfl rfl)
  have h_t_232 : exactVal envT M₀ t_232 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_231 htv_lt128 rfl) htv_lt128)
  have h_t_233 : exactVal envT M₀ t_233 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_232 h_t_231 htv_lt128 rfl rfl rfl)
  have h_t_234 : exactVal envT M₀ t_234 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_232 h_t_231 htv_lt128 rfl rfl rfl)
  have h_t_235 : exactVal envT M₀ t_235 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_234 htv_lt128 rfl) htv_lt128)
  have h_t_236 : exactVal envT M₀ t_236 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_235 h_t_234 htv_lt128 rfl rfl rfl)
  have h_t_237 : exactVal envT M₀ t_237 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_232 h_t_231 htv_lt128 rfl rfl rfl)
  have h_t_238 : exactVal envT M₀ t_238 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_237 htv_lt128 rfl) htv_lt128)
  have h_t_239 : exactVal envT M₀ t_239 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_238 h_t_237 htv_lt128 rfl rfl rfl)
  have h_t_240 : exactVal envT M₀ t_240 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_238 h_t_237 htv_lt128 rfl rfl rfl)
  have h_t_241 : exactVal envT M₀ t_241 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_240 htv_lt128 rfl) htv_lt128)
  have h_t_242 : exactVal envT M₀ t_242 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_241 h_t_240 htv_lt128 rfl rfl rfl)
  have h_t_243 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_243 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 286331153) (maxOk_max (bc := 269488144) h_t_28 (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_221 rfl) (hf_le 4 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 20) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_221 htv_lt128 rfl) htv_lt128) h_t_221 htv_lt128 rfl rfl rfl) rfl) (hf_le 20 rfl)) rfl) rfl) (maxOk_max (bc := 16843009) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_222 rfl) (hf_le 8 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 24) h_t_223 h_t_222 htv_lt128 rfl rfl rfl) rfl) (hf_le 24 rfl)) rfl) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_224 rfl) (hf_le 0 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 16) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_224 htv_lt128 rfl) htv_lt128) h_t_224 htv_lt128 rfl rfl rfl) rfl) (hf_le 16 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_225 rfl) (hf_le 14 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 30) h_t_226 h_t_225 htv_lt128 rfl rfl rfl) rfl) (hf_le 30 rfl)) rfl) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_227 rfl) (hf_le 6 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 22) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_227 htv_lt128 rfl) htv_lt128) h_t_227 htv_lt128 rfl rfl rfl) rfl) (hf_le 22 rfl)) rfl) rfl) (maxOk_max (bc := 67372036) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_228 rfl) (hf_le 10 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 26) h_t_229 h_t_228 htv_lt128 rfl rfl rfl) rfl) (hf_le 26 rfl)) rfl) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_230 rfl) (hf_le 2 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 18) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_230 htv_lt128 rfl) htv_lt128) h_t_230 htv_lt128 rfl rfl rfl) rfl) (hf_le 18 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 572662306) (maxOk_max (bc := 538976288) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_231 rfl) (hf_le 13 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 29) h_t_232 h_t_231 htv_lt128 rfl rfl rfl) rfl) (hf_le 29 rfl)) rfl) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_233 rfl) (hf_le 5 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 21) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_233 htv_lt128 rfl) htv_lt128) h_t_233 htv_lt128 rfl rfl rfl) rfl) (hf_le 21 rfl)) rfl) rfl) (maxOk_max (bc := 33686018) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_234 rfl) (hf_le 9 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 25) h_t_235 h_t_234 htv_lt128 rfl rfl rfl) rfl) (hf_le 25 rfl)) rfl) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_236 rfl) (hf_le 1 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 17) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_236 htv_lt128 rfl) htv_lt128) h_t_236 htv_lt128 rfl rfl rfl) rfl) (hf_le 17 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_237 rfl) (hf_le 15 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 31) h_t_238 h_t_237 htv_lt128 rfl rfl rfl) rfl) (hf_le 31 rfl)) rfl) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_239 rfl) (hf_le 7 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 23) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_239 htv_lt128 rfl) htv_lt128) h_t_239 htv_lt128 rfl rfl rfl) rfl) (hf_le 23 rfl)) rfl) rfl) (maxOk_max (bc := 134744072) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_240 rfl) (hf_le 11 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 27) h_t_241 h_t_240 htv_lt128 rfl rfl rfl) rfl) (hf_le 27 rfl)) rfl) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_242 rfl) (hf_le 3 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 19) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_242 htv_lt128 rfl) htv_lt128) h_t_242 htv_lt128 rfl rfl rfl) rfl) (hf_le 19 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_23 h_t_25 h_t_28 h_t_221 h_t_222 h_t_223 h_t_224 h_t_225 h_t_226 h_t_227 h_t_228 h_t_229 h_t_230 h_t_231 h_t_232 h_t_233 h_t_234 h_t_235 h_t_236 h_t_237 h_t_238 h_t_239 h_t_240 h_t_241 h_t_242
  have h_t_244 : exactVal envT M₀ t_244 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_26 htv_lt128 rfl) htv_lt128)
  have h_t_245 : exactVal envT M₀ t_245 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_244 h_t_26 htv_lt128 rfl rfl rfl)
  have h_t_246 : exactVal envT M₀ t_246 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_244 h_t_26 htv_lt128 rfl rfl rfl)
  have h_t_247 : exactVal envT M₀ t_247 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_246 htv_lt128 rfl) htv_lt128)
  have h_t_248 : exactVal envT M₀ t_248 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_247 h_t_246 htv_lt128 rfl rfl rfl)
  have h_t_249 : exactVal envT M₀ t_249 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_244 h_t_26 htv_lt128 rfl rfl rfl)
  have h_t_250 : exactVal envT M₀ t_250 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_249 htv_lt128 rfl) htv_lt128)
  have h_t_251 : exactVal envT M₀ t_251 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_250 h_t_249 htv_lt128 rfl rfl rfl)
  have h_t_252 : exactVal envT M₀ t_252 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_250 h_t_249 htv_lt128 rfl rfl rfl)
  have h_t_253 : exactVal envT M₀ t_253 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_252 htv_lt128 rfl) htv_lt128)
  have h_t_254 : exactVal envT M₀ t_254 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_253 h_t_252 htv_lt128 rfl rfl rfl)
  have h_t_255 : exactVal envT M₀ t_255 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_244 h_t_26 htv_lt128 rfl rfl rfl)
  have h_t_256 : exactVal envT M₀ t_256 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_255 htv_lt128 rfl) htv_lt128)
  have h_t_257 : exactVal envT M₀ t_257 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_256 h_t_255 htv_lt128 rfl rfl rfl)
  have h_t_258 : exactVal envT M₀ t_258 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_256 h_t_255 htv_lt128 rfl rfl rfl)
  have h_t_259 : exactVal envT M₀ t_259 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_258 htv_lt128 rfl) htv_lt128)
  have h_t_260 : exactVal envT M₀ t_260 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_259 h_t_258 htv_lt128 rfl rfl rfl)
  have h_t_261 : exactVal envT M₀ t_261 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_256 h_t_255 htv_lt128 rfl rfl rfl)
  have h_t_262 : exactVal envT M₀ t_262 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_261 htv_lt128 rfl) htv_lt128)
  have h_t_263 : exactVal envT M₀ t_263 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_262 h_t_261 htv_lt128 rfl rfl rfl)
  have h_t_264 : exactVal envT M₀ t_264 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_262 h_t_261 htv_lt128 rfl rfl rfl)
  have h_t_265 : exactVal envT M₀ t_265 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_264 htv_lt128 rfl) htv_lt128)
  have h_t_266 : exactVal envT M₀ t_266 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_265 h_t_264 htv_lt128 rfl rfl rfl)
  have h_t_267 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_267 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 286331153) (maxOk_max (bc := 269488144) (maxOk_max (bc := 268439552) (maxOk_leaf h_t_27 (hf_le 28 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 12) h_t_244 h_t_26 htv_lt128 rfl rfl rfl) rfl) (hf_le 12 rfl)) rfl) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_245 rfl) (hf_le 20 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 4) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_245 htv_lt128 rfl) htv_lt128) h_t_245 htv_lt128 rfl rfl rfl) rfl) (hf_le 4 rfl)) rfl) rfl) (maxOk_max (bc := 16843009) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_246 rfl) (hf_le 24 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 8) h_t_247 h_t_246 htv_lt128 rfl rfl rfl) rfl) (hf_le 8 rfl)) rfl) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_248 rfl) (hf_le 16 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 0) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_248 htv_lt128 rfl) htv_lt128) h_t_248 htv_lt128 rfl rfl rfl) rfl) (hf_le 0 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_249 rfl) (hf_le 30 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 14) h_t_250 h_t_249 htv_lt128 rfl rfl rfl) rfl) (hf_le 14 rfl)) rfl) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_251 rfl) (hf_le 22 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 6) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_251 htv_lt128 rfl) htv_lt128) h_t_251 htv_lt128 rfl rfl rfl) rfl) (hf_le 6 rfl)) rfl) rfl) (maxOk_max (bc := 67372036) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_252 rfl) (hf_le 26 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 10) h_t_253 h_t_252 htv_lt128 rfl rfl rfl) rfl) (hf_le 10 rfl)) rfl) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_254 rfl) (hf_le 18 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 2) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_254 htv_lt128 rfl) htv_lt128) h_t_254 htv_lt128 rfl rfl rfl) rfl) (hf_le 2 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 572662306) (maxOk_max (bc := 538976288) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_255 rfl) (hf_le 29 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 13) h_t_256 h_t_255 htv_lt128 rfl rfl rfl) rfl) (hf_le 13 rfl)) rfl) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_257 rfl) (hf_le 21 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 5) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_257 htv_lt128 rfl) htv_lt128) h_t_257 htv_lt128 rfl rfl rfl) rfl) (hf_le 5 rfl)) rfl) rfl) (maxOk_max (bc := 33686018) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_258 rfl) (hf_le 25 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 9) h_t_259 h_t_258 htv_lt128 rfl rfl rfl) rfl) (hf_le 9 rfl)) rfl) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_260 rfl) (hf_le 17 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 1) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_260 htv_lt128 rfl) htv_lt128) h_t_260 htv_lt128 rfl rfl rfl) rfl) (hf_le 1 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_261 rfl) (hf_le 31 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 15) h_t_262 h_t_261 htv_lt128 rfl rfl rfl) rfl) (hf_le 15 rfl)) rfl) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_263 rfl) (hf_le 23 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 7) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_263 htv_lt128 rfl) htv_lt128) h_t_263 htv_lt128 rfl rfl rfl) rfl) (hf_le 7 rfl)) rfl) rfl) (maxOk_max (bc := 134744072) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_264 rfl) (hf_le 27 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 11) h_t_265 h_t_264 htv_lt128 rfl rfl rfl) rfl) (hf_le 11 rfl)) rfl) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_266 rfl) (hf_le 19 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 3) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_266 htv_lt128 rfl) htv_lt128) h_t_266 htv_lt128 rfl rfl rfl) rfl) (hf_le 3 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_26 h_t_244 h_t_245 h_t_246 h_t_247 h_t_248 h_t_249 h_t_250 h_t_251 h_t_252 h_t_253 h_t_254 h_t_255 h_t_256 h_t_257 h_t_258 h_t_259 h_t_260 h_t_261 h_t_262 h_t_263 h_t_264 h_t_265 h_t_266
  have h_t_268 : exactVal envT M₀ t_268 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_32 h_t_30 htv_lt128 rfl rfl rfl)
  have h_t_269 : exactVal envT M₀ t_269 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_268 htv_lt128 rfl) htv_lt128)
  have h_t_270 : exactVal envT M₀ t_270 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_269 h_t_268 htv_lt128 rfl rfl rfl)
  have h_t_271 : exactVal envT M₀ t_271 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_269 h_t_268 htv_lt128 rfl rfl rfl)
  have h_t_272 : exactVal envT M₀ t_272 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_271 htv_lt128 rfl) htv_lt128)
  have h_t_273 : exactVal envT M₀ t_273 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_272 h_t_271 htv_lt128 rfl rfl rfl)
  have h_t_274 : exactVal envT M₀ t_274 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_32 h_t_30 htv_lt128 rfl rfl rfl)
  have h_t_275 : exactVal envT M₀ t_275 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_274 htv_lt128 rfl) htv_lt128)
  have h_t_276 : exactVal envT M₀ t_276 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_275 h_t_274 htv_lt128 rfl rfl rfl)
  have h_t_277 : exactVal envT M₀ t_277 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_275 h_t_274 htv_lt128 rfl rfl rfl)
  have h_t_278 : exactVal envT M₀ t_278 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_277 htv_lt128 rfl) htv_lt128)
  have h_t_279 : exactVal envT M₀ t_279 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_278 h_t_277 htv_lt128 rfl rfl rfl)
  have h_t_280 : exactVal envT M₀ t_280 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_275 h_t_274 htv_lt128 rfl rfl rfl)
  have h_t_281 : exactVal envT M₀ t_281 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_280 htv_lt128 rfl) htv_lt128)
  have h_t_282 : exactVal envT M₀ t_282 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_281 h_t_280 htv_lt128 rfl rfl rfl)
  have h_t_283 : exactVal envT M₀ t_283 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_281 h_t_280 htv_lt128 rfl rfl rfl)
  have h_t_284 : exactVal envT M₀ t_284 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_283 htv_lt128 rfl) htv_lt128)
  have h_t_285 : exactVal envT M₀ t_285 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_284 h_t_283 htv_lt128 rfl rfl rfl)
  have h_t_286 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_286 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 1431655765) h_t_53 (maxOk_max (bc := 286331153) (maxOk_max (bc := 16843009) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_268 rfl) (hf_le 0 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 16) h_t_269 h_t_268 htv_lt128 rfl rfl rfl) rfl) (hf_le 16 rfl)) rfl) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_270 rfl) (hf_le 8 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 24) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_270 htv_lt128 rfl) htv_lt128) h_t_270 htv_lt128 rfl rfl rfl) rfl) (hf_le 24 rfl)) rfl) rfl) (maxOk_max (bc := 269488144) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_271 rfl) (hf_le 4 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 20) h_t_272 h_t_271 htv_lt128 rfl rfl rfl) rfl) (hf_le 20 rfl)) rfl) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_273 rfl) (hf_le 12 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 28) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_273 htv_lt128 rfl) htv_lt128) h_t_273 htv_lt128 rfl rfl rfl) rfl) (hf_le 28 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 134744072) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_274 rfl) (hf_le 3 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 19) h_t_275 h_t_274 htv_lt128 rfl rfl rfl) rfl) (hf_le 19 rfl)) rfl) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_276 rfl) (hf_le 11 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 27) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_276 htv_lt128 rfl) htv_lt128) h_t_276 htv_lt128 rfl rfl rfl) rfl) (hf_le 27 rfl)) rfl) rfl) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_277 rfl) (hf_le 7 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 23) h_t_278 h_t_277 htv_lt128 rfl rfl rfl) rfl) (hf_le 23 rfl)) rfl) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_279 rfl) (hf_le 15 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 31) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_279 htv_lt128 rfl) htv_lt128) h_t_279 htv_lt128 rfl rfl rfl) rfl) (hf_le 31 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 572662306) (maxOk_max (bc := 33686018) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_280 rfl) (hf_le 1 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 17) h_t_281 h_t_280 htv_lt128 rfl rfl rfl) rfl) (hf_le 17 rfl)) rfl) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_282 rfl) (hf_le 9 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 25) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_282 htv_lt128 rfl) htv_lt128) h_t_282 htv_lt128 rfl rfl rfl) rfl) (hf_le 25 rfl)) rfl) rfl) (maxOk_max (bc := 538976288) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_283 rfl) (hf_le 5 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 21) h_t_284 h_t_283 htv_lt128 rfl rfl rfl) rfl) (hf_le 21 rfl)) rfl) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_285 rfl) (hf_le 13 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 29) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_285 htv_lt128 rfl) htv_lt128) h_t_285 htv_lt128 rfl rfl rfl) rfl) (hf_le 29 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_30 h_t_32 h_t_53 h_t_268 h_t_269 h_t_270 h_t_271 h_t_272 h_t_273 h_t_274 h_t_275 h_t_276 h_t_277 h_t_278 h_t_279 h_t_280 h_t_281 h_t_282 h_t_283 h_t_284 h_t_285
  have h_t_287 : exactVal envT M₀ t_287 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_33 htv_lt128 rfl) htv_lt128)
  have h_t_288 : exactVal envT M₀ t_288 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_287 h_t_33 htv_lt128 rfl rfl rfl)
  have h_t_289 : exactVal envT M₀ t_289 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_287 h_t_33 htv_lt128 rfl rfl rfl)
  have h_t_290 : exactVal envT M₀ t_290 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_289 htv_lt128 rfl) htv_lt128)
  have h_t_291 : exactVal envT M₀ t_291 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_290 h_t_289 htv_lt128 rfl rfl rfl)
  have h_t_292 : exactVal envT M₀ t_292 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_287 h_t_33 htv_lt128 rfl rfl rfl)
  have h_t_293 : exactVal envT M₀ t_293 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_292 htv_lt128 rfl) htv_lt128)
  have h_t_294 : exactVal envT M₀ t_294 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_293 h_t_292 htv_lt128 rfl rfl rfl)
  have h_t_295 : exactVal envT M₀ t_295 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_293 h_t_292 htv_lt128 rfl rfl rfl)
  have h_t_296 : exactVal envT M₀ t_296 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_295 htv_lt128 rfl) htv_lt128)
  have h_t_297 : exactVal envT M₀ t_297 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_296 h_t_295 htv_lt128 rfl rfl rfl)
  have h_t_298 : exactVal envT M₀ t_298 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_287 h_t_33 htv_lt128 rfl rfl rfl)
  have h_t_299 : exactVal envT M₀ t_299 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_298 htv_lt128 rfl) htv_lt128)
  have h_t_300 : exactVal envT M₀ t_300 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_299 h_t_298 htv_lt128 rfl rfl rfl)
  have h_t_301 : exactVal envT M₀ t_301 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_299 h_t_298 htv_lt128 rfl rfl rfl)
  have h_t_302 : exactVal envT M₀ t_302 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_301 htv_lt128 rfl) htv_lt128)
  have h_t_303 : exactVal envT M₀ t_303 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_302 h_t_301 htv_lt128 rfl rfl rfl)
  have h_t_304 : exactVal envT M₀ t_304 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_299 h_t_298 htv_lt128 rfl rfl rfl)
  have h_t_305 : exactVal envT M₀ t_305 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_304 htv_lt128 rfl) htv_lt128)
  have h_t_306 : exactVal envT M₀ t_306 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_305 h_t_304 htv_lt128 rfl rfl rfl)
  have h_t_307 : exactVal envT M₀ t_307 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_305 h_t_304 htv_lt128 rfl rfl rfl)
  have h_t_308 : exactVal envT M₀ t_308 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_307 htv_lt128 rfl) htv_lt128)
  have h_t_309 : exactVal envT M₀ t_309 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_308 h_t_307 htv_lt128 rfl rfl rfl)
  have h_t_310 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_310 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 67372036) (maxOk_max (bc := 262148) (maxOk_leaf h_t_34 (hf_le 18 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 2) h_t_287 h_t_33 htv_lt128 rfl rfl rfl) rfl) (hf_le 2 rfl)) rfl) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_288 rfl) (hf_le 26 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 10) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_288 htv_lt128 rfl) htv_lt128) h_t_288 htv_lt128 rfl rfl rfl) rfl) (hf_le 10 rfl)) rfl) rfl) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_289 rfl) (hf_le 22 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 6) h_t_290 h_t_289 htv_lt128 rfl rfl rfl) rfl) (hf_le 6 rfl)) rfl) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_291 rfl) (hf_le 30 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 14) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_291 htv_lt128 rfl) htv_lt128) h_t_291 htv_lt128 rfl rfl rfl) rfl) (hf_le 14 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 286331153) (maxOk_max (bc := 16843009) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_292 rfl) (hf_le 16 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 0) h_t_293 h_t_292 htv_lt128 rfl rfl rfl) rfl) (hf_le 0 rfl)) rfl) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_294 rfl) (hf_le 24 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 8) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_294 htv_lt128 rfl) htv_lt128) h_t_294 htv_lt128 rfl rfl rfl) rfl) (hf_le 8 rfl)) rfl) rfl) (maxOk_max (bc := 269488144) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_295 rfl) (hf_le 20 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 4) h_t_296 h_t_295 htv_lt128 rfl rfl rfl) rfl) (hf_le 4 rfl)) rfl) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_297 rfl) (hf_le 28 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 12) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_297 htv_lt128 rfl) htv_lt128) h_t_297 htv_lt128 rfl rfl rfl) rfl) (hf_le 12 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 134744072) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_298 rfl) (hf_le 19 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 3) h_t_299 h_t_298 htv_lt128 rfl rfl rfl) rfl) (hf_le 3 rfl)) rfl) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_300 rfl) (hf_le 27 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 11) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_300 htv_lt128 rfl) htv_lt128) h_t_300 htv_lt128 rfl rfl rfl) rfl) (hf_le 11 rfl)) rfl) rfl) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_301 rfl) (hf_le 23 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 7) h_t_302 h_t_301 htv_lt128 rfl rfl rfl) rfl) (hf_le 7 rfl)) rfl) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_303 rfl) (hf_le 31 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 15) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_303 htv_lt128 rfl) htv_lt128) h_t_303 htv_lt128 rfl rfl rfl) rfl) (hf_le 15 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 572662306) (maxOk_max (bc := 33686018) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_304 rfl) (hf_le 17 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 1) h_t_305 h_t_304 htv_lt128 rfl rfl rfl) rfl) (hf_le 1 rfl)) rfl) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_306 rfl) (hf_le 25 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 9) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_306 htv_lt128 rfl) htv_lt128) h_t_306 htv_lt128 rfl rfl rfl) rfl) (hf_le 9 rfl)) rfl) rfl) (maxOk_max (bc := 538976288) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_307 rfl) (hf_le 21 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 5) h_t_308 h_t_307 htv_lt128 rfl rfl rfl) rfl) (hf_le 5 rfl)) rfl) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_309 rfl) (hf_le 29 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 13) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_309 htv_lt128 rfl) htv_lt128) h_t_309 htv_lt128 rfl rfl rfl) rfl) (hf_le 13 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_33 h_t_287 h_t_288 h_t_289 h_t_290 h_t_291 h_t_292 h_t_293 h_t_294 h_t_295 h_t_296 h_t_297 h_t_298 h_t_299 h_t_300 h_t_301 h_t_302 h_t_303 h_t_304 h_t_305 h_t_306 h_t_307 h_t_308 h_t_309
  have h_t_311 : exactVal envT M₀ t_311 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_37 h_t_35 htv_lt128 rfl rfl rfl)
  have h_t_312 : exactVal envT M₀ t_312 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_37 h_t_35 htv_lt128 rfl rfl rfl)
  have h_t_313 : exactVal envT M₀ t_313 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_312 htv_lt128 rfl) htv_lt128)
  have h_t_314 : exactVal envT M₀ t_314 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_313 h_t_312 htv_lt128 rfl rfl rfl)
  have h_t_315 : exactVal envT M₀ t_315 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_37 h_t_35 htv_lt128 rfl rfl rfl)
  have h_t_316 : exactVal envT M₀ t_316 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_315 htv_lt128 rfl) htv_lt128)
  have h_t_317 : exactVal envT M₀ t_317 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_316 h_t_315 htv_lt128 rfl rfl rfl)
  have h_t_318 : exactVal envT M₀ t_318 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_316 h_t_315 htv_lt128 rfl rfl rfl)
  have h_t_319 : exactVal envT M₀ t_319 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_318 htv_lt128 rfl) htv_lt128)
  have h_t_320 : exactVal envT M₀ t_320 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_319 h_t_318 htv_lt128 rfl rfl rfl)
  have h_t_321 : exactVal envT M₀ t_321 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_37 h_t_35 htv_lt128 rfl rfl rfl)
  have h_t_322 : exactVal envT M₀ t_322 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_321 htv_lt128 rfl) htv_lt128)
  have h_t_323 : exactVal envT M₀ t_323 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_322 h_t_321 htv_lt128 rfl rfl rfl)
  have h_t_324 : exactVal envT M₀ t_324 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_322 h_t_321 htv_lt128 rfl rfl rfl)
  have h_t_325 : exactVal envT M₀ t_325 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_324 htv_lt128 rfl) htv_lt128)
  have h_t_326 : exactVal envT M₀ t_326 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_325 h_t_324 htv_lt128 rfl rfl rfl)
  have h_t_327 : exactVal envT M₀ t_327 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_322 h_t_321 htv_lt128 rfl rfl rfl)
  have h_t_328 : exactVal envT M₀ t_328 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_327 htv_lt128 rfl) htv_lt128)
  have h_t_329 : exactVal envT M₀ t_329 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_328 h_t_327 htv_lt128 rfl rfl rfl)
  have h_t_330 : exactVal envT M₀ t_330 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_328 h_t_327 htv_lt128 rfl rfl rfl)
  have h_t_331 : exactVal envT M₀ t_331 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_330 htv_lt128 rfl) htv_lt128)
  have h_t_332 : exactVal envT M₀ t_332 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_331 h_t_330 htv_lt128 rfl rfl rfl)
  have h_t_333 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_333 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 67372036) h_t_40 (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_311 rfl) (hf_le 2 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 18) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_311 htv_lt128 rfl) htv_lt128) h_t_311 htv_lt128 rfl rfl rfl) rfl) (hf_le 18 rfl)) rfl) rfl) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_312 rfl) (hf_le 14 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 30) h_t_313 h_t_312 htv_lt128 rfl rfl rfl) rfl) (hf_le 30 rfl)) rfl) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_314 rfl) (hf_le 6 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 22) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_314 htv_lt128 rfl) htv_lt128) h_t_314 htv_lt128 rfl rfl rfl) rfl) (hf_le 22 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 286331153) (maxOk_max (bc := 16843009) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_315 rfl) (hf_le 8 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 24) h_t_316 h_t_315 htv_lt128 rfl rfl rfl) rfl) (hf_le 24 rfl)) rfl) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_317 rfl) (hf_le 0 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 16) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_317 htv_lt128 rfl) htv_lt128) h_t_317 htv_lt128 rfl rfl rfl) rfl) (hf_le 16 rfl)) rfl) rfl) (maxOk_max (bc := 269488144) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_318 rfl) (hf_le 12 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 28) h_t_319 h_t_318 htv_lt128 rfl rfl rfl) rfl) (hf_le 28 rfl)) rfl) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_320 rfl) (hf_le 4 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 20) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_320 htv_lt128 rfl) htv_lt128) h_t_320 htv_lt128 rfl rfl rfl) rfl) (hf_le 20 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 134744072) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_321 rfl) (hf_le 11 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 27) h_t_322 h_t_321 htv_lt128 rfl rfl rfl) rfl) (hf_le 27 rfl)) rfl) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_323 rfl) (hf_le 3 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 19) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_323 htv_lt128 rfl) htv_lt128) h_t_323 htv_lt128 rfl rfl rfl) rfl) (hf_le 19 rfl)) rfl) rfl) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_324 rfl) (hf_le 15 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 31) h_t_325 h_t_324 htv_lt128 rfl rfl rfl) rfl) (hf_le 31 rfl)) rfl) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_326 rfl) (hf_le 7 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 23) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_326 htv_lt128 rfl) htv_lt128) h_t_326 htv_lt128 rfl rfl rfl) rfl) (hf_le 23 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 572662306) (maxOk_max (bc := 33686018) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_327 rfl) (hf_le 9 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 25) h_t_328 h_t_327 htv_lt128 rfl rfl rfl) rfl) (hf_le 25 rfl)) rfl) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_329 rfl) (hf_le 1 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 17) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_329 htv_lt128 rfl) htv_lt128) h_t_329 htv_lt128 rfl rfl rfl) rfl) (hf_le 17 rfl)) rfl) rfl) (maxOk_max (bc := 538976288) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_330 rfl) (hf_le 13 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 29) h_t_331 h_t_330 htv_lt128 rfl rfl rfl) rfl) (hf_le 29 rfl)) rfl) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_332 rfl) (hf_le 5 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 21) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_332 htv_lt128 rfl) htv_lt128) h_t_332 htv_lt128 rfl rfl rfl) rfl) (hf_le 21 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_35 h_t_37 h_t_40 h_t_311 h_t_312 h_t_313 h_t_314 h_t_315 h_t_316 h_t_317 h_t_318 h_t_319 h_t_320 h_t_321 h_t_322 h_t_323 h_t_324 h_t_325 h_t_326 h_t_327 h_t_328 h_t_329 h_t_330 h_t_331 h_t_332
  have h_t_334 : exactVal envT M₀ t_334 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_38 htv_lt128 rfl) htv_lt128)
  have h_t_335 : exactVal envT M₀ t_335 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_334 h_t_38 htv_lt128 rfl rfl rfl)
  have h_t_336 : exactVal envT M₀ t_336 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_334 h_t_38 htv_lt128 rfl rfl rfl)
  have h_t_337 : exactVal envT M₀ t_337 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_336 htv_lt128 rfl) htv_lt128)
  have h_t_338 : exactVal envT M₀ t_338 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_337 h_t_336 htv_lt128 rfl rfl rfl)
  have h_t_339 : exactVal envT M₀ t_339 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_334 h_t_38 htv_lt128 rfl rfl rfl)
  have h_t_340 : exactVal envT M₀ t_340 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_339 htv_lt128 rfl) htv_lt128)
  have h_t_341 : exactVal envT M₀ t_341 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_340 h_t_339 htv_lt128 rfl rfl rfl)
  have h_t_342 : exactVal envT M₀ t_342 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_340 h_t_339 htv_lt128 rfl rfl rfl)
  have h_t_343 : exactVal envT M₀ t_343 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_342 htv_lt128 rfl) htv_lt128)
  have h_t_344 : exactVal envT M₀ t_344 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_343 h_t_342 htv_lt128 rfl rfl rfl)
  have h_t_345 : exactVal envT M₀ t_345 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_334 h_t_38 htv_lt128 rfl rfl rfl)
  have h_t_346 : exactVal envT M₀ t_346 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_345 htv_lt128 rfl) htv_lt128)
  have h_t_347 : exactVal envT M₀ t_347 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_346 h_t_345 htv_lt128 rfl rfl rfl)
  have h_t_348 : exactVal envT M₀ t_348 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_346 h_t_345 htv_lt128 rfl rfl rfl)
  have h_t_349 : exactVal envT M₀ t_349 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_348 htv_lt128 rfl) htv_lt128)
  have h_t_350 : exactVal envT M₀ t_350 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_349 h_t_348 htv_lt128 rfl rfl rfl)
  have h_t_351 : exactVal envT M₀ t_351 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_346 h_t_345 htv_lt128 rfl rfl rfl)
  have h_t_352 : exactVal envT M₀ t_352 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_351 htv_lt128 rfl) htv_lt128)
  have h_t_353 : exactVal envT M₀ t_353 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_352 h_t_351 htv_lt128 rfl rfl rfl)
  have h_t_354 : exactVal envT M₀ t_354 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_352 h_t_351 htv_lt128 rfl rfl rfl)
  have h_t_355 : exactVal envT M₀ t_355 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_354 htv_lt128 rfl) htv_lt128)
  have h_t_356 : exactVal envT M₀ t_356 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_355 h_t_354 htv_lt128 rfl rfl rfl)
  have h_t_357 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_357 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 67372036) (maxOk_max (bc := 67109888) (maxOk_leaf h_t_39 (hf_le 26 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 10) h_t_334 h_t_38 htv_lt128 rfl rfl rfl) rfl) (hf_le 10 rfl)) rfl) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_335 rfl) (hf_le 18 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 2) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_335 htv_lt128 rfl) htv_lt128) h_t_335 htv_lt128 rfl rfl rfl) rfl) (hf_le 2 rfl)) rfl) rfl) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_336 rfl) (hf_le 30 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 14) h_t_337 h_t_336 htv_lt128 rfl rfl rfl) rfl) (hf_le 14 rfl)) rfl) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_338 rfl) (hf_le 22 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 6) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_338 htv_lt128 rfl) htv_lt128) h_t_338 htv_lt128 rfl rfl rfl) rfl) (hf_le 6 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 286331153) (maxOk_max (bc := 16843009) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_339 rfl) (hf_le 24 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 8) h_t_340 h_t_339 htv_lt128 rfl rfl rfl) rfl) (hf_le 8 rfl)) rfl) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_341 rfl) (hf_le 16 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 0) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_341 htv_lt128 rfl) htv_lt128) h_t_341 htv_lt128 rfl rfl rfl) rfl) (hf_le 0 rfl)) rfl) rfl) (maxOk_max (bc := 269488144) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_342 rfl) (hf_le 28 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 12) h_t_343 h_t_342 htv_lt128 rfl rfl rfl) rfl) (hf_le 12 rfl)) rfl) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_344 rfl) (hf_le 20 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 4) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_344 htv_lt128 rfl) htv_lt128) h_t_344 htv_lt128 rfl rfl rfl) rfl) (hf_le 4 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 134744072) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_345 rfl) (hf_le 27 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 11) h_t_346 h_t_345 htv_lt128 rfl rfl rfl) rfl) (hf_le 11 rfl)) rfl) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_347 rfl) (hf_le 19 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 3) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_347 htv_lt128 rfl) htv_lt128) h_t_347 htv_lt128 rfl rfl rfl) rfl) (hf_le 3 rfl)) rfl) rfl) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_348 rfl) (hf_le 31 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 15) h_t_349 h_t_348 htv_lt128 rfl rfl rfl) rfl) (hf_le 15 rfl)) rfl) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_350 rfl) (hf_le 23 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 7) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_350 htv_lt128 rfl) htv_lt128) h_t_350 htv_lt128 rfl rfl rfl) rfl) (hf_le 7 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 572662306) (maxOk_max (bc := 33686018) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_351 rfl) (hf_le 25 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 9) h_t_352 h_t_351 htv_lt128 rfl rfl rfl) rfl) (hf_le 9 rfl)) rfl) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_353 rfl) (hf_le 17 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 1) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_353 htv_lt128 rfl) htv_lt128) h_t_353 htv_lt128 rfl rfl rfl) rfl) (hf_le 1 rfl)) rfl) rfl) (maxOk_max (bc := 538976288) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_354 rfl) (hf_le 29 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 13) h_t_355 h_t_354 htv_lt128 rfl rfl rfl) rfl) (hf_le 13 rfl)) rfl) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_356 rfl) (hf_le 21 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 5) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_356 htv_lt128 rfl) htv_lt128) h_t_356 htv_lt128 rfl rfl rfl) rfl) (hf_le 5 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_38 h_t_334 h_t_335 h_t_336 h_t_337 h_t_338 h_t_339 h_t_340 h_t_341 h_t_342 h_t_343 h_t_344 h_t_345 h_t_346 h_t_347 h_t_348 h_t_349 h_t_350 h_t_351 h_t_352 h_t_353 h_t_354 h_t_355 h_t_356
  have h_t_358 : exactVal envT M₀ t_358 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_43 h_t_41 htv_lt128 rfl rfl rfl)
  have h_t_359 : exactVal envT M₀ t_359 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_358 htv_lt128 rfl) htv_lt128)
  have h_t_360 : exactVal envT M₀ t_360 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_359 h_t_358 htv_lt128 rfl rfl rfl)
  have h_t_361 : exactVal envT M₀ t_361 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_43 h_t_41 htv_lt128 rfl rfl rfl)
  have h_t_362 : exactVal envT M₀ t_362 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_361 htv_lt128 rfl) htv_lt128)
  have h_t_363 : exactVal envT M₀ t_363 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_362 h_t_361 htv_lt128 rfl rfl rfl)
  have h_t_364 : exactVal envT M₀ t_364 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_362 h_t_361 htv_lt128 rfl rfl rfl)
  have h_t_365 : exactVal envT M₀ t_365 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_364 htv_lt128 rfl) htv_lt128)
  have h_t_366 : exactVal envT M₀ t_366 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_365 h_t_364 htv_lt128 rfl rfl rfl)
  have h_t_367 : exactVal envT M₀ t_367 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_43 h_t_41 htv_lt128 rfl rfl rfl)
  have h_t_368 : exactVal envT M₀ t_368 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_367 htv_lt128 rfl) htv_lt128)
  have h_t_369 : exactVal envT M₀ t_369 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_368 h_t_367 htv_lt128 rfl rfl rfl)
  have h_t_370 : exactVal envT M₀ t_370 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_368 h_t_367 htv_lt128 rfl rfl rfl)
  have h_t_371 : exactVal envT M₀ t_371 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_370 htv_lt128 rfl) htv_lt128)
  have h_t_372 : exactVal envT M₀ t_372 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_371 h_t_370 htv_lt128 rfl rfl rfl)
  have h_t_373 : exactVal envT M₀ t_373 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_368 h_t_367 htv_lt128 rfl rfl rfl)
  have h_t_374 : exactVal envT M₀ t_374 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_373 htv_lt128 rfl) htv_lt128)
  have h_t_375 : exactVal envT M₀ t_375 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_374 h_t_373 htv_lt128 rfl rfl rfl)
  have h_t_376 : exactVal envT M₀ t_376 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_374 h_t_373 htv_lt128 rfl rfl rfl)
  have h_t_377 : exactVal envT M₀ t_377 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_376 htv_lt128 rfl) htv_lt128)
  have h_t_378 : exactVal envT M₀ t_378 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_377 h_t_376 htv_lt128 rfl rfl rfl)
  have h_t_379 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_379 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 1145324612) h_t_52 (maxOk_max (bc := 67372036) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_358 rfl) (hf_le 2 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 18) h_t_359 h_t_358 htv_lt128 rfl rfl rfl) rfl) (hf_le 18 rfl)) rfl) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_360 rfl) (hf_le 10 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 26) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_360 htv_lt128 rfl) htv_lt128) h_t_360 htv_lt128 rfl rfl rfl) rfl) (hf_le 26 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 286331153) (maxOk_max (bc := 269488144) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_361 rfl) (hf_le 4 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 20) h_t_362 h_t_361 htv_lt128 rfl rfl rfl) rfl) (hf_le 20 rfl)) rfl) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_363 rfl) (hf_le 12 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 28) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_363 htv_lt128 rfl) htv_lt128) h_t_363 htv_lt128 rfl rfl rfl) rfl) (hf_le 28 rfl)) rfl) rfl) (maxOk_max (bc := 16843009) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_364 rfl) (hf_le 0 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 16) h_t_365 h_t_364 htv_lt128 rfl rfl rfl) rfl) (hf_le 16 rfl)) rfl) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_366 rfl) (hf_le 8 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 24) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_366 htv_lt128 rfl) htv_lt128) h_t_366 htv_lt128 rfl rfl rfl) rfl) (hf_le 24 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_367 rfl) (hf_le 7 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 23) h_t_368 h_t_367 htv_lt128 rfl rfl rfl) rfl) (hf_le 23 rfl)) rfl) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_369 rfl) (hf_le 15 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 31) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_369 htv_lt128 rfl) htv_lt128) h_t_369 htv_lt128 rfl rfl rfl) rfl) (hf_le 31 rfl)) rfl) rfl) (maxOk_max (bc := 134744072) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_370 rfl) (hf_le 3 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 19) h_t_371 h_t_370 htv_lt128 rfl rfl rfl) rfl) (hf_le 19 rfl)) rfl) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_372 rfl) (hf_le 11 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 27) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_372 htv_lt128 rfl) htv_lt128) h_t_372 htv_lt128 rfl rfl rfl) rfl) (hf_le 27 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 572662306) (maxOk_max (bc := 538976288) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_373 rfl) (hf_le 5 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 21) h_t_374 h_t_373 htv_lt128 rfl rfl rfl) rfl) (hf_le 21 rfl)) rfl) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_375 rfl) (hf_le 13 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 29) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_375 htv_lt128 rfl) htv_lt128) h_t_375 htv_lt128 rfl rfl rfl) rfl) (hf_le 29 rfl)) rfl) rfl) (maxOk_max (bc := 33686018) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_376 rfl) (hf_le 1 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 17) h_t_377 h_t_376 htv_lt128 rfl rfl rfl) rfl) (hf_le 17 rfl)) rfl) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_378 rfl) (hf_le 9 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 25) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_378 htv_lt128 rfl) htv_lt128) h_t_378 htv_lt128 rfl rfl rfl) rfl) (hf_le 25 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_41 h_t_43 h_t_52 h_t_358 h_t_359 h_t_360 h_t_361 h_t_362 h_t_363 h_t_364 h_t_365 h_t_366 h_t_367 h_t_368 h_t_369 h_t_370 h_t_371 h_t_372 h_t_373 h_t_374 h_t_375 h_t_376 h_t_377 h_t_378
  have h_t_380 : exactVal envT M₀ t_380 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_44 htv_lt128 rfl) htv_lt128)
  have h_t_381 : exactVal envT M₀ t_381 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_380 h_t_44 htv_lt128 rfl rfl rfl)
  have h_t_382 : exactVal envT M₀ t_382 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_380 h_t_44 htv_lt128 rfl rfl rfl)
  have h_t_383 : exactVal envT M₀ t_383 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_382 htv_lt128 rfl) htv_lt128)
  have h_t_384 : exactVal envT M₀ t_384 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_383 h_t_382 htv_lt128 rfl rfl rfl)
  have h_t_385 : exactVal envT M₀ t_385 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_380 h_t_44 htv_lt128 rfl rfl rfl)
  have h_t_386 : exactVal envT M₀ t_386 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_385 htv_lt128 rfl) htv_lt128)
  have h_t_387 : exactVal envT M₀ t_387 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_386 h_t_385 htv_lt128 rfl rfl rfl)
  have h_t_388 : exactVal envT M₀ t_388 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_386 h_t_385 htv_lt128 rfl rfl rfl)
  have h_t_389 : exactVal envT M₀ t_389 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_388 htv_lt128 rfl) htv_lt128)
  have h_t_390 : exactVal envT M₀ t_390 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_389 h_t_388 htv_lt128 rfl rfl rfl)
  have h_t_391 : exactVal envT M₀ t_391 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_380 h_t_44 htv_lt128 rfl rfl rfl)
  have h_t_392 : exactVal envT M₀ t_392 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_391 htv_lt128 rfl) htv_lt128)
  have h_t_393 : exactVal envT M₀ t_393 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_392 h_t_391 htv_lt128 rfl rfl rfl)
  have h_t_394 : exactVal envT M₀ t_394 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_392 h_t_391 htv_lt128 rfl rfl rfl)
  have h_t_395 : exactVal envT M₀ t_395 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_394 htv_lt128 rfl) htv_lt128)
  have h_t_396 : exactVal envT M₀ t_396 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_395 h_t_394 htv_lt128 rfl rfl rfl)
  have h_t_397 : exactVal envT M₀ t_397 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_392 h_t_391 htv_lt128 rfl rfl rfl)
  have h_t_398 : exactVal envT M₀ t_398 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_397 htv_lt128 rfl) htv_lt128)
  have h_t_399 : exactVal envT M₀ t_399 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_398 h_t_397 htv_lt128 rfl rfl rfl)
  have h_t_400 : exactVal envT M₀ t_400 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_398 h_t_397 htv_lt128 rfl rfl rfl)
  have h_t_401 : exactVal envT M₀ t_401 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_400 htv_lt128 rfl) htv_lt128)
  have h_t_402 : exactVal envT M₀ t_402 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_401 h_t_400 htv_lt128 rfl rfl rfl)
  have h_t_403 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_403 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 4194368) (maxOk_leaf h_t_45 (hf_le 22 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 6) h_t_380 h_t_44 htv_lt128 rfl rfl rfl) rfl) (hf_le 6 rfl)) rfl) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_381 rfl) (hf_le 30 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 14) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_381 htv_lt128 rfl) htv_lt128) h_t_381 htv_lt128 rfl rfl rfl) rfl) (hf_le 14 rfl)) rfl) rfl) (maxOk_max (bc := 67372036) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_382 rfl) (hf_le 18 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 2) h_t_383 h_t_382 htv_lt128 rfl rfl rfl) rfl) (hf_le 2 rfl)) rfl) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_384 rfl) (hf_le 26 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 10) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_384 htv_lt128 rfl) htv_lt128) h_t_384 htv_lt128 rfl rfl rfl) rfl) (hf_le 10 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 286331153) (maxOk_max (bc := 269488144) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_385 rfl) (hf_le 20 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 4) h_t_386 h_t_385 htv_lt128 rfl rfl rfl) rfl) (hf_le 4 rfl)) rfl) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_387 rfl) (hf_le 28 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 12) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_387 htv_lt128 rfl) htv_lt128) h_t_387 htv_lt128 rfl rfl rfl) rfl) (hf_le 12 rfl)) rfl) rfl) (maxOk_max (bc := 16843009) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_388 rfl) (hf_le 16 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 0) h_t_389 h_t_388 htv_lt128 rfl rfl rfl) rfl) (hf_le 0 rfl)) rfl) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_390 rfl) (hf_le 24 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 8) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_390 htv_lt128 rfl) htv_lt128) h_t_390 htv_lt128 rfl rfl rfl) rfl) (hf_le 8 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_391 rfl) (hf_le 23 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 7) h_t_392 h_t_391 htv_lt128 rfl rfl rfl) rfl) (hf_le 7 rfl)) rfl) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_393 rfl) (hf_le 31 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 15) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_393 htv_lt128 rfl) htv_lt128) h_t_393 htv_lt128 rfl rfl rfl) rfl) (hf_le 15 rfl)) rfl) rfl) (maxOk_max (bc := 134744072) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_394 rfl) (hf_le 19 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 3) h_t_395 h_t_394 htv_lt128 rfl rfl rfl) rfl) (hf_le 3 rfl)) rfl) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_396 rfl) (hf_le 27 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 11) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_396 htv_lt128 rfl) htv_lt128) h_t_396 htv_lt128 rfl rfl rfl) rfl) (hf_le 11 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 572662306) (maxOk_max (bc := 538976288) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_397 rfl) (hf_le 21 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 5) h_t_398 h_t_397 htv_lt128 rfl rfl rfl) rfl) (hf_le 5 rfl)) rfl) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_399 rfl) (hf_le 29 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 13) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_399 htv_lt128 rfl) htv_lt128) h_t_399 htv_lt128 rfl rfl rfl) rfl) (hf_le 13 rfl)) rfl) rfl) (maxOk_max (bc := 33686018) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_400 rfl) (hf_le 17 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 1) h_t_401 h_t_400 htv_lt128 rfl rfl rfl) rfl) (hf_le 1 rfl)) rfl) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_402 rfl) (hf_le 25 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 9) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_402 htv_lt128 rfl) htv_lt128) h_t_402 htv_lt128 rfl rfl rfl) rfl) (hf_le 9 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_44 h_t_380 h_t_381 h_t_382 h_t_383 h_t_384 h_t_385 h_t_386 h_t_387 h_t_388 h_t_389 h_t_390 h_t_391 h_t_392 h_t_393 h_t_394 h_t_395 h_t_396 h_t_397 h_t_398 h_t_399 h_t_400 h_t_401 h_t_402
  have h_t_404 : exactVal envT M₀ t_404 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_48 h_t_46 htv_lt128 rfl rfl rfl)
  have h_t_405 : exactVal envT M₀ t_405 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_48 h_t_46 htv_lt128 rfl rfl rfl)
  have h_t_406 : exactVal envT M₀ t_406 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_405 htv_lt128 rfl) htv_lt128)
  have h_t_407 : exactVal envT M₀ t_407 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_406 h_t_405 htv_lt128 rfl rfl rfl)
  have h_t_408 : exactVal envT M₀ t_408 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_48 h_t_46 htv_lt128 rfl rfl rfl)
  have h_t_409 : exactVal envT M₀ t_409 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_408 htv_lt128 rfl) htv_lt128)
  have h_t_410 : exactVal envT M₀ t_410 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_409 h_t_408 htv_lt128 rfl rfl rfl)
  have h_t_411 : exactVal envT M₀ t_411 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_409 h_t_408 htv_lt128 rfl rfl rfl)
  have h_t_412 : exactVal envT M₀ t_412 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_411 htv_lt128 rfl) htv_lt128)
  have h_t_413 : exactVal envT M₀ t_413 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_412 h_t_411 htv_lt128 rfl rfl rfl)
  have h_t_414 : exactVal envT M₀ t_414 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_48 h_t_46 htv_lt128 rfl rfl rfl)
  have h_t_415 : exactVal envT M₀ t_415 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_414 htv_lt128 rfl) htv_lt128)
  have h_t_416 : exactVal envT M₀ t_416 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_415 h_t_414 htv_lt128 rfl rfl rfl)
  have h_t_417 : exactVal envT M₀ t_417 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_415 h_t_414 htv_lt128 rfl rfl rfl)
  have h_t_418 : exactVal envT M₀ t_418 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_417 htv_lt128 rfl) htv_lt128)
  have h_t_419 : exactVal envT M₀ t_419 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_418 h_t_417 htv_lt128 rfl rfl rfl)
  have h_t_420 : exactVal envT M₀ t_420 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_415 h_t_414 htv_lt128 rfl rfl rfl)
  have h_t_421 : exactVal envT M₀ t_421 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_420 htv_lt128 rfl) htv_lt128)
  have h_t_422 : exactVal envT M₀ t_422 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_421 h_t_420 htv_lt128 rfl rfl rfl)
  have h_t_423 : exactVal envT M₀ t_423 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_421 h_t_420 htv_lt128 rfl rfl rfl)
  have h_t_424 : exactVal envT M₀ t_424 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_423 htv_lt128 rfl) htv_lt128)
  have h_t_425 : exactVal envT M₀ t_425 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_424 h_t_423 htv_lt128 rfl rfl rfl)
  have h_t_426 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_426 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 1077952576) h_t_51 (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_404 rfl) (hf_le 6 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 22) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_404 htv_lt128 rfl) htv_lt128) h_t_404 htv_lt128 rfl rfl rfl) rfl) (hf_le 22 rfl)) rfl) rfl) (maxOk_max (bc := 67372036) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_405 rfl) (hf_le 10 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 26) h_t_406 h_t_405 htv_lt128 rfl rfl rfl) rfl) (hf_le 26 rfl)) rfl) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_407 rfl) (hf_le 2 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 18) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_407 htv_lt128 rfl) htv_lt128) h_t_407 htv_lt128 rfl rfl rfl) rfl) (hf_le 18 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 286331153) (maxOk_max (bc := 269488144) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_408 rfl) (hf_le 12 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 28) h_t_409 h_t_408 htv_lt128 rfl rfl rfl) rfl) (hf_le 28 rfl)) rfl) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_410 rfl) (hf_le 4 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 20) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_410 htv_lt128 rfl) htv_lt128) h_t_410 htv_lt128 rfl rfl rfl) rfl) (hf_le 20 rfl)) rfl) rfl) (maxOk_max (bc := 16843009) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_411 rfl) (hf_le 8 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 24) h_t_412 h_t_411 htv_lt128 rfl rfl rfl) rfl) (hf_le 24 rfl)) rfl) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_413 rfl) (hf_le 0 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 16) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_413 htv_lt128 rfl) htv_lt128) h_t_413 htv_lt128 rfl rfl rfl) rfl) (hf_le 16 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_414 rfl) (hf_le 15 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 31) h_t_415 h_t_414 htv_lt128 rfl rfl rfl) rfl) (hf_le 31 rfl)) rfl) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_416 rfl) (hf_le 7 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 23) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_416 htv_lt128 rfl) htv_lt128) h_t_416 htv_lt128 rfl rfl rfl) rfl) (hf_le 23 rfl)) rfl) rfl) (maxOk_max (bc := 134744072) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_417 rfl) (hf_le 11 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 27) h_t_418 h_t_417 htv_lt128 rfl rfl rfl) rfl) (hf_le 27 rfl)) rfl) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_419 rfl) (hf_le 3 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 19) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_419 htv_lt128 rfl) htv_lt128) h_t_419 htv_lt128 rfl rfl rfl) rfl) (hf_le 19 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 572662306) (maxOk_max (bc := 538976288) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_420 rfl) (hf_le 13 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 29) h_t_421 h_t_420 htv_lt128 rfl rfl rfl) rfl) (hf_le 29 rfl)) rfl) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_422 rfl) (hf_le 5 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 21) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_422 htv_lt128 rfl) htv_lt128) h_t_422 htv_lt128 rfl rfl rfl) rfl) (hf_le 21 rfl)) rfl) rfl) (maxOk_max (bc := 33686018) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_423 rfl) (hf_le 9 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 25) h_t_424 h_t_423 htv_lt128 rfl rfl rfl) rfl) (hf_le 25 rfl)) rfl) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_425 rfl) (hf_le 1 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 17) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_425 htv_lt128 rfl) htv_lt128) h_t_425 htv_lt128 rfl rfl rfl) rfl) (hf_le 17 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_46 h_t_48 h_t_51 h_t_404 h_t_405 h_t_406 h_t_407 h_t_408 h_t_409 h_t_410 h_t_411 h_t_412 h_t_413 h_t_414 h_t_415 h_t_416 h_t_417 h_t_418 h_t_419 h_t_420 h_t_421 h_t_422 h_t_423 h_t_424 h_t_425
  have h_t_427 : exactVal envT M₀ t_427 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_49 htv_lt128 rfl) htv_lt128)
  have h_t_428 : exactVal envT M₀ t_428 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_427 h_t_49 htv_lt128 rfl rfl rfl)
  have h_t_429 : exactVal envT M₀ t_429 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_427 h_t_49 htv_lt128 rfl rfl rfl)
  have h_t_430 : exactVal envT M₀ t_430 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_429 htv_lt128 rfl) htv_lt128)
  have h_t_431 : exactVal envT M₀ t_431 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_430 h_t_429 htv_lt128 rfl rfl rfl)
  have h_t_432 : exactVal envT M₀ t_432 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_427 h_t_49 htv_lt128 rfl rfl rfl)
  have h_t_433 : exactVal envT M₀ t_433 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_432 htv_lt128 rfl) htv_lt128)
  have h_t_434 : exactVal envT M₀ t_434 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_433 h_t_432 htv_lt128 rfl rfl rfl)
  have h_t_435 : exactVal envT M₀ t_435 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_433 h_t_432 htv_lt128 rfl rfl rfl)
  have h_t_436 : exactVal envT M₀ t_436 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_435 htv_lt128 rfl) htv_lt128)
  have h_t_437 : exactVal envT M₀ t_437 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_436 h_t_435 htv_lt128 rfl rfl rfl)
  have h_t_438 : exactVal envT M₀ t_438 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_427 h_t_49 htv_lt128 rfl rfl rfl)
  have h_t_439 : exactVal envT M₀ t_439 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_438 htv_lt128 rfl) htv_lt128)
  have h_t_440 : exactVal envT M₀ t_440 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_439 h_t_438 htv_lt128 rfl rfl rfl)
  have h_t_441 : exactVal envT M₀ t_441 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_439 h_t_438 htv_lt128 rfl rfl rfl)
  have h_t_442 : exactVal envT M₀ t_442 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_441 htv_lt128 rfl) htv_lt128)
  have h_t_443 : exactVal envT M₀ t_443 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_442 h_t_441 htv_lt128 rfl rfl rfl)
  have h_t_444 : exactVal envT M₀ t_444 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_439 h_t_438 htv_lt128 rfl rfl rfl)
  have h_t_445 : exactVal envT M₀ t_445 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_444 htv_lt128 rfl) htv_lt128)
  have h_t_446 : exactVal envT M₀ t_446 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_445 h_t_444 htv_lt128 rfl rfl rfl)
  have h_t_447 : exactVal envT M₀ t_447 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_445 h_t_444 htv_lt128 rfl rfl rfl)
  have h_t_448 : exactVal envT M₀ t_448 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_447 htv_lt128 rfl) htv_lt128)
  have h_t_449 : exactVal envT M₀ t_449 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_448 h_t_447 htv_lt128 rfl rfl rfl)
  have h_t_450 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_450 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 1073758208) (maxOk_leaf h_t_50 (hf_le 30 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 14) h_t_427 h_t_49 htv_lt128 rfl rfl rfl) rfl) (hf_le 14 rfl)) rfl) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_428 rfl) (hf_le 22 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 6) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_428 htv_lt128 rfl) htv_lt128) h_t_428 htv_lt128 rfl rfl rfl) rfl) (hf_le 6 rfl)) rfl) rfl) (maxOk_max (bc := 67372036) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_429 rfl) (hf_le 26 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 10) h_t_430 h_t_429 htv_lt128 rfl rfl rfl) rfl) (hf_le 10 rfl)) rfl) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_431 rfl) (hf_le 18 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 2) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_431 htv_lt128 rfl) htv_lt128) h_t_431 htv_lt128 rfl rfl rfl) rfl) (hf_le 2 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 286331153) (maxOk_max (bc := 269488144) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_432 rfl) (hf_le 28 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 12) h_t_433 h_t_432 htv_lt128 rfl rfl rfl) rfl) (hf_le 12 rfl)) rfl) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_434 rfl) (hf_le 20 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 4) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_434 htv_lt128 rfl) htv_lt128) h_t_434 htv_lt128 rfl rfl rfl) rfl) (hf_le 4 rfl)) rfl) rfl) (maxOk_max (bc := 16843009) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_435 rfl) (hf_le 24 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 8) h_t_436 h_t_435 htv_lt128 rfl rfl rfl) rfl) (hf_le 8 rfl)) rfl) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_437 rfl) (hf_le 16 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 0) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_437 htv_lt128 rfl) htv_lt128) h_t_437 htv_lt128 rfl rfl rfl) rfl) (hf_le 0 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_438 rfl) (hf_le 31 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 15) h_t_439 h_t_438 htv_lt128 rfl rfl rfl) rfl) (hf_le 15 rfl)) rfl) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_440 rfl) (hf_le 23 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 7) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_440 htv_lt128 rfl) htv_lt128) h_t_440 htv_lt128 rfl rfl rfl) rfl) (hf_le 7 rfl)) rfl) rfl) (maxOk_max (bc := 134744072) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_441 rfl) (hf_le 27 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 11) h_t_442 h_t_441 htv_lt128 rfl rfl rfl) rfl) (hf_le 11 rfl)) rfl) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_443 rfl) (hf_le 19 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 3) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_443 htv_lt128 rfl) htv_lt128) h_t_443 htv_lt128 rfl rfl rfl) rfl) (hf_le 3 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 572662306) (maxOk_max (bc := 538976288) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_444 rfl) (hf_le 29 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 13) h_t_445 h_t_444 htv_lt128 rfl rfl rfl) rfl) (hf_le 13 rfl)) rfl) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_446 rfl) (hf_le 21 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 5) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_446 htv_lt128 rfl) htv_lt128) h_t_446 htv_lt128 rfl rfl rfl) rfl) (hf_le 5 rfl)) rfl) rfl) (maxOk_max (bc := 33686018) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_447 rfl) (hf_le 25 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 9) h_t_448 h_t_447 htv_lt128 rfl rfl rfl) rfl) (hf_le 9 rfl)) rfl) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_449 rfl) (hf_le 17 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 1) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_449 htv_lt128 rfl) htv_lt128) h_t_449 htv_lt128 rfl rfl rfl) rfl) (hf_le 1 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_49 h_t_427 h_t_428 h_t_429 h_t_430 h_t_431 h_t_432 h_t_433 h_t_434 h_t_435 h_t_436 h_t_437 h_t_438 h_t_439 h_t_440 h_t_441 h_t_442 h_t_443 h_t_444 h_t_445 h_t_446 h_t_447 h_t_448 h_t_449
  have h_t_451 : exactVal envT M₀ t_451 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_56 h_t_54 htv_lt128 rfl rfl rfl)
  have h_t_452 : exactVal envT M₀ t_452 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_451 htv_lt128 rfl) htv_lt128)
  have h_t_453 : exactVal envT M₀ t_453 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_452 h_t_451 htv_lt128 rfl rfl rfl)
  have h_t_454 : exactVal envT M₀ t_454 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_452 h_t_451 htv_lt128 rfl rfl rfl)
  have h_t_455 : exactVal envT M₀ t_455 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_454 htv_lt128 rfl) htv_lt128)
  have h_t_456 : exactVal envT M₀ t_456 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_455 h_t_454 htv_lt128 rfl rfl rfl)
  have h_t_457 : exactVal envT M₀ t_457 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_452 h_t_451 htv_lt128 rfl rfl rfl)
  have h_t_458 : exactVal envT M₀ t_458 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_457 htv_lt128 rfl) htv_lt128)
  have h_t_459 : exactVal envT M₀ t_459 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_458 h_t_457 htv_lt128 rfl rfl rfl)
  have h_t_460 : exactVal envT M₀ t_460 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_458 h_t_457 htv_lt128 rfl rfl rfl)
  have h_t_461 : exactVal envT M₀ t_461 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_460 htv_lt128 rfl) htv_lt128)
  have h_t_462 : exactVal envT M₀ t_462 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_461 h_t_460 htv_lt128 rfl rfl rfl)
  have h_t_463 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_463 := (maxOk_max (bc := 4294967295) h_t_101 (maxOk_max (bc := 1431655765) (maxOk_max (bc := 286331153) (maxOk_max (bc := 16843009) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_451 rfl) (hf_le 0 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 16) h_t_452 h_t_451 htv_lt128 rfl rfl rfl) rfl) (hf_le 16 rfl)) rfl) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_453 rfl) (hf_le 8 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 24) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_453 htv_lt128 rfl) htv_lt128) h_t_453 htv_lt128 rfl rfl rfl) rfl) (hf_le 24 rfl)) rfl) rfl) (maxOk_max (bc := 269488144) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_454 rfl) (hf_le 4 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 20) h_t_455 h_t_454 htv_lt128 rfl rfl rfl) rfl) (hf_le 20 rfl)) rfl) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_456 rfl) (hf_le 12 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 28) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_456 htv_lt128 rfl) htv_lt128) h_t_456 htv_lt128 rfl rfl rfl) rfl) (hf_le 28 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 67372036) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_457 rfl) (hf_le 2 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 18) h_t_458 h_t_457 htv_lt128 rfl rfl rfl) rfl) (hf_le 18 rfl)) rfl) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_459 rfl) (hf_le 10 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 26) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_459 htv_lt128 rfl) htv_lt128) h_t_459 htv_lt128 rfl rfl rfl) rfl) (hf_le 26 rfl)) rfl) rfl) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_460 rfl) (hf_le 6 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 22) h_t_461 h_t_460 htv_lt128 rfl rfl rfl) rfl) (hf_le 22 rfl)) rfl) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_462 rfl) (hf_le 14 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 30) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_462 htv_lt128 rfl) htv_lt128) h_t_462 htv_lt128 rfl rfl rfl) rfl) (hf_le 30 rfl)) rfl) rfl) rfl) rfl) rfl)
  have h_t_464 : exactVal envT M₀ t_464 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_57 htv_lt128 rfl) htv_lt128)
  have h_t_465 : exactVal envT M₀ t_465 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_464 h_t_57 htv_lt128 rfl rfl rfl)
  have h_t_466 : exactVal envT M₀ t_466 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_464 h_t_57 htv_lt128 rfl rfl rfl)
  have h_t_467 : exactVal envT M₀ t_467 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_466 htv_lt128 rfl) htv_lt128)
  have h_t_468 : exactVal envT M₀ t_468 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_467 h_t_466 htv_lt128 rfl rfl rfl)
  have h_t_469 : exactVal envT M₀ t_469 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_464 h_t_57 htv_lt128 rfl rfl rfl)
  have h_t_470 : exactVal envT M₀ t_470 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_469 htv_lt128 rfl) htv_lt128)
  have h_t_471 : exactVal envT M₀ t_471 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_470 h_t_469 htv_lt128 rfl rfl rfl)
  have h_t_472 : exactVal envT M₀ t_472 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_470 h_t_469 htv_lt128 rfl rfl rfl)
  have h_t_473 : exactVal envT M₀ t_473 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_472 htv_lt128 rfl) htv_lt128)
  have h_t_474 : exactVal envT M₀ t_474 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_473 h_t_472 htv_lt128 rfl rfl rfl)
  have h_t_475 : exactVal envT M₀ t_475 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_464 h_t_57 htv_lt128 rfl rfl rfl)
  have h_t_476 : exactVal envT M₀ t_476 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_475 htv_lt128 rfl) htv_lt128)
  have h_t_477 : exactVal envT M₀ t_477 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_476 h_t_475 htv_lt128 rfl rfl rfl)
  have h_t_478 : exactVal envT M₀ t_478 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_476 h_t_475 htv_lt128 rfl rfl rfl)
  have h_t_479 : exactVal envT M₀ t_479 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_478 htv_lt128 rfl) htv_lt128)
  have h_t_480 : exactVal envT M₀ t_480 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_479 h_t_478 htv_lt128 rfl rfl rfl)
  have h_t_481 : exactVal envT M₀ t_481 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_476 h_t_475 htv_lt128 rfl rfl rfl)
  have h_t_482 : exactVal envT M₀ t_482 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_481 htv_lt128 rfl) htv_lt128)
  have h_t_483 : exactVal envT M₀ t_483 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_482 h_t_481 htv_lt128 rfl rfl rfl)
  have h_t_484 : exactVal envT M₀ t_484 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_482 h_t_481 htv_lt128 rfl rfl rfl)
  have h_t_485 : exactVal envT M₀ t_485 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_484 htv_lt128 rfl) htv_lt128)
  have h_t_486 : exactVal envT M₀ t_486 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_485 h_t_484 htv_lt128 rfl rfl rfl)
  have h_t_487 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_487 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 572662306) (maxOk_max (bc := 33686018) (maxOk_max (bc := 131074) (maxOk_leaf h_t_58 (hf_le 17 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 1) h_t_464 h_t_57 htv_lt128 rfl rfl rfl) rfl) (hf_le 1 rfl)) rfl) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_465 rfl) (hf_le 25 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 9) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_465 htv_lt128 rfl) htv_lt128) h_t_465 htv_lt128 rfl rfl rfl) rfl) (hf_le 9 rfl)) rfl) rfl) (maxOk_max (bc := 538976288) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_466 rfl) (hf_le 21 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 5) h_t_467 h_t_466 htv_lt128 rfl rfl rfl) rfl) (hf_le 5 rfl)) rfl) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_468 rfl) (hf_le 29 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 13) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_468 htv_lt128 rfl) htv_lt128) h_t_468 htv_lt128 rfl rfl rfl) rfl) (hf_le 13 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 134744072) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_469 rfl) (hf_le 19 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 3) h_t_470 h_t_469 htv_lt128 rfl rfl rfl) rfl) (hf_le 3 rfl)) rfl) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_471 rfl) (hf_le 27 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 11) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_471 htv_lt128 rfl) htv_lt128) h_t_471 htv_lt128 rfl rfl rfl) rfl) (hf_le 11 rfl)) rfl) rfl) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_472 rfl) (hf_le 23 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 7) h_t_473 h_t_472 htv_lt128 rfl rfl rfl) rfl) (hf_le 7 rfl)) rfl) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_474 rfl) (hf_le 31 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 15) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_474 htv_lt128 rfl) htv_lt128) h_t_474 htv_lt128 rfl rfl rfl) rfl) (hf_le 15 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 286331153) (maxOk_max (bc := 16843009) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_475 rfl) (hf_le 16 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 0) h_t_476 h_t_475 htv_lt128 rfl rfl rfl) rfl) (hf_le 0 rfl)) rfl) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_477 rfl) (hf_le 24 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 8) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_477 htv_lt128 rfl) htv_lt128) h_t_477 htv_lt128 rfl rfl rfl) rfl) (hf_le 8 rfl)) rfl) rfl) (maxOk_max (bc := 269488144) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_478 rfl) (hf_le 20 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 4) h_t_479 h_t_478 htv_lt128 rfl rfl rfl) rfl) (hf_le 4 rfl)) rfl) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_480 rfl) (hf_le 28 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 12) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_480 htv_lt128 rfl) htv_lt128) h_t_480 htv_lt128 rfl rfl rfl) rfl) (hf_le 12 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 67372036) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_481 rfl) (hf_le 18 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 2) h_t_482 h_t_481 htv_lt128 rfl rfl rfl) rfl) (hf_le 2 rfl)) rfl) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_483 rfl) (hf_le 26 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 10) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_483 htv_lt128 rfl) htv_lt128) h_t_483 htv_lt128 rfl rfl rfl) rfl) (hf_le 10 rfl)) rfl) rfl) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_484 rfl) (hf_le 22 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 6) h_t_485 h_t_484 htv_lt128 rfl rfl rfl) rfl) (hf_le 6 rfl)) rfl) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_486 rfl) (hf_le 30 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 14) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_486 htv_lt128 rfl) htv_lt128) h_t_486 htv_lt128 rfl rfl rfl) rfl) (hf_le 14 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_54 h_t_56 h_t_101 h_t_451 h_t_452 h_t_453 h_t_454 h_t_455 h_t_456 h_t_457 h_t_458 h_t_459 h_t_460 h_t_461 h_t_462 h_t_57 h_t_464 h_t_465 h_t_466 h_t_467 h_t_468 h_t_469 h_t_470 h_t_471 h_t_472 h_t_473 h_t_474 h_t_475 h_t_476 h_t_477 h_t_478 h_t_479 h_t_480 h_t_481 h_t_482 h_t_483 h_t_484 h_t_485 h_t_486
  have h_t_488 : exactVal envT M₀ t_488 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_61 h_t_59 htv_lt128 rfl rfl rfl)
  have h_t_489 : exactVal envT M₀ t_489 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_61 h_t_59 htv_lt128 rfl rfl rfl)
  have h_t_490 : exactVal envT M₀ t_490 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_489 htv_lt128 rfl) htv_lt128)
  have h_t_491 : exactVal envT M₀ t_491 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_490 h_t_489 htv_lt128 rfl rfl rfl)
  have h_t_492 : exactVal envT M₀ t_492 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_61 h_t_59 htv_lt128 rfl rfl rfl)
  have h_t_493 : exactVal envT M₀ t_493 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_492 htv_lt128 rfl) htv_lt128)
  have h_t_494 : exactVal envT M₀ t_494 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_493 h_t_492 htv_lt128 rfl rfl rfl)
  have h_t_495 : exactVal envT M₀ t_495 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_493 h_t_492 htv_lt128 rfl rfl rfl)
  have h_t_496 : exactVal envT M₀ t_496 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_495 htv_lt128 rfl) htv_lt128)
  have h_t_497 : exactVal envT M₀ t_497 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_496 h_t_495 htv_lt128 rfl rfl rfl)
  have h_t_498 : exactVal envT M₀ t_498 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_61 h_t_59 htv_lt128 rfl rfl rfl)
  have h_t_499 : exactVal envT M₀ t_499 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_498 htv_lt128 rfl) htv_lt128)
  have h_t_500 : exactVal envT M₀ t_500 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_499 h_t_498 htv_lt128 rfl rfl rfl)
  have h_t_501 : exactVal envT M₀ t_501 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_499 h_t_498 htv_lt128 rfl rfl rfl)
  have h_t_502 : exactVal envT M₀ t_502 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_501 htv_lt128 rfl) htv_lt128)
  have h_t_503 : exactVal envT M₀ t_503 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_502 h_t_501 htv_lt128 rfl rfl rfl)
  have h_t_504 : exactVal envT M₀ t_504 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_499 h_t_498 htv_lt128 rfl rfl rfl)
  have h_t_505 : exactVal envT M₀ t_505 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_504 htv_lt128 rfl) htv_lt128)
  have h_t_506 : exactVal envT M₀ t_506 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_505 h_t_504 htv_lt128 rfl rfl rfl)
  have h_t_507 : exactVal envT M₀ t_507 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_505 h_t_504 htv_lt128 rfl rfl rfl)
  have h_t_508 : exactVal envT M₀ t_508 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_507 htv_lt128 rfl) htv_lt128)
  have h_t_509 : exactVal envT M₀ t_509 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_508 h_t_507 htv_lt128 rfl rfl rfl)
  have h_t_510 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_510 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 572662306) (maxOk_max (bc := 33686018) h_t_64 (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_488 rfl) (hf_le 1 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 17) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_488 htv_lt128 rfl) htv_lt128) h_t_488 htv_lt128 rfl rfl rfl) rfl) (hf_le 17 rfl)) rfl) rfl) (maxOk_max (bc := 538976288) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_489 rfl) (hf_le 13 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 29) h_t_490 h_t_489 htv_lt128 rfl rfl rfl) rfl) (hf_le 29 rfl)) rfl) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_491 rfl) (hf_le 5 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 21) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_491 htv_lt128 rfl) htv_lt128) h_t_491 htv_lt128 rfl rfl rfl) rfl) (hf_le 21 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 134744072) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_492 rfl) (hf_le 11 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 27) h_t_493 h_t_492 htv_lt128 rfl rfl rfl) rfl) (hf_le 27 rfl)) rfl) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_494 rfl) (hf_le 3 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 19) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_494 htv_lt128 rfl) htv_lt128) h_t_494 htv_lt128 rfl rfl rfl) rfl) (hf_le 19 rfl)) rfl) rfl) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_495 rfl) (hf_le 15 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 31) h_t_496 h_t_495 htv_lt128 rfl rfl rfl) rfl) (hf_le 31 rfl)) rfl) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_497 rfl) (hf_le 7 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 23) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_497 htv_lt128 rfl) htv_lt128) h_t_497 htv_lt128 rfl rfl rfl) rfl) (hf_le 23 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 286331153) (maxOk_max (bc := 16843009) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_498 rfl) (hf_le 8 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 24) h_t_499 h_t_498 htv_lt128 rfl rfl rfl) rfl) (hf_le 24 rfl)) rfl) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_500 rfl) (hf_le 0 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 16) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_500 htv_lt128 rfl) htv_lt128) h_t_500 htv_lt128 rfl rfl rfl) rfl) (hf_le 16 rfl)) rfl) rfl) (maxOk_max (bc := 269488144) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_501 rfl) (hf_le 12 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 28) h_t_502 h_t_501 htv_lt128 rfl rfl rfl) rfl) (hf_le 28 rfl)) rfl) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_503 rfl) (hf_le 4 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 20) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_503 htv_lt128 rfl) htv_lt128) h_t_503 htv_lt128 rfl rfl rfl) rfl) (hf_le 20 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 67372036) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_504 rfl) (hf_le 10 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 26) h_t_505 h_t_504 htv_lt128 rfl rfl rfl) rfl) (hf_le 26 rfl)) rfl) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_506 rfl) (hf_le 2 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 18) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_506 htv_lt128 rfl) htv_lt128) h_t_506 htv_lt128 rfl rfl rfl) rfl) (hf_le 18 rfl)) rfl) rfl) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_507 rfl) (hf_le 14 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 30) h_t_508 h_t_507 htv_lt128 rfl rfl rfl) rfl) (hf_le 30 rfl)) rfl) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_509 rfl) (hf_le 6 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 22) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_509 htv_lt128 rfl) htv_lt128) h_t_509 htv_lt128 rfl rfl rfl) rfl) (hf_le 22 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_59 h_t_61 h_t_64 h_t_488 h_t_489 h_t_490 h_t_491 h_t_492 h_t_493 h_t_494 h_t_495 h_t_496 h_t_497 h_t_498 h_t_499 h_t_500 h_t_501 h_t_502 h_t_503 h_t_504 h_t_505 h_t_506 h_t_507 h_t_508 h_t_509
  have h_t_511 : exactVal envT M₀ t_511 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_62 htv_lt128 rfl) htv_lt128)
  have h_t_512 : exactVal envT M₀ t_512 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_511 h_t_62 htv_lt128 rfl rfl rfl)
  have h_t_513 : exactVal envT M₀ t_513 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_511 h_t_62 htv_lt128 rfl rfl rfl)
  have h_t_514 : exactVal envT M₀ t_514 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_513 htv_lt128 rfl) htv_lt128)
  have h_t_515 : exactVal envT M₀ t_515 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_514 h_t_513 htv_lt128 rfl rfl rfl)
  have h_t_516 : exactVal envT M₀ t_516 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_511 h_t_62 htv_lt128 rfl rfl rfl)
  have h_t_517 : exactVal envT M₀ t_517 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_516 htv_lt128 rfl) htv_lt128)
  have h_t_518 : exactVal envT M₀ t_518 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_517 h_t_516 htv_lt128 rfl rfl rfl)
  have h_t_519 : exactVal envT M₀ t_519 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_517 h_t_516 htv_lt128 rfl rfl rfl)
  have h_t_520 : exactVal envT M₀ t_520 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_519 htv_lt128 rfl) htv_lt128)
  have h_t_521 : exactVal envT M₀ t_521 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_520 h_t_519 htv_lt128 rfl rfl rfl)
  have h_t_522 : exactVal envT M₀ t_522 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_511 h_t_62 htv_lt128 rfl rfl rfl)
  have h_t_523 : exactVal envT M₀ t_523 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_522 htv_lt128 rfl) htv_lt128)
  have h_t_524 : exactVal envT M₀ t_524 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_523 h_t_522 htv_lt128 rfl rfl rfl)
  have h_t_525 : exactVal envT M₀ t_525 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_523 h_t_522 htv_lt128 rfl rfl rfl)
  have h_t_526 : exactVal envT M₀ t_526 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_525 htv_lt128 rfl) htv_lt128)
  have h_t_527 : exactVal envT M₀ t_527 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_526 h_t_525 htv_lt128 rfl rfl rfl)
  have h_t_528 : exactVal envT M₀ t_528 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_523 h_t_522 htv_lt128 rfl rfl rfl)
  have h_t_529 : exactVal envT M₀ t_529 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_528 htv_lt128 rfl) htv_lt128)
  have h_t_530 : exactVal envT M₀ t_530 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_529 h_t_528 htv_lt128 rfl rfl rfl)
  have h_t_531 : exactVal envT M₀ t_531 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_529 h_t_528 htv_lt128 rfl rfl rfl)
  have h_t_532 : exactVal envT M₀ t_532 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_531 htv_lt128 rfl) htv_lt128)
  have h_t_533 : exactVal envT M₀ t_533 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_532 h_t_531 htv_lt128 rfl rfl rfl)
  have h_t_534 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_534 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 572662306) (maxOk_max (bc := 33686018) (maxOk_max (bc := 33554944) (maxOk_leaf h_t_63 (hf_le 25 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 9) h_t_511 h_t_62 htv_lt128 rfl rfl rfl) rfl) (hf_le 9 rfl)) rfl) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_512 rfl) (hf_le 17 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 1) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_512 htv_lt128 rfl) htv_lt128) h_t_512 htv_lt128 rfl rfl rfl) rfl) (hf_le 1 rfl)) rfl) rfl) (maxOk_max (bc := 538976288) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_513 rfl) (hf_le 29 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 13) h_t_514 h_t_513 htv_lt128 rfl rfl rfl) rfl) (hf_le 13 rfl)) rfl) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_515 rfl) (hf_le 21 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 5) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_515 htv_lt128 rfl) htv_lt128) h_t_515 htv_lt128 rfl rfl rfl) rfl) (hf_le 5 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 134744072) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_516 rfl) (hf_le 27 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 11) h_t_517 h_t_516 htv_lt128 rfl rfl rfl) rfl) (hf_le 11 rfl)) rfl) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_518 rfl) (hf_le 19 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 3) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_518 htv_lt128 rfl) htv_lt128) h_t_518 htv_lt128 rfl rfl rfl) rfl) (hf_le 3 rfl)) rfl) rfl) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_519 rfl) (hf_le 31 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 15) h_t_520 h_t_519 htv_lt128 rfl rfl rfl) rfl) (hf_le 15 rfl)) rfl) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_521 rfl) (hf_le 23 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 7) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_521 htv_lt128 rfl) htv_lt128) h_t_521 htv_lt128 rfl rfl rfl) rfl) (hf_le 7 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 286331153) (maxOk_max (bc := 16843009) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_522 rfl) (hf_le 24 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 8) h_t_523 h_t_522 htv_lt128 rfl rfl rfl) rfl) (hf_le 8 rfl)) rfl) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_524 rfl) (hf_le 16 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 0) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_524 htv_lt128 rfl) htv_lt128) h_t_524 htv_lt128 rfl rfl rfl) rfl) (hf_le 0 rfl)) rfl) rfl) (maxOk_max (bc := 269488144) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_525 rfl) (hf_le 28 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 12) h_t_526 h_t_525 htv_lt128 rfl rfl rfl) rfl) (hf_le 12 rfl)) rfl) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_527 rfl) (hf_le 20 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 4) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_527 htv_lt128 rfl) htv_lt128) h_t_527 htv_lt128 rfl rfl rfl) rfl) (hf_le 4 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 67372036) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_528 rfl) (hf_le 26 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 10) h_t_529 h_t_528 htv_lt128 rfl rfl rfl) rfl) (hf_le 10 rfl)) rfl) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_530 rfl) (hf_le 18 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 2) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_530 htv_lt128 rfl) htv_lt128) h_t_530 htv_lt128 rfl rfl rfl) rfl) (hf_le 2 rfl)) rfl) rfl) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_531 rfl) (hf_le 30 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 14) h_t_532 h_t_531 htv_lt128 rfl rfl rfl) rfl) (hf_le 14 rfl)) rfl) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_533 rfl) (hf_le 22 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 6) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_533 htv_lt128 rfl) htv_lt128) h_t_533 htv_lt128 rfl rfl rfl) rfl) (hf_le 6 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_62 h_t_511 h_t_512 h_t_513 h_t_514 h_t_515 h_t_516 h_t_517 h_t_518 h_t_519 h_t_520 h_t_521 h_t_522 h_t_523 h_t_524 h_t_525 h_t_526 h_t_527 h_t_528 h_t_529 h_t_530 h_t_531 h_t_532 h_t_533
  have h_t_535 : exactVal envT M₀ t_535 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_67 h_t_65 htv_lt128 rfl rfl rfl)
  have h_t_536 : exactVal envT M₀ t_536 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_535 htv_lt128 rfl) htv_lt128)
  have h_t_537 : exactVal envT M₀ t_537 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_536 h_t_535 htv_lt128 rfl rfl rfl)
  have h_t_538 : exactVal envT M₀ t_538 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_67 h_t_65 htv_lt128 rfl rfl rfl)
  have h_t_539 : exactVal envT M₀ t_539 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_538 htv_lt128 rfl) htv_lt128)
  have h_t_540 : exactVal envT M₀ t_540 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_539 h_t_538 htv_lt128 rfl rfl rfl)
  have h_t_541 : exactVal envT M₀ t_541 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_539 h_t_538 htv_lt128 rfl rfl rfl)
  have h_t_542 : exactVal envT M₀ t_542 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_541 htv_lt128 rfl) htv_lt128)
  have h_t_543 : exactVal envT M₀ t_543 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_542 h_t_541 htv_lt128 rfl rfl rfl)
  have h_t_544 : exactVal envT M₀ t_544 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_67 h_t_65 htv_lt128 rfl rfl rfl)
  have h_t_545 : exactVal envT M₀ t_545 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_544 htv_lt128 rfl) htv_lt128)
  have h_t_546 : exactVal envT M₀ t_546 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_545 h_t_544 htv_lt128 rfl rfl rfl)
  have h_t_547 : exactVal envT M₀ t_547 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_545 h_t_544 htv_lt128 rfl rfl rfl)
  have h_t_548 : exactVal envT M₀ t_548 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_547 htv_lt128 rfl) htv_lt128)
  have h_t_549 : exactVal envT M₀ t_549 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_548 h_t_547 htv_lt128 rfl rfl rfl)
  have h_t_550 : exactVal envT M₀ t_550 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_545 h_t_544 htv_lt128 rfl rfl rfl)
  have h_t_551 : exactVal envT M₀ t_551 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_550 htv_lt128 rfl) htv_lt128)
  have h_t_552 : exactVal envT M₀ t_552 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_551 h_t_550 htv_lt128 rfl rfl rfl)
  have h_t_553 : exactVal envT M₀ t_553 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_551 h_t_550 htv_lt128 rfl rfl rfl)
  have h_t_554 : exactVal envT M₀ t_554 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_553 htv_lt128 rfl) htv_lt128)
  have h_t_555 : exactVal envT M₀ t_555 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_554 h_t_553 htv_lt128 rfl rfl rfl)
  have h_t_556 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_556 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 572662306) h_t_76 (maxOk_max (bc := 33686018) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_535 rfl) (hf_le 1 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 17) h_t_536 h_t_535 htv_lt128 rfl rfl rfl) rfl) (hf_le 17 rfl)) rfl) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_537 rfl) (hf_le 9 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 25) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_537 htv_lt128 rfl) htv_lt128) h_t_537 htv_lt128 rfl rfl rfl) rfl) (hf_le 25 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_538 rfl) (hf_le 7 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 23) h_t_539 h_t_538 htv_lt128 rfl rfl rfl) rfl) (hf_le 23 rfl)) rfl) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_540 rfl) (hf_le 15 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 31) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_540 htv_lt128 rfl) htv_lt128) h_t_540 htv_lt128 rfl rfl rfl) rfl) (hf_le 31 rfl)) rfl) rfl) (maxOk_max (bc := 134744072) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_541 rfl) (hf_le 3 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 19) h_t_542 h_t_541 htv_lt128 rfl rfl rfl) rfl) (hf_le 19 rfl)) rfl) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_543 rfl) (hf_le 11 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 27) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_543 htv_lt128 rfl) htv_lt128) h_t_543 htv_lt128 rfl rfl rfl) rfl) (hf_le 27 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 286331153) (maxOk_max (bc := 269488144) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_544 rfl) (hf_le 4 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 20) h_t_545 h_t_544 htv_lt128 rfl rfl rfl) rfl) (hf_le 20 rfl)) rfl) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_546 rfl) (hf_le 12 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 28) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_546 htv_lt128 rfl) htv_lt128) h_t_546 htv_lt128 rfl rfl rfl) rfl) (hf_le 28 rfl)) rfl) rfl) (maxOk_max (bc := 16843009) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_547 rfl) (hf_le 0 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 16) h_t_548 h_t_547 htv_lt128 rfl rfl rfl) rfl) (hf_le 16 rfl)) rfl) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_549 rfl) (hf_le 8 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 24) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_549 htv_lt128 rfl) htv_lt128) h_t_549 htv_lt128 rfl rfl rfl) rfl) (hf_le 24 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_550 rfl) (hf_le 6 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 22) h_t_551 h_t_550 htv_lt128 rfl rfl rfl) rfl) (hf_le 22 rfl)) rfl) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_552 rfl) (hf_le 14 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 30) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_552 htv_lt128 rfl) htv_lt128) h_t_552 htv_lt128 rfl rfl rfl) rfl) (hf_le 30 rfl)) rfl) rfl) (maxOk_max (bc := 67372036) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_553 rfl) (hf_le 2 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 18) h_t_554 h_t_553 htv_lt128 rfl rfl rfl) rfl) (hf_le 18 rfl)) rfl) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_555 rfl) (hf_le 10 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 26) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_555 htv_lt128 rfl) htv_lt128) h_t_555 htv_lt128 rfl rfl rfl) rfl) (hf_le 26 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_65 h_t_67 h_t_76 h_t_535 h_t_536 h_t_537 h_t_538 h_t_539 h_t_540 h_t_541 h_t_542 h_t_543 h_t_544 h_t_545 h_t_546 h_t_547 h_t_548 h_t_549 h_t_550 h_t_551 h_t_552 h_t_553 h_t_554 h_t_555
  have h_t_557 : exactVal envT M₀ t_557 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_68 htv_lt128 rfl) htv_lt128)
  have h_t_558 : exactVal envT M₀ t_558 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_557 h_t_68 htv_lt128 rfl rfl rfl)
  have h_t_559 : exactVal envT M₀ t_559 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_557 h_t_68 htv_lt128 rfl rfl rfl)
  have h_t_560 : exactVal envT M₀ t_560 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_559 htv_lt128 rfl) htv_lt128)
  have h_t_561 : exactVal envT M₀ t_561 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_560 h_t_559 htv_lt128 rfl rfl rfl)
  have h_t_562 : exactVal envT M₀ t_562 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_557 h_t_68 htv_lt128 rfl rfl rfl)
  have h_t_563 : exactVal envT M₀ t_563 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_562 htv_lt128 rfl) htv_lt128)
  have h_t_564 : exactVal envT M₀ t_564 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_563 h_t_562 htv_lt128 rfl rfl rfl)
  have h_t_565 : exactVal envT M₀ t_565 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_563 h_t_562 htv_lt128 rfl rfl rfl)
  have h_t_566 : exactVal envT M₀ t_566 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_565 htv_lt128 rfl) htv_lt128)
  have h_t_567 : exactVal envT M₀ t_567 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_566 h_t_565 htv_lt128 rfl rfl rfl)
  have h_t_568 : exactVal envT M₀ t_568 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_557 h_t_68 htv_lt128 rfl rfl rfl)
  have h_t_569 : exactVal envT M₀ t_569 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_568 htv_lt128 rfl) htv_lt128)
  have h_t_570 : exactVal envT M₀ t_570 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_569 h_t_568 htv_lt128 rfl rfl rfl)
  have h_t_571 : exactVal envT M₀ t_571 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_569 h_t_568 htv_lt128 rfl rfl rfl)
  have h_t_572 : exactVal envT M₀ t_572 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_571 htv_lt128 rfl) htv_lt128)
  have h_t_573 : exactVal envT M₀ t_573 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_572 h_t_571 htv_lt128 rfl rfl rfl)
  have h_t_574 : exactVal envT M₀ t_574 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_569 h_t_568 htv_lt128 rfl rfl rfl)
  have h_t_575 : exactVal envT M₀ t_575 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_574 htv_lt128 rfl) htv_lt128)
  have h_t_576 : exactVal envT M₀ t_576 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_575 h_t_574 htv_lt128 rfl rfl rfl)
  have h_t_577 : exactVal envT M₀ t_577 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_575 h_t_574 htv_lt128 rfl rfl rfl)
  have h_t_578 : exactVal envT M₀ t_578 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_577 htv_lt128 rfl) htv_lt128)
  have h_t_579 : exactVal envT M₀ t_579 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_578 h_t_577 htv_lt128 rfl rfl rfl)
  have h_t_580 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_580 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 572662306) (maxOk_max (bc := 538976288) (maxOk_max (bc := 2097184) (maxOk_leaf h_t_69 (hf_le 21 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 5) h_t_557 h_t_68 htv_lt128 rfl rfl rfl) rfl) (hf_le 5 rfl)) rfl) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_558 rfl) (hf_le 29 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 13) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_558 htv_lt128 rfl) htv_lt128) h_t_558 htv_lt128 rfl rfl rfl) rfl) (hf_le 13 rfl)) rfl) rfl) (maxOk_max (bc := 33686018) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_559 rfl) (hf_le 17 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 1) h_t_560 h_t_559 htv_lt128 rfl rfl rfl) rfl) (hf_le 1 rfl)) rfl) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_561 rfl) (hf_le 25 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 9) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_561 htv_lt128 rfl) htv_lt128) h_t_561 htv_lt128 rfl rfl rfl) rfl) (hf_le 9 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_562 rfl) (hf_le 23 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 7) h_t_563 h_t_562 htv_lt128 rfl rfl rfl) rfl) (hf_le 7 rfl)) rfl) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_564 rfl) (hf_le 31 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 15) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_564 htv_lt128 rfl) htv_lt128) h_t_564 htv_lt128 rfl rfl rfl) rfl) (hf_le 15 rfl)) rfl) rfl) (maxOk_max (bc := 134744072) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_565 rfl) (hf_le 19 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 3) h_t_566 h_t_565 htv_lt128 rfl rfl rfl) rfl) (hf_le 3 rfl)) rfl) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_567 rfl) (hf_le 27 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 11) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_567 htv_lt128 rfl) htv_lt128) h_t_567 htv_lt128 rfl rfl rfl) rfl) (hf_le 11 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 286331153) (maxOk_max (bc := 269488144) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_568 rfl) (hf_le 20 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 4) h_t_569 h_t_568 htv_lt128 rfl rfl rfl) rfl) (hf_le 4 rfl)) rfl) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_570 rfl) (hf_le 28 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 12) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_570 htv_lt128 rfl) htv_lt128) h_t_570 htv_lt128 rfl rfl rfl) rfl) (hf_le 12 rfl)) rfl) rfl) (maxOk_max (bc := 16843009) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_571 rfl) (hf_le 16 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 0) h_t_572 h_t_571 htv_lt128 rfl rfl rfl) rfl) (hf_le 0 rfl)) rfl) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_573 rfl) (hf_le 24 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 8) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_573 htv_lt128 rfl) htv_lt128) h_t_573 htv_lt128 rfl rfl rfl) rfl) (hf_le 8 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_574 rfl) (hf_le 22 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 6) h_t_575 h_t_574 htv_lt128 rfl rfl rfl) rfl) (hf_le 6 rfl)) rfl) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_576 rfl) (hf_le 30 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 14) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_576 htv_lt128 rfl) htv_lt128) h_t_576 htv_lt128 rfl rfl rfl) rfl) (hf_le 14 rfl)) rfl) rfl) (maxOk_max (bc := 67372036) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_577 rfl) (hf_le 18 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 2) h_t_578 h_t_577 htv_lt128 rfl rfl rfl) rfl) (hf_le 2 rfl)) rfl) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_579 rfl) (hf_le 26 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 10) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_579 htv_lt128 rfl) htv_lt128) h_t_579 htv_lt128 rfl rfl rfl) rfl) (hf_le 10 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_68 h_t_557 h_t_558 h_t_559 h_t_560 h_t_561 h_t_562 h_t_563 h_t_564 h_t_565 h_t_566 h_t_567 h_t_568 h_t_569 h_t_570 h_t_571 h_t_572 h_t_573 h_t_574 h_t_575 h_t_576 h_t_577 h_t_578 h_t_579
  have h_t_581 : exactVal envT M₀ t_581 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_72 h_t_70 htv_lt128 rfl rfl rfl)
  have h_t_582 : exactVal envT M₀ t_582 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_72 h_t_70 htv_lt128 rfl rfl rfl)
  have h_t_583 : exactVal envT M₀ t_583 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_582 htv_lt128 rfl) htv_lt128)
  have h_t_584 : exactVal envT M₀ t_584 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_583 h_t_582 htv_lt128 rfl rfl rfl)
  have h_t_585 : exactVal envT M₀ t_585 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_72 h_t_70 htv_lt128 rfl rfl rfl)
  have h_t_586 : exactVal envT M₀ t_586 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_585 htv_lt128 rfl) htv_lt128)
  have h_t_587 : exactVal envT M₀ t_587 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_586 h_t_585 htv_lt128 rfl rfl rfl)
  have h_t_588 : exactVal envT M₀ t_588 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_586 h_t_585 htv_lt128 rfl rfl rfl)
  have h_t_589 : exactVal envT M₀ t_589 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_588 htv_lt128 rfl) htv_lt128)
  have h_t_590 : exactVal envT M₀ t_590 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_589 h_t_588 htv_lt128 rfl rfl rfl)
  have h_t_591 : exactVal envT M₀ t_591 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_72 h_t_70 htv_lt128 rfl rfl rfl)
  have h_t_592 : exactVal envT M₀ t_592 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_591 htv_lt128 rfl) htv_lt128)
  have h_t_593 : exactVal envT M₀ t_593 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_592 h_t_591 htv_lt128 rfl rfl rfl)
  have h_t_594 : exactVal envT M₀ t_594 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_592 h_t_591 htv_lt128 rfl rfl rfl)
  have h_t_595 : exactVal envT M₀ t_595 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_594 htv_lt128 rfl) htv_lt128)
  have h_t_596 : exactVal envT M₀ t_596 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_595 h_t_594 htv_lt128 rfl rfl rfl)
  have h_t_597 : exactVal envT M₀ t_597 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_592 h_t_591 htv_lt128 rfl rfl rfl)
  have h_t_598 : exactVal envT M₀ t_598 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_597 htv_lt128 rfl) htv_lt128)
  have h_t_599 : exactVal envT M₀ t_599 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_598 h_t_597 htv_lt128 rfl rfl rfl)
  have h_t_600 : exactVal envT M₀ t_600 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_598 h_t_597 htv_lt128 rfl rfl rfl)
  have h_t_601 : exactVal envT M₀ t_601 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_600 htv_lt128 rfl) htv_lt128)
  have h_t_602 : exactVal envT M₀ t_602 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_601 h_t_600 htv_lt128 rfl rfl rfl)
  have h_t_603 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_603 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 572662306) (maxOk_max (bc := 538976288) h_t_75 (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_581 rfl) (hf_le 5 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 21) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_581 htv_lt128 rfl) htv_lt128) h_t_581 htv_lt128 rfl rfl rfl) rfl) (hf_le 21 rfl)) rfl) rfl) (maxOk_max (bc := 33686018) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_582 rfl) (hf_le 9 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 25) h_t_583 h_t_582 htv_lt128 rfl rfl rfl) rfl) (hf_le 25 rfl)) rfl) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_584 rfl) (hf_le 1 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 17) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_584 htv_lt128 rfl) htv_lt128) h_t_584 htv_lt128 rfl rfl rfl) rfl) (hf_le 17 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_585 rfl) (hf_le 15 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 31) h_t_586 h_t_585 htv_lt128 rfl rfl rfl) rfl) (hf_le 31 rfl)) rfl) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_587 rfl) (hf_le 7 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 23) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_587 htv_lt128 rfl) htv_lt128) h_t_587 htv_lt128 rfl rfl rfl) rfl) (hf_le 23 rfl)) rfl) rfl) (maxOk_max (bc := 134744072) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_588 rfl) (hf_le 11 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 27) h_t_589 h_t_588 htv_lt128 rfl rfl rfl) rfl) (hf_le 27 rfl)) rfl) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_590 rfl) (hf_le 3 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 19) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_590 htv_lt128 rfl) htv_lt128) h_t_590 htv_lt128 rfl rfl rfl) rfl) (hf_le 19 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 286331153) (maxOk_max (bc := 269488144) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_591 rfl) (hf_le 12 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 28) h_t_592 h_t_591 htv_lt128 rfl rfl rfl) rfl) (hf_le 28 rfl)) rfl) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_593 rfl) (hf_le 4 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 20) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_593 htv_lt128 rfl) htv_lt128) h_t_593 htv_lt128 rfl rfl rfl) rfl) (hf_le 20 rfl)) rfl) rfl) (maxOk_max (bc := 16843009) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_594 rfl) (hf_le 8 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 24) h_t_595 h_t_594 htv_lt128 rfl rfl rfl) rfl) (hf_le 24 rfl)) rfl) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_596 rfl) (hf_le 0 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 16) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_596 htv_lt128 rfl) htv_lt128) h_t_596 htv_lt128 rfl rfl rfl) rfl) (hf_le 16 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_597 rfl) (hf_le 14 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 30) h_t_598 h_t_597 htv_lt128 rfl rfl rfl) rfl) (hf_le 30 rfl)) rfl) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_599 rfl) (hf_le 6 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 22) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_599 htv_lt128 rfl) htv_lt128) h_t_599 htv_lt128 rfl rfl rfl) rfl) (hf_le 22 rfl)) rfl) rfl) (maxOk_max (bc := 67372036) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_600 rfl) (hf_le 10 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 26) h_t_601 h_t_600 htv_lt128 rfl rfl rfl) rfl) (hf_le 26 rfl)) rfl) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_602 rfl) (hf_le 2 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 18) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_602 htv_lt128 rfl) htv_lt128) h_t_602 htv_lt128 rfl rfl rfl) rfl) (hf_le 18 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_70 h_t_72 h_t_75 h_t_581 h_t_582 h_t_583 h_t_584 h_t_585 h_t_586 h_t_587 h_t_588 h_t_589 h_t_590 h_t_591 h_t_592 h_t_593 h_t_594 h_t_595 h_t_596 h_t_597 h_t_598 h_t_599 h_t_600 h_t_601 h_t_602
  have h_t_604 : exactVal envT M₀ t_604 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_73 htv_lt128 rfl) htv_lt128)
  have h_t_605 : exactVal envT M₀ t_605 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_604 h_t_73 htv_lt128 rfl rfl rfl)
  have h_t_606 : exactVal envT M₀ t_606 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_604 h_t_73 htv_lt128 rfl rfl rfl)
  have h_t_607 : exactVal envT M₀ t_607 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_606 htv_lt128 rfl) htv_lt128)
  have h_t_608 : exactVal envT M₀ t_608 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_607 h_t_606 htv_lt128 rfl rfl rfl)
  have h_t_609 : exactVal envT M₀ t_609 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_604 h_t_73 htv_lt128 rfl rfl rfl)
  have h_t_610 : exactVal envT M₀ t_610 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_609 htv_lt128 rfl) htv_lt128)
  have h_t_611 : exactVal envT M₀ t_611 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_610 h_t_609 htv_lt128 rfl rfl rfl)
  have h_t_612 : exactVal envT M₀ t_612 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_610 h_t_609 htv_lt128 rfl rfl rfl)
  have h_t_613 : exactVal envT M₀ t_613 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_612 htv_lt128 rfl) htv_lt128)
  have h_t_614 : exactVal envT M₀ t_614 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_613 h_t_612 htv_lt128 rfl rfl rfl)
  have h_t_615 : exactVal envT M₀ t_615 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_604 h_t_73 htv_lt128 rfl rfl rfl)
  have h_t_616 : exactVal envT M₀ t_616 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_615 htv_lt128 rfl) htv_lt128)
  have h_t_617 : exactVal envT M₀ t_617 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_616 h_t_615 htv_lt128 rfl rfl rfl)
  have h_t_618 : exactVal envT M₀ t_618 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_616 h_t_615 htv_lt128 rfl rfl rfl)
  have h_t_619 : exactVal envT M₀ t_619 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_618 htv_lt128 rfl) htv_lt128)
  have h_t_620 : exactVal envT M₀ t_620 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_619 h_t_618 htv_lt128 rfl rfl rfl)
  have h_t_621 : exactVal envT M₀ t_621 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_616 h_t_615 htv_lt128 rfl rfl rfl)
  have h_t_622 : exactVal envT M₀ t_622 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_621 htv_lt128 rfl) htv_lt128)
  have h_t_623 : exactVal envT M₀ t_623 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_622 h_t_621 htv_lt128 rfl rfl rfl)
  have h_t_624 : exactVal envT M₀ t_624 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_622 h_t_621 htv_lt128 rfl rfl rfl)
  have h_t_625 : exactVal envT M₀ t_625 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_624 htv_lt128 rfl) htv_lt128)
  have h_t_626 : exactVal envT M₀ t_626 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_625 h_t_624 htv_lt128 rfl rfl rfl)
  have h_t_627 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_627 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 572662306) (maxOk_max (bc := 538976288) (maxOk_max (bc := 536879104) (maxOk_leaf h_t_74 (hf_le 29 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 13) h_t_604 h_t_73 htv_lt128 rfl rfl rfl) rfl) (hf_le 13 rfl)) rfl) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_605 rfl) (hf_le 21 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 5) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_605 htv_lt128 rfl) htv_lt128) h_t_605 htv_lt128 rfl rfl rfl) rfl) (hf_le 5 rfl)) rfl) rfl) (maxOk_max (bc := 33686018) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_606 rfl) (hf_le 25 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 9) h_t_607 h_t_606 htv_lt128 rfl rfl rfl) rfl) (hf_le 9 rfl)) rfl) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_608 rfl) (hf_le 17 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 1) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_608 htv_lt128 rfl) htv_lt128) h_t_608 htv_lt128 rfl rfl rfl) rfl) (hf_le 1 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_609 rfl) (hf_le 31 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 15) h_t_610 h_t_609 htv_lt128 rfl rfl rfl) rfl) (hf_le 15 rfl)) rfl) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_611 rfl) (hf_le 23 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 7) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_611 htv_lt128 rfl) htv_lt128) h_t_611 htv_lt128 rfl rfl rfl) rfl) (hf_le 7 rfl)) rfl) rfl) (maxOk_max (bc := 134744072) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_612 rfl) (hf_le 27 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 11) h_t_613 h_t_612 htv_lt128 rfl rfl rfl) rfl) (hf_le 11 rfl)) rfl) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_614 rfl) (hf_le 19 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 3) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_614 htv_lt128 rfl) htv_lt128) h_t_614 htv_lt128 rfl rfl rfl) rfl) (hf_le 3 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 286331153) (maxOk_max (bc := 269488144) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_615 rfl) (hf_le 28 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 12) h_t_616 h_t_615 htv_lt128 rfl rfl rfl) rfl) (hf_le 12 rfl)) rfl) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_617 rfl) (hf_le 20 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 4) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_617 htv_lt128 rfl) htv_lt128) h_t_617 htv_lt128 rfl rfl rfl) rfl) (hf_le 4 rfl)) rfl) rfl) (maxOk_max (bc := 16843009) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_618 rfl) (hf_le 24 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 8) h_t_619 h_t_618 htv_lt128 rfl rfl rfl) rfl) (hf_le 8 rfl)) rfl) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_620 rfl) (hf_le 16 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 0) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_620 htv_lt128 rfl) htv_lt128) h_t_620 htv_lt128 rfl rfl rfl) rfl) (hf_le 0 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_621 rfl) (hf_le 30 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 14) h_t_622 h_t_621 htv_lt128 rfl rfl rfl) rfl) (hf_le 14 rfl)) rfl) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_623 rfl) (hf_le 22 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 6) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_623 htv_lt128 rfl) htv_lt128) h_t_623 htv_lt128 rfl rfl rfl) rfl) (hf_le 6 rfl)) rfl) rfl) (maxOk_max (bc := 67372036) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_624 rfl) (hf_le 26 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 10) h_t_625 h_t_624 htv_lt128 rfl rfl rfl) rfl) (hf_le 10 rfl)) rfl) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_626 rfl) (hf_le 18 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 2) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_626 htv_lt128 rfl) htv_lt128) h_t_626 htv_lt128 rfl rfl rfl) rfl) (hf_le 2 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_73 h_t_604 h_t_605 h_t_606 h_t_607 h_t_608 h_t_609 h_t_610 h_t_611 h_t_612 h_t_613 h_t_614 h_t_615 h_t_616 h_t_617 h_t_618 h_t_619 h_t_620 h_t_621 h_t_622 h_t_623 h_t_624 h_t_625 h_t_626
  have h_t_628 : exactVal envT M₀ t_628 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_79 h_t_77 htv_lt128 rfl rfl rfl)
  have h_t_629 : exactVal envT M₀ t_629 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_628 htv_lt128 rfl) htv_lt128)
  have h_t_630 : exactVal envT M₀ t_630 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_629 h_t_628 htv_lt128 rfl rfl rfl)
  have h_t_631 : exactVal envT M₀ t_631 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_629 h_t_628 htv_lt128 rfl rfl rfl)
  have h_t_632 : exactVal envT M₀ t_632 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_631 htv_lt128 rfl) htv_lt128)
  have h_t_633 : exactVal envT M₀ t_633 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_632 h_t_631 htv_lt128 rfl rfl rfl)
  have h_t_634 : exactVal envT M₀ t_634 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_79 h_t_77 htv_lt128 rfl rfl rfl)
  have h_t_635 : exactVal envT M₀ t_635 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_634 htv_lt128 rfl) htv_lt128)
  have h_t_636 : exactVal envT M₀ t_636 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_635 h_t_634 htv_lt128 rfl rfl rfl)
  have h_t_637 : exactVal envT M₀ t_637 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_635 h_t_634 htv_lt128 rfl rfl rfl)
  have h_t_638 : exactVal envT M₀ t_638 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_637 htv_lt128 rfl) htv_lt128)
  have h_t_639 : exactVal envT M₀ t_639 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_638 h_t_637 htv_lt128 rfl rfl rfl)
  have h_t_640 : exactVal envT M₀ t_640 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_635 h_t_634 htv_lt128 rfl rfl rfl)
  have h_t_641 : exactVal envT M₀ t_641 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_640 htv_lt128 rfl) htv_lt128)
  have h_t_642 : exactVal envT M₀ t_642 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_641 h_t_640 htv_lt128 rfl rfl rfl)
  have h_t_643 : exactVal envT M₀ t_643 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_641 h_t_640 htv_lt128 rfl rfl rfl)
  have h_t_644 : exactVal envT M₀ t_644 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_643 htv_lt128 rfl) htv_lt128)
  have h_t_645 : exactVal envT M₀ t_645 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_644 h_t_643 htv_lt128 rfl rfl rfl)
  have h_t_646 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_646 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 2863311530) h_t_100 (maxOk_max (bc := 572662306) (maxOk_max (bc := 33686018) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_628 rfl) (hf_le 1 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 17) h_t_629 h_t_628 htv_lt128 rfl rfl rfl) rfl) (hf_le 17 rfl)) rfl) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_630 rfl) (hf_le 9 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 25) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_630 htv_lt128 rfl) htv_lt128) h_t_630 htv_lt128 rfl rfl rfl) rfl) (hf_le 25 rfl)) rfl) rfl) (maxOk_max (bc := 538976288) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_631 rfl) (hf_le 5 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 21) h_t_632 h_t_631 htv_lt128 rfl rfl rfl) rfl) (hf_le 21 rfl)) rfl) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_633 rfl) (hf_le 13 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 29) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_633 htv_lt128 rfl) htv_lt128) h_t_633 htv_lt128 rfl rfl rfl) rfl) (hf_le 29 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 67372036) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_634 rfl) (hf_le 2 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 18) h_t_635 h_t_634 htv_lt128 rfl rfl rfl) rfl) (hf_le 18 rfl)) rfl) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_636 rfl) (hf_le 10 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 26) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_636 htv_lt128 rfl) htv_lt128) h_t_636 htv_lt128 rfl rfl rfl) rfl) (hf_le 26 rfl)) rfl) rfl) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_637 rfl) (hf_le 6 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 22) h_t_638 h_t_637 htv_lt128 rfl rfl rfl) rfl) (hf_le 22 rfl)) rfl) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_639 rfl) (hf_le 14 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 30) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_639 htv_lt128 rfl) htv_lt128) h_t_639 htv_lt128 rfl rfl rfl) rfl) (hf_le 30 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 286331153) (maxOk_max (bc := 16843009) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_640 rfl) (hf_le 0 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 16) h_t_641 h_t_640 htv_lt128 rfl rfl rfl) rfl) (hf_le 16 rfl)) rfl) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_642 rfl) (hf_le 8 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 24) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_642 htv_lt128 rfl) htv_lt128) h_t_642 htv_lt128 rfl rfl rfl) rfl) (hf_le 24 rfl)) rfl) rfl) (maxOk_max (bc := 269488144) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_643 rfl) (hf_le 4 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 20) h_t_644 h_t_643 htv_lt128 rfl rfl rfl) rfl) (hf_le 20 rfl)) rfl) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_645 rfl) (hf_le 12 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 28) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_645 htv_lt128 rfl) htv_lt128) h_t_645 htv_lt128 rfl rfl rfl) rfl) (hf_le 28 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_77 h_t_79 h_t_100 h_t_628 h_t_629 h_t_630 h_t_631 h_t_632 h_t_633 h_t_634 h_t_635 h_t_636 h_t_637 h_t_638 h_t_639 h_t_640 h_t_641 h_t_642 h_t_643 h_t_644 h_t_645
  have h_t_647 : exactVal envT M₀ t_647 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_80 htv_lt128 rfl) htv_lt128)
  have h_t_648 : exactVal envT M₀ t_648 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_647 h_t_80 htv_lt128 rfl rfl rfl)
  have h_t_649 : exactVal envT M₀ t_649 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_647 h_t_80 htv_lt128 rfl rfl rfl)
  have h_t_650 : exactVal envT M₀ t_650 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_649 htv_lt128 rfl) htv_lt128)
  have h_t_651 : exactVal envT M₀ t_651 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_650 h_t_649 htv_lt128 rfl rfl rfl)
  have h_t_652 : exactVal envT M₀ t_652 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_647 h_t_80 htv_lt128 rfl rfl rfl)
  have h_t_653 : exactVal envT M₀ t_653 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_652 htv_lt128 rfl) htv_lt128)
  have h_t_654 : exactVal envT M₀ t_654 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_653 h_t_652 htv_lt128 rfl rfl rfl)
  have h_t_655 : exactVal envT M₀ t_655 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_653 h_t_652 htv_lt128 rfl rfl rfl)
  have h_t_656 : exactVal envT M₀ t_656 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_655 htv_lt128 rfl) htv_lt128)
  have h_t_657 : exactVal envT M₀ t_657 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_656 h_t_655 htv_lt128 rfl rfl rfl)
  have h_t_658 : exactVal envT M₀ t_658 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_647 h_t_80 htv_lt128 rfl rfl rfl)
  have h_t_659 : exactVal envT M₀ t_659 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_658 htv_lt128 rfl) htv_lt128)
  have h_t_660 : exactVal envT M₀ t_660 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_659 h_t_658 htv_lt128 rfl rfl rfl)
  have h_t_661 : exactVal envT M₀ t_661 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_659 h_t_658 htv_lt128 rfl rfl rfl)
  have h_t_662 : exactVal envT M₀ t_662 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_661 htv_lt128 rfl) htv_lt128)
  have h_t_663 : exactVal envT M₀ t_663 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_662 h_t_661 htv_lt128 rfl rfl rfl)
  have h_t_664 : exactVal envT M₀ t_664 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_659 h_t_658 htv_lt128 rfl rfl rfl)
  have h_t_665 : exactVal envT M₀ t_665 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_664 htv_lt128 rfl) htv_lt128)
  have h_t_666 : exactVal envT M₀ t_666 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_665 h_t_664 htv_lt128 rfl rfl rfl)
  have h_t_667 : exactVal envT M₀ t_667 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_665 h_t_664 htv_lt128 rfl rfl rfl)
  have h_t_668 : exactVal envT M₀ t_668 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_667 htv_lt128 rfl) htv_lt128)
  have h_t_669 : exactVal envT M₀ t_669 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_668 h_t_667 htv_lt128 rfl rfl rfl)
  have h_t_670 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_670 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 134744072) (maxOk_max (bc := 524296) (maxOk_leaf h_t_81 (hf_le 19 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 3) h_t_647 h_t_80 htv_lt128 rfl rfl rfl) rfl) (hf_le 3 rfl)) rfl) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_648 rfl) (hf_le 27 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 11) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_648 htv_lt128 rfl) htv_lt128) h_t_648 htv_lt128 rfl rfl rfl) rfl) (hf_le 11 rfl)) rfl) rfl) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_649 rfl) (hf_le 23 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 7) h_t_650 h_t_649 htv_lt128 rfl rfl rfl) rfl) (hf_le 7 rfl)) rfl) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_651 rfl) (hf_le 31 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 15) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_651 htv_lt128 rfl) htv_lt128) h_t_651 htv_lt128 rfl rfl rfl) rfl) (hf_le 15 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 572662306) (maxOk_max (bc := 33686018) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_652 rfl) (hf_le 17 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 1) h_t_653 h_t_652 htv_lt128 rfl rfl rfl) rfl) (hf_le 1 rfl)) rfl) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_654 rfl) (hf_le 25 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 9) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_654 htv_lt128 rfl) htv_lt128) h_t_654 htv_lt128 rfl rfl rfl) rfl) (hf_le 9 rfl)) rfl) rfl) (maxOk_max (bc := 538976288) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_655 rfl) (hf_le 21 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 5) h_t_656 h_t_655 htv_lt128 rfl rfl rfl) rfl) (hf_le 5 rfl)) rfl) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_657 rfl) (hf_le 29 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 13) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_657 htv_lt128 rfl) htv_lt128) h_t_657 htv_lt128 rfl rfl rfl) rfl) (hf_le 13 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 67372036) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_658 rfl) (hf_le 18 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 2) h_t_659 h_t_658 htv_lt128 rfl rfl rfl) rfl) (hf_le 2 rfl)) rfl) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_660 rfl) (hf_le 26 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 10) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_660 htv_lt128 rfl) htv_lt128) h_t_660 htv_lt128 rfl rfl rfl) rfl) (hf_le 10 rfl)) rfl) rfl) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_661 rfl) (hf_le 22 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 6) h_t_662 h_t_661 htv_lt128 rfl rfl rfl) rfl) (hf_le 6 rfl)) rfl) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_663 rfl) (hf_le 30 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 14) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_663 htv_lt128 rfl) htv_lt128) h_t_663 htv_lt128 rfl rfl rfl) rfl) (hf_le 14 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 286331153) (maxOk_max (bc := 16843009) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_664 rfl) (hf_le 16 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 0) h_t_665 h_t_664 htv_lt128 rfl rfl rfl) rfl) (hf_le 0 rfl)) rfl) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_666 rfl) (hf_le 24 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 8) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_666 htv_lt128 rfl) htv_lt128) h_t_666 htv_lt128 rfl rfl rfl) rfl) (hf_le 8 rfl)) rfl) rfl) (maxOk_max (bc := 269488144) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_667 rfl) (hf_le 20 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 4) h_t_668 h_t_667 htv_lt128 rfl rfl rfl) rfl) (hf_le 4 rfl)) rfl) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_669 rfl) (hf_le 28 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 12) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_669 htv_lt128 rfl) htv_lt128) h_t_669 htv_lt128 rfl rfl rfl) rfl) (hf_le 12 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_80 h_t_647 h_t_648 h_t_649 h_t_650 h_t_651 h_t_652 h_t_653 h_t_654 h_t_655 h_t_656 h_t_657 h_t_658 h_t_659 h_t_660 h_t_661 h_t_662 h_t_663 h_t_664 h_t_665 h_t_666 h_t_667 h_t_668 h_t_669
  have h_t_671 : exactVal envT M₀ t_671 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_84 h_t_82 htv_lt128 rfl rfl rfl)
  have h_t_672 : exactVal envT M₀ t_672 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_84 h_t_82 htv_lt128 rfl rfl rfl)
  have h_t_673 : exactVal envT M₀ t_673 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_672 htv_lt128 rfl) htv_lt128)
  have h_t_674 : exactVal envT M₀ t_674 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_673 h_t_672 htv_lt128 rfl rfl rfl)
  have h_t_675 : exactVal envT M₀ t_675 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_84 h_t_82 htv_lt128 rfl rfl rfl)
  have h_t_676 : exactVal envT M₀ t_676 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_675 htv_lt128 rfl) htv_lt128)
  have h_t_677 : exactVal envT M₀ t_677 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_676 h_t_675 htv_lt128 rfl rfl rfl)
  have h_t_678 : exactVal envT M₀ t_678 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_676 h_t_675 htv_lt128 rfl rfl rfl)
  have h_t_679 : exactVal envT M₀ t_679 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_678 htv_lt128 rfl) htv_lt128)
  have h_t_680 : exactVal envT M₀ t_680 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_679 h_t_678 htv_lt128 rfl rfl rfl)
  have h_t_681 : exactVal envT M₀ t_681 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_84 h_t_82 htv_lt128 rfl rfl rfl)
  have h_t_682 : exactVal envT M₀ t_682 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_681 htv_lt128 rfl) htv_lt128)
  have h_t_683 : exactVal envT M₀ t_683 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_682 h_t_681 htv_lt128 rfl rfl rfl)
  have h_t_684 : exactVal envT M₀ t_684 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_682 h_t_681 htv_lt128 rfl rfl rfl)
  have h_t_685 : exactVal envT M₀ t_685 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_684 htv_lt128 rfl) htv_lt128)
  have h_t_686 : exactVal envT M₀ t_686 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_685 h_t_684 htv_lt128 rfl rfl rfl)
  have h_t_687 : exactVal envT M₀ t_687 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_682 h_t_681 htv_lt128 rfl rfl rfl)
  have h_t_688 : exactVal envT M₀ t_688 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_687 htv_lt128 rfl) htv_lt128)
  have h_t_689 : exactVal envT M₀ t_689 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_688 h_t_687 htv_lt128 rfl rfl rfl)
  have h_t_690 : exactVal envT M₀ t_690 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_688 h_t_687 htv_lt128 rfl rfl rfl)
  have h_t_691 : exactVal envT M₀ t_691 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_690 htv_lt128 rfl) htv_lt128)
  have h_t_692 : exactVal envT M₀ t_692 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_691 h_t_690 htv_lt128 rfl rfl rfl)
  have h_t_693 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_693 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 134744072) h_t_87 (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_671 rfl) (hf_le 3 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 19) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_671 htv_lt128 rfl) htv_lt128) h_t_671 htv_lt128 rfl rfl rfl) rfl) (hf_le 19 rfl)) rfl) rfl) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_672 rfl) (hf_le 15 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 31) h_t_673 h_t_672 htv_lt128 rfl rfl rfl) rfl) (hf_le 31 rfl)) rfl) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_674 rfl) (hf_le 7 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 23) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_674 htv_lt128 rfl) htv_lt128) h_t_674 htv_lt128 rfl rfl rfl) rfl) (hf_le 23 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 572662306) (maxOk_max (bc := 33686018) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_675 rfl) (hf_le 9 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 25) h_t_676 h_t_675 htv_lt128 rfl rfl rfl) rfl) (hf_le 25 rfl)) rfl) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_677 rfl) (hf_le 1 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 17) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_677 htv_lt128 rfl) htv_lt128) h_t_677 htv_lt128 rfl rfl rfl) rfl) (hf_le 17 rfl)) rfl) rfl) (maxOk_max (bc := 538976288) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_678 rfl) (hf_le 13 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 29) h_t_679 h_t_678 htv_lt128 rfl rfl rfl) rfl) (hf_le 29 rfl)) rfl) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_680 rfl) (hf_le 5 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 21) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_680 htv_lt128 rfl) htv_lt128) h_t_680 htv_lt128 rfl rfl rfl) rfl) (hf_le 21 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 67372036) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_681 rfl) (hf_le 10 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 26) h_t_682 h_t_681 htv_lt128 rfl rfl rfl) rfl) (hf_le 26 rfl)) rfl) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_683 rfl) (hf_le 2 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 18) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_683 htv_lt128 rfl) htv_lt128) h_t_683 htv_lt128 rfl rfl rfl) rfl) (hf_le 18 rfl)) rfl) rfl) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_684 rfl) (hf_le 14 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 30) h_t_685 h_t_684 htv_lt128 rfl rfl rfl) rfl) (hf_le 30 rfl)) rfl) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_686 rfl) (hf_le 6 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 22) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_686 htv_lt128 rfl) htv_lt128) h_t_686 htv_lt128 rfl rfl rfl) rfl) (hf_le 22 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 286331153) (maxOk_max (bc := 16843009) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_687 rfl) (hf_le 8 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 24) h_t_688 h_t_687 htv_lt128 rfl rfl rfl) rfl) (hf_le 24 rfl)) rfl) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_689 rfl) (hf_le 0 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 16) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_689 htv_lt128 rfl) htv_lt128) h_t_689 htv_lt128 rfl rfl rfl) rfl) (hf_le 16 rfl)) rfl) rfl) (maxOk_max (bc := 269488144) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_690 rfl) (hf_le 12 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 28) h_t_691 h_t_690 htv_lt128 rfl rfl rfl) rfl) (hf_le 28 rfl)) rfl) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_692 rfl) (hf_le 4 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 20) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_692 htv_lt128 rfl) htv_lt128) h_t_692 htv_lt128 rfl rfl rfl) rfl) (hf_le 20 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_82 h_t_84 h_t_87 h_t_671 h_t_672 h_t_673 h_t_674 h_t_675 h_t_676 h_t_677 h_t_678 h_t_679 h_t_680 h_t_681 h_t_682 h_t_683 h_t_684 h_t_685 h_t_686 h_t_687 h_t_688 h_t_689 h_t_690 h_t_691 h_t_692
  have h_t_694 : exactVal envT M₀ t_694 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_85 htv_lt128 rfl) htv_lt128)
  have h_t_695 : exactVal envT M₀ t_695 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_694 h_t_85 htv_lt128 rfl rfl rfl)
  have h_t_696 : exactVal envT M₀ t_696 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_694 h_t_85 htv_lt128 rfl rfl rfl)
  have h_t_697 : exactVal envT M₀ t_697 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_696 htv_lt128 rfl) htv_lt128)
  have h_t_698 : exactVal envT M₀ t_698 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_697 h_t_696 htv_lt128 rfl rfl rfl)
  have h_t_699 : exactVal envT M₀ t_699 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_694 h_t_85 htv_lt128 rfl rfl rfl)
  have h_t_700 : exactVal envT M₀ t_700 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_699 htv_lt128 rfl) htv_lt128)
  have h_t_701 : exactVal envT M₀ t_701 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_700 h_t_699 htv_lt128 rfl rfl rfl)
  have h_t_702 : exactVal envT M₀ t_702 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_700 h_t_699 htv_lt128 rfl rfl rfl)
  have h_t_703 : exactVal envT M₀ t_703 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_702 htv_lt128 rfl) htv_lt128)
  have h_t_704 : exactVal envT M₀ t_704 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_703 h_t_702 htv_lt128 rfl rfl rfl)
  have h_t_705 : exactVal envT M₀ t_705 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_694 h_t_85 htv_lt128 rfl rfl rfl)
  have h_t_706 : exactVal envT M₀ t_706 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_705 htv_lt128 rfl) htv_lt128)
  have h_t_707 : exactVal envT M₀ t_707 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_706 h_t_705 htv_lt128 rfl rfl rfl)
  have h_t_708 : exactVal envT M₀ t_708 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_706 h_t_705 htv_lt128 rfl rfl rfl)
  have h_t_709 : exactVal envT M₀ t_709 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_708 htv_lt128 rfl) htv_lt128)
  have h_t_710 : exactVal envT M₀ t_710 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_709 h_t_708 htv_lt128 rfl rfl rfl)
  have h_t_711 : exactVal envT M₀ t_711 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_706 h_t_705 htv_lt128 rfl rfl rfl)
  have h_t_712 : exactVal envT M₀ t_712 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_711 htv_lt128 rfl) htv_lt128)
  have h_t_713 : exactVal envT M₀ t_713 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_712 h_t_711 htv_lt128 rfl rfl rfl)
  have h_t_714 : exactVal envT M₀ t_714 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_712 h_t_711 htv_lt128 rfl rfl rfl)
  have h_t_715 : exactVal envT M₀ t_715 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_714 htv_lt128 rfl) htv_lt128)
  have h_t_716 : exactVal envT M₀ t_716 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_715 h_t_714 htv_lt128 rfl rfl rfl)
  have h_t_717 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_717 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 134744072) (maxOk_max (bc := 134219776) (maxOk_leaf h_t_86 (hf_le 27 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 11) h_t_694 h_t_85 htv_lt128 rfl rfl rfl) rfl) (hf_le 11 rfl)) rfl) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_695 rfl) (hf_le 19 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 3) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_695 htv_lt128 rfl) htv_lt128) h_t_695 htv_lt128 rfl rfl rfl) rfl) (hf_le 3 rfl)) rfl) rfl) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_696 rfl) (hf_le 31 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 15) h_t_697 h_t_696 htv_lt128 rfl rfl rfl) rfl) (hf_le 15 rfl)) rfl) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_698 rfl) (hf_le 23 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 7) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_698 htv_lt128 rfl) htv_lt128) h_t_698 htv_lt128 rfl rfl rfl) rfl) (hf_le 7 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 572662306) (maxOk_max (bc := 33686018) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_699 rfl) (hf_le 25 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 9) h_t_700 h_t_699 htv_lt128 rfl rfl rfl) rfl) (hf_le 9 rfl)) rfl) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_701 rfl) (hf_le 17 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 1) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_701 htv_lt128 rfl) htv_lt128) h_t_701 htv_lt128 rfl rfl rfl) rfl) (hf_le 1 rfl)) rfl) rfl) (maxOk_max (bc := 538976288) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_702 rfl) (hf_le 29 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 13) h_t_703 h_t_702 htv_lt128 rfl rfl rfl) rfl) (hf_le 13 rfl)) rfl) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_704 rfl) (hf_le 21 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 5) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_704 htv_lt128 rfl) htv_lt128) h_t_704 htv_lt128 rfl rfl rfl) rfl) (hf_le 5 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 67372036) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_705 rfl) (hf_le 26 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 10) h_t_706 h_t_705 htv_lt128 rfl rfl rfl) rfl) (hf_le 10 rfl)) rfl) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_707 rfl) (hf_le 18 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 2) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_707 htv_lt128 rfl) htv_lt128) h_t_707 htv_lt128 rfl rfl rfl) rfl) (hf_le 2 rfl)) rfl) rfl) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_708 rfl) (hf_le 30 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 14) h_t_709 h_t_708 htv_lt128 rfl rfl rfl) rfl) (hf_le 14 rfl)) rfl) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_710 rfl) (hf_le 22 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 6) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_710 htv_lt128 rfl) htv_lt128) h_t_710 htv_lt128 rfl rfl rfl) rfl) (hf_le 6 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 286331153) (maxOk_max (bc := 16843009) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_711 rfl) (hf_le 24 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 8) h_t_712 h_t_711 htv_lt128 rfl rfl rfl) rfl) (hf_le 8 rfl)) rfl) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_713 rfl) (hf_le 16 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 0) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_713 htv_lt128 rfl) htv_lt128) h_t_713 htv_lt128 rfl rfl rfl) rfl) (hf_le 0 rfl)) rfl) rfl) (maxOk_max (bc := 269488144) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_714 rfl) (hf_le 28 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 12) h_t_715 h_t_714 htv_lt128 rfl rfl rfl) rfl) (hf_le 12 rfl)) rfl) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_716 rfl) (hf_le 20 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 4) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_716 htv_lt128 rfl) htv_lt128) h_t_716 htv_lt128 rfl rfl rfl) rfl) (hf_le 4 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_85 h_t_694 h_t_695 h_t_696 h_t_697 h_t_698 h_t_699 h_t_700 h_t_701 h_t_702 h_t_703 h_t_704 h_t_705 h_t_706 h_t_707 h_t_708 h_t_709 h_t_710 h_t_711 h_t_712 h_t_713 h_t_714 h_t_715 h_t_716
  have h_t_718 : exactVal envT M₀ t_718 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_90 h_t_88 htv_lt128 rfl rfl rfl)
  have h_t_719 : exactVal envT M₀ t_719 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_718 htv_lt128 rfl) htv_lt128)
  have h_t_720 : exactVal envT M₀ t_720 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_719 h_t_718 htv_lt128 rfl rfl rfl)
  have h_t_721 : exactVal envT M₀ t_721 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_90 h_t_88 htv_lt128 rfl rfl rfl)
  have h_t_722 : exactVal envT M₀ t_722 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_721 htv_lt128 rfl) htv_lt128)
  have h_t_723 : exactVal envT M₀ t_723 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_722 h_t_721 htv_lt128 rfl rfl rfl)
  have h_t_724 : exactVal envT M₀ t_724 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_722 h_t_721 htv_lt128 rfl rfl rfl)
  have h_t_725 : exactVal envT M₀ t_725 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_724 htv_lt128 rfl) htv_lt128)
  have h_t_726 : exactVal envT M₀ t_726 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_725 h_t_724 htv_lt128 rfl rfl rfl)
  have h_t_727 : exactVal envT M₀ t_727 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_90 h_t_88 htv_lt128 rfl rfl rfl)
  have h_t_728 : exactVal envT M₀ t_728 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_727 htv_lt128 rfl) htv_lt128)
  have h_t_729 : exactVal envT M₀ t_729 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_728 h_t_727 htv_lt128 rfl rfl rfl)
  have h_t_730 : exactVal envT M₀ t_730 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_728 h_t_727 htv_lt128 rfl rfl rfl)
  have h_t_731 : exactVal envT M₀ t_731 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_730 htv_lt128 rfl) htv_lt128)
  have h_t_732 : exactVal envT M₀ t_732 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_731 h_t_730 htv_lt128 rfl rfl rfl)
  have h_t_733 : exactVal envT M₀ t_733 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_728 h_t_727 htv_lt128 rfl rfl rfl)
  have h_t_734 : exactVal envT M₀ t_734 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_733 htv_lt128 rfl) htv_lt128)
  have h_t_735 : exactVal envT M₀ t_735 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_734 h_t_733 htv_lt128 rfl rfl rfl)
  have h_t_736 : exactVal envT M₀ t_736 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_734 h_t_733 htv_lt128 rfl rfl rfl)
  have h_t_737 : exactVal envT M₀ t_737 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_736 htv_lt128 rfl) htv_lt128)
  have h_t_738 : exactVal envT M₀ t_738 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_737 h_t_736 htv_lt128 rfl rfl rfl)
  have h_t_739 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_739 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 2290649224) h_t_99 (maxOk_max (bc := 134744072) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_718 rfl) (hf_le 3 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 19) h_t_719 h_t_718 htv_lt128 rfl rfl rfl) rfl) (hf_le 19 rfl)) rfl) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_720 rfl) (hf_le 11 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 27) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_720 htv_lt128 rfl) htv_lt128) h_t_720 htv_lt128 rfl rfl rfl) rfl) (hf_le 27 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 572662306) (maxOk_max (bc := 538976288) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_721 rfl) (hf_le 5 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 21) h_t_722 h_t_721 htv_lt128 rfl rfl rfl) rfl) (hf_le 21 rfl)) rfl) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_723 rfl) (hf_le 13 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 29) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_723 htv_lt128 rfl) htv_lt128) h_t_723 htv_lt128 rfl rfl rfl) rfl) (hf_le 29 rfl)) rfl) rfl) (maxOk_max (bc := 33686018) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_724 rfl) (hf_le 1 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 17) h_t_725 h_t_724 htv_lt128 rfl rfl rfl) rfl) (hf_le 17 rfl)) rfl) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_726 rfl) (hf_le 9 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 25) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_726 htv_lt128 rfl) htv_lt128) h_t_726 htv_lt128 rfl rfl rfl) rfl) (hf_le 25 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_727 rfl) (hf_le 6 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 22) h_t_728 h_t_727 htv_lt128 rfl rfl rfl) rfl) (hf_le 22 rfl)) rfl) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_729 rfl) (hf_le 14 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 30) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_729 htv_lt128 rfl) htv_lt128) h_t_729 htv_lt128 rfl rfl rfl) rfl) (hf_le 30 rfl)) rfl) rfl) (maxOk_max (bc := 67372036) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_730 rfl) (hf_le 2 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 18) h_t_731 h_t_730 htv_lt128 rfl rfl rfl) rfl) (hf_le 18 rfl)) rfl) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_732 rfl) (hf_le 10 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 26) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_732 htv_lt128 rfl) htv_lt128) h_t_732 htv_lt128 rfl rfl rfl) rfl) (hf_le 26 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 286331153) (maxOk_max (bc := 269488144) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_733 rfl) (hf_le 4 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 20) h_t_734 h_t_733 htv_lt128 rfl rfl rfl) rfl) (hf_le 20 rfl)) rfl) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_735 rfl) (hf_le 12 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 28) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_735 htv_lt128 rfl) htv_lt128) h_t_735 htv_lt128 rfl rfl rfl) rfl) (hf_le 28 rfl)) rfl) rfl) (maxOk_max (bc := 16843009) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_736 rfl) (hf_le 0 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 16) h_t_737 h_t_736 htv_lt128 rfl rfl rfl) rfl) (hf_le 16 rfl)) rfl) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_738 rfl) (hf_le 8 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 24) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_738 htv_lt128 rfl) htv_lt128) h_t_738 htv_lt128 rfl rfl rfl) rfl) (hf_le 24 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_88 h_t_90 h_t_99 h_t_718 h_t_719 h_t_720 h_t_721 h_t_722 h_t_723 h_t_724 h_t_725 h_t_726 h_t_727 h_t_728 h_t_729 h_t_730 h_t_731 h_t_732 h_t_733 h_t_734 h_t_735 h_t_736 h_t_737 h_t_738
  have h_t_740 : exactVal envT M₀ t_740 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_91 htv_lt128 rfl) htv_lt128)
  have h_t_741 : exactVal envT M₀ t_741 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_740 h_t_91 htv_lt128 rfl rfl rfl)
  have h_t_742 : exactVal envT M₀ t_742 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_740 h_t_91 htv_lt128 rfl rfl rfl)
  have h_t_743 : exactVal envT M₀ t_743 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_742 htv_lt128 rfl) htv_lt128)
  have h_t_744 : exactVal envT M₀ t_744 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_743 h_t_742 htv_lt128 rfl rfl rfl)
  have h_t_745 : exactVal envT M₀ t_745 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_740 h_t_91 htv_lt128 rfl rfl rfl)
  have h_t_746 : exactVal envT M₀ t_746 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_745 htv_lt128 rfl) htv_lt128)
  have h_t_747 : exactVal envT M₀ t_747 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_746 h_t_745 htv_lt128 rfl rfl rfl)
  have h_t_748 : exactVal envT M₀ t_748 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_746 h_t_745 htv_lt128 rfl rfl rfl)
  have h_t_749 : exactVal envT M₀ t_749 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_748 htv_lt128 rfl) htv_lt128)
  have h_t_750 : exactVal envT M₀ t_750 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_749 h_t_748 htv_lt128 rfl rfl rfl)
  have h_t_751 : exactVal envT M₀ t_751 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_740 h_t_91 htv_lt128 rfl rfl rfl)
  have h_t_752 : exactVal envT M₀ t_752 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_751 htv_lt128 rfl) htv_lt128)
  have h_t_753 : exactVal envT M₀ t_753 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_752 h_t_751 htv_lt128 rfl rfl rfl)
  have h_t_754 : exactVal envT M₀ t_754 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_752 h_t_751 htv_lt128 rfl rfl rfl)
  have h_t_755 : exactVal envT M₀ t_755 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_754 htv_lt128 rfl) htv_lt128)
  have h_t_756 : exactVal envT M₀ t_756 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_755 h_t_754 htv_lt128 rfl rfl rfl)
  have h_t_757 : exactVal envT M₀ t_757 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_752 h_t_751 htv_lt128 rfl rfl rfl)
  have h_t_758 : exactVal envT M₀ t_758 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_757 htv_lt128 rfl) htv_lt128)
  have h_t_759 : exactVal envT M₀ t_759 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_758 h_t_757 htv_lt128 rfl rfl rfl)
  have h_t_760 : exactVal envT M₀ t_760 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_758 h_t_757 htv_lt128 rfl rfl rfl)
  have h_t_761 : exactVal envT M₀ t_761 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_760 htv_lt128 rfl) htv_lt128)
  have h_t_762 : exactVal envT M₀ t_762 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_761 h_t_760 htv_lt128 rfl rfl rfl)
  have h_t_763 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_763 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 8388736) (maxOk_leaf h_t_92 (hf_le 23 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 7) h_t_740 h_t_91 htv_lt128 rfl rfl rfl) rfl) (hf_le 7 rfl)) rfl) (maxOk_max (bc := 2147516416) (maxOk_leaf (hleaf_bare h_t_741 rfl) (hf_le 31 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 15) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_741 htv_lt128 rfl) htv_lt128) h_t_741 htv_lt128 rfl rfl rfl) rfl) (hf_le 15 rfl)) rfl) rfl) (maxOk_max (bc := 134744072) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_742 rfl) (hf_le 19 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 3) h_t_743 h_t_742 htv_lt128 rfl rfl rfl) rfl) (hf_le 3 rfl)) rfl) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_744 rfl) (hf_le 27 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 11) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_744 htv_lt128 rfl) htv_lt128) h_t_744 htv_lt128 rfl rfl rfl) rfl) (hf_le 11 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 572662306) (maxOk_max (bc := 538976288) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_745 rfl) (hf_le 21 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 5) h_t_746 h_t_745 htv_lt128 rfl rfl rfl) rfl) (hf_le 5 rfl)) rfl) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_747 rfl) (hf_le 29 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 13) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_747 htv_lt128 rfl) htv_lt128) h_t_747 htv_lt128 rfl rfl rfl) rfl) (hf_le 13 rfl)) rfl) rfl) (maxOk_max (bc := 33686018) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_748 rfl) (hf_le 17 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 1) h_t_749 h_t_748 htv_lt128 rfl rfl rfl) rfl) (hf_le 1 rfl)) rfl) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_750 rfl) (hf_le 25 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 9) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_750 htv_lt128 rfl) htv_lt128) h_t_750 htv_lt128 rfl rfl rfl) rfl) (hf_le 9 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_751 rfl) (hf_le 22 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 6) h_t_752 h_t_751 htv_lt128 rfl rfl rfl) rfl) (hf_le 6 rfl)) rfl) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_753 rfl) (hf_le 30 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 14) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_753 htv_lt128 rfl) htv_lt128) h_t_753 htv_lt128 rfl rfl rfl) rfl) (hf_le 14 rfl)) rfl) rfl) (maxOk_max (bc := 67372036) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_754 rfl) (hf_le 18 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 2) h_t_755 h_t_754 htv_lt128 rfl rfl rfl) rfl) (hf_le 2 rfl)) rfl) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_756 rfl) (hf_le 26 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 10) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_756 htv_lt128 rfl) htv_lt128) h_t_756 htv_lt128 rfl rfl rfl) rfl) (hf_le 10 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 286331153) (maxOk_max (bc := 269488144) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_757 rfl) (hf_le 20 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 4) h_t_758 h_t_757 htv_lt128 rfl rfl rfl) rfl) (hf_le 4 rfl)) rfl) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_759 rfl) (hf_le 28 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 12) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_759 htv_lt128 rfl) htv_lt128) h_t_759 htv_lt128 rfl rfl rfl) rfl) (hf_le 12 rfl)) rfl) rfl) (maxOk_max (bc := 16843009) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_760 rfl) (hf_le 16 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 0) h_t_761 h_t_760 htv_lt128 rfl rfl rfl) rfl) (hf_le 0 rfl)) rfl) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_762 rfl) (hf_le 24 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 8) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_762 htv_lt128 rfl) htv_lt128) h_t_762 htv_lt128 rfl rfl rfl) rfl) (hf_le 8 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_91 h_t_740 h_t_741 h_t_742 h_t_743 h_t_744 h_t_745 h_t_746 h_t_747 h_t_748 h_t_749 h_t_750 h_t_751 h_t_752 h_t_753 h_t_754 h_t_755 h_t_756 h_t_757 h_t_758 h_t_759 h_t_760 h_t_761 h_t_762
  have h_t_764 : exactVal envT M₀ t_764 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_95 h_t_93 htv_lt128 rfl rfl rfl)
  have h_t_765 : exactVal envT M₀ t_765 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_95 h_t_93 htv_lt128 rfl rfl rfl)
  have h_t_766 : exactVal envT M₀ t_766 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_765 htv_lt128 rfl) htv_lt128)
  have h_t_767 : exactVal envT M₀ t_767 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_766 h_t_765 htv_lt128 rfl rfl rfl)
  have h_t_768 : exactVal envT M₀ t_768 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_95 h_t_93 htv_lt128 rfl rfl rfl)
  have h_t_769 : exactVal envT M₀ t_769 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_768 htv_lt128 rfl) htv_lt128)
  have h_t_770 : exactVal envT M₀ t_770 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_769 h_t_768 htv_lt128 rfl rfl rfl)
  have h_t_771 : exactVal envT M₀ t_771 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_769 h_t_768 htv_lt128 rfl rfl rfl)
  have h_t_772 : exactVal envT M₀ t_772 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_771 htv_lt128 rfl) htv_lt128)
  have h_t_773 : exactVal envT M₀ t_773 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_772 h_t_771 htv_lt128 rfl rfl rfl)
  have h_t_774 : exactVal envT M₀ t_774 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_95 h_t_93 htv_lt128 rfl rfl rfl)
  have h_t_775 : exactVal envT M₀ t_775 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_774 htv_lt128 rfl) htv_lt128)
  have h_t_776 : exactVal envT M₀ t_776 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_775 h_t_774 htv_lt128 rfl rfl rfl)
  have h_t_777 : exactVal envT M₀ t_777 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_775 h_t_774 htv_lt128 rfl rfl rfl)
  have h_t_778 : exactVal envT M₀ t_778 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_777 htv_lt128 rfl) htv_lt128)
  have h_t_779 : exactVal envT M₀ t_779 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_778 h_t_777 htv_lt128 rfl rfl rfl)
  have h_t_780 : exactVal envT M₀ t_780 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_775 h_t_774 htv_lt128 rfl rfl rfl)
  have h_t_781 : exactVal envT M₀ t_781 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_780 htv_lt128 rfl) htv_lt128)
  have h_t_782 : exactVal envT M₀ t_782 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_781 h_t_780 htv_lt128 rfl rfl rfl)
  have h_t_783 : exactVal envT M₀ t_783 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_781 h_t_780 htv_lt128 rfl rfl rfl)
  have h_t_784 : exactVal envT M₀ t_784 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_783 htv_lt128 rfl) htv_lt128)
  have h_t_785 : exactVal envT M₀ t_785 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_784 h_t_783 htv_lt128 rfl rfl rfl)
  have h_t_786 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_786 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 2155905152) h_t_98 (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_764 rfl) (hf_le 7 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 23) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_764 htv_lt128 rfl) htv_lt128) h_t_764 htv_lt128 rfl rfl rfl) rfl) (hf_le 23 rfl)) rfl) rfl) (maxOk_max (bc := 134744072) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_765 rfl) (hf_le 11 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 27) h_t_766 h_t_765 htv_lt128 rfl rfl rfl) rfl) (hf_le 27 rfl)) rfl) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_767 rfl) (hf_le 3 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 19) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_767 htv_lt128 rfl) htv_lt128) h_t_767 htv_lt128 rfl rfl rfl) rfl) (hf_le 19 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 572662306) (maxOk_max (bc := 538976288) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_768 rfl) (hf_le 13 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 29) h_t_769 h_t_768 htv_lt128 rfl rfl rfl) rfl) (hf_le 29 rfl)) rfl) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_770 rfl) (hf_le 5 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 21) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_770 htv_lt128 rfl) htv_lt128) h_t_770 htv_lt128 rfl rfl rfl) rfl) (hf_le 21 rfl)) rfl) rfl) (maxOk_max (bc := 33686018) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_771 rfl) (hf_le 9 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 25) h_t_772 h_t_771 htv_lt128 rfl rfl rfl) rfl) (hf_le 25 rfl)) rfl) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_773 rfl) (hf_le 1 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 17) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_773 htv_lt128 rfl) htv_lt128) h_t_773 htv_lt128 rfl rfl rfl) rfl) (hf_le 17 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_774 rfl) (hf_le 14 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 30) h_t_775 h_t_774 htv_lt128 rfl rfl rfl) rfl) (hf_le 30 rfl)) rfl) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_776 rfl) (hf_le 6 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 22) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_776 htv_lt128 rfl) htv_lt128) h_t_776 htv_lt128 rfl rfl rfl) rfl) (hf_le 22 rfl)) rfl) rfl) (maxOk_max (bc := 67372036) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_777 rfl) (hf_le 10 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 26) h_t_778 h_t_777 htv_lt128 rfl rfl rfl) rfl) (hf_le 26 rfl)) rfl) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_779 rfl) (hf_le 2 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 18) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_779 htv_lt128 rfl) htv_lt128) h_t_779 htv_lt128 rfl rfl rfl) rfl) (hf_le 18 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 286331153) (maxOk_max (bc := 269488144) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_780 rfl) (hf_le 12 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 28) h_t_781 h_t_780 htv_lt128 rfl rfl rfl) rfl) (hf_le 28 rfl)) rfl) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_782 rfl) (hf_le 4 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 20) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_782 htv_lt128 rfl) htv_lt128) h_t_782 htv_lt128 rfl rfl rfl) rfl) (hf_le 20 rfl)) rfl) rfl) (maxOk_max (bc := 16843009) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_783 rfl) (hf_le 8 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 24) h_t_784 h_t_783 htv_lt128 rfl rfl rfl) rfl) (hf_le 24 rfl)) rfl) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_785 rfl) (hf_le 0 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 16) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_785 htv_lt128 rfl) htv_lt128) h_t_785 htv_lt128 rfl rfl rfl) rfl) (hf_le 16 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_93 h_t_95 h_t_98 h_t_764 h_t_765 h_t_766 h_t_767 h_t_768 h_t_769 h_t_770 h_t_771 h_t_772 h_t_773 h_t_774 h_t_775 h_t_776 h_t_777 h_t_778 h_t_779 h_t_780 h_t_781 h_t_782 h_t_783 h_t_784 h_t_785
  have h_t_787 : exactVal envT M₀ t_787 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_96 htv_lt128 rfl) htv_lt128)
  have h_t_788 : exactVal envT M₀ t_788 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_787 h_t_96 htv_lt128 rfl rfl rfl)
  have h_t_789 : exactVal envT M₀ t_789 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_787 h_t_96 htv_lt128 rfl rfl rfl)
  have h_t_790 : exactVal envT M₀ t_790 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_789 htv_lt128 rfl) htv_lt128)
  have h_t_791 : exactVal envT M₀ t_791 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_790 h_t_789 htv_lt128 rfl rfl rfl)
  have h_t_792 : exactVal envT M₀ t_792 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_787 h_t_96 htv_lt128 rfl rfl rfl)
  have h_t_793 : exactVal envT M₀ t_793 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_792 htv_lt128 rfl) htv_lt128)
  have h_t_794 : exactVal envT M₀ t_794 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_793 h_t_792 htv_lt128 rfl rfl rfl)
  have h_t_795 : exactVal envT M₀ t_795 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_793 h_t_792 htv_lt128 rfl rfl rfl)
  have h_t_796 : exactVal envT M₀ t_796 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_795 htv_lt128 rfl) htv_lt128)
  have h_t_797 : exactVal envT M₀ t_797 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_796 h_t_795 htv_lt128 rfl rfl rfl)
  have h_t_798 : exactVal envT M₀ t_798 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_787 h_t_96 htv_lt128 rfl rfl rfl)
  have h_t_799 : exactVal envT M₀ t_799 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_798 htv_lt128 rfl) htv_lt128)
  have h_t_800 : exactVal envT M₀ t_800 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_799 h_t_798 htv_lt128 rfl rfl rfl)
  have h_t_801 : exactVal envT M₀ t_801 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_799 h_t_798 htv_lt128 rfl rfl rfl)
  have h_t_802 : exactVal envT M₀ t_802 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_801 htv_lt128 rfl) htv_lt128)
  have h_t_803 : exactVal envT M₀ t_803 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_802 h_t_801 htv_lt128 rfl rfl rfl)
  have h_t_804 : exactVal envT M₀ t_804 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_799 h_t_798 htv_lt128 rfl rfl rfl)
  have h_t_805 : exactVal envT M₀ t_805 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_804 htv_lt128 rfl) htv_lt128)
  have h_t_806 : exactVal envT M₀ t_806 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_805 h_t_804 htv_lt128 rfl rfl rfl)
  have h_t_807 : exactVal envT M₀ t_807 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_805 h_t_804 htv_lt128 rfl rfl rfl)
  have h_t_808 : exactVal envT M₀ t_808 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_807 htv_lt128 rfl) htv_lt128)
  have h_t_809 : exactVal envT M₀ t_809 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_808 h_t_807 htv_lt128 rfl rfl rfl)
  have h_t_810 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 4294967295 t_810 := (maxOk_max (bc := 4294967295) (maxOk_max (bc := 2863311530) (maxOk_max (bc := 2290649224) (maxOk_max (bc := 2155905152) (maxOk_max (bc := 2147516416) (maxOk_leaf h_t_97 (hf_le 31 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 15) h_t_787 h_t_96 htv_lt128 rfl rfl rfl) rfl) (hf_le 15 rfl)) rfl) (maxOk_max (bc := 8388736) (maxOk_leaf (hleaf_bare h_t_788 rfl) (hf_le 23 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 7) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_788 htv_lt128 rfl) htv_lt128) h_t_788 htv_lt128 rfl rfl rfl) rfl) (hf_le 7 rfl)) rfl) rfl) (maxOk_max (bc := 134744072) (maxOk_max (bc := 134219776) (maxOk_leaf (hleaf_bare h_t_789 rfl) (hf_le 27 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 11) h_t_790 h_t_789 htv_lt128 rfl rfl rfl) rfl) (hf_le 11 rfl)) rfl) (maxOk_max (bc := 524296) (maxOk_leaf (hleaf_bare h_t_791 rfl) (hf_le 19 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 3) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_791 htv_lt128 rfl) htv_lt128) h_t_791 htv_lt128 rfl rfl rfl) rfl) (hf_le 3 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 572662306) (maxOk_max (bc := 538976288) (maxOk_max (bc := 536879104) (maxOk_leaf (hleaf_bare h_t_792 rfl) (hf_le 29 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 13) h_t_793 h_t_792 htv_lt128 rfl rfl rfl) rfl) (hf_le 13 rfl)) rfl) (maxOk_max (bc := 2097184) (maxOk_leaf (hleaf_bare h_t_794 rfl) (hf_le 21 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 5) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_794 htv_lt128 rfl) htv_lt128) h_t_794 htv_lt128 rfl rfl rfl) rfl) (hf_le 5 rfl)) rfl) rfl) (maxOk_max (bc := 33686018) (maxOk_max (bc := 33554944) (maxOk_leaf (hleaf_bare h_t_795 rfl) (hf_le 25 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 9) h_t_796 h_t_795 htv_lt128 rfl rfl rfl) rfl) (hf_le 9 rfl)) rfl) (maxOk_max (bc := 131074) (maxOk_leaf (hleaf_bare h_t_797 rfl) (hf_le 17 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 1) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_797 htv_lt128 rfl) htv_lt128) h_t_797 htv_lt128 rfl rfl rfl) rfl) (hf_le 1 rfl)) rfl) rfl) rfl) rfl) (maxOk_max (bc := 1431655765) (maxOk_max (bc := 1145324612) (maxOk_max (bc := 1077952576) (maxOk_max (bc := 1073758208) (maxOk_leaf (hleaf_bare h_t_798 rfl) (hf_le 30 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 14) h_t_799 h_t_798 htv_lt128 rfl rfl rfl) rfl) (hf_le 14 rfl)) rfl) (maxOk_max (bc := 4194368) (maxOk_leaf (hleaf_bare h_t_800 rfl) (hf_le 22 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 6) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_800 htv_lt128 rfl) htv_lt128) h_t_800 htv_lt128 rfl rfl rfl) rfl) (hf_le 6 rfl)) rfl) rfl) (maxOk_max (bc := 67372036) (maxOk_max (bc := 67109888) (maxOk_leaf (hleaf_bare h_t_801 rfl) (hf_le 26 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 10) h_t_802 h_t_801 htv_lt128 rfl rfl rfl) rfl) (hf_le 10 rfl)) rfl) (maxOk_max (bc := 262148) (maxOk_leaf (hleaf_bare h_t_803 rfl) (hf_le 18 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 2) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_803 htv_lt128 rfl) htv_lt128) h_t_803 htv_lt128 rfl rfl rfl) rfl) (hf_le 2 rfl)) rfl) rfl) rfl) (maxOk_max (bc := 286331153) (maxOk_max (bc := 269488144) (maxOk_max (bc := 268439552) (maxOk_leaf (hleaf_bare h_t_804 rfl) (hf_le 28 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 12) h_t_805 h_t_804 htv_lt128 rfl rfl rfl) rfl) (hf_le 12 rfl)) rfl) (maxOk_max (bc := 1048592) (maxOk_leaf (hleaf_bare h_t_806 rfl) (hf_le 20 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 4) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_806 htv_lt128 rfl) htv_lt128) h_t_806 htv_lt128 rfl rfl rfl) rfl) (hf_le 4 rfl)) rfl) rfl) (maxOk_max (bc := 16843009) (maxOk_max (bc := 16777472) (maxOk_leaf (hleaf_bare h_t_807 rfl) (hf_le 24 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 8) h_t_808 h_t_807 htv_lt128 rfl rfl rfl) rfl) (hf_le 8 rfl)) rfl) (maxOk_max (bc := 65537) (maxOk_leaf (hleaf_bare h_t_809 rfl) (hf_le 16 rfl)) (maxOk_leaf (hleaf_bare (exactVal_shfl_step_shl (m' := 0) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_809 htv_lt128 rfl) htv_lt128) h_t_809 htv_lt128 rfl rfl rfl) rfl) (hf_le 0 rfl)) rfl) rfl) rfl) rfl) rfl)
  clear h_t_96 h_t_787 h_t_788 h_t_789 h_t_790 h_t_791 h_t_792 h_t_793 h_t_794 h_t_795 h_t_796 h_t_797 h_t_798 h_t_799 h_t_800 h_t_801 h_t_802 h_t_803 h_t_804 h_t_805 h_t_806 h_t_807 h_t_808 h_t_809
  have h_t_811 : SumOk envT M₀ 32 gExp 4294967295 t_811 := (sumOk_add (bc := 4294967295) (sumOk_add (bc := 1431655765) (sumOk_add (bc := 286331153) (sumOk_add (bc := 16843009) (sumOk_add (bc := 65537) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 0) rfl h_t_7 h_t_103) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 16) rfl h_t_11 (maxOk_msafe_fin (M := 32) h_t_127 hf_att rfl)) rfl rfl) (sumOk_add (bc := 16777472) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 8) rfl h_t_13 (maxOk_msafe_fin (M := 32) h_t_150 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 24) rfl h_t_16 (maxOk_msafe_fin (M := 32) h_t_174 hf_att rfl)) rfl rfl) rfl rfl) (sumOk_add (bc := 269488144) (sumOk_add (bc := 1048592) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 4) rfl h_t_19 (maxOk_msafe_fin (M := 32) h_t_196 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 20) rfl h_t_22 (maxOk_msafe_fin (M := 32) h_t_220 hf_att rfl)) rfl rfl) (sumOk_add (bc := 268439552) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 12) rfl h_t_24 (maxOk_msafe_fin (M := 32) h_t_243 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 28) rfl h_t_27 (maxOk_msafe_fin (M := 32) h_t_267 hf_att rfl)) rfl rfl) rfl rfl) rfl rfl) (sumOk_add (bc := 1145324612) (sumOk_add (bc := 67372036) (sumOk_add (bc := 262148) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 2) rfl h_t_31 (maxOk_msafe_fin (M := 32) h_t_286 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 18) rfl h_t_34 (maxOk_msafe_fin (M := 32) h_t_310 hf_att rfl)) rfl rfl) (sumOk_add (bc := 67109888) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 10) rfl h_t_36 (maxOk_msafe_fin (M := 32) h_t_333 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 26) rfl h_t_39 (maxOk_msafe_fin (M := 32) h_t_357 hf_att rfl)) rfl rfl) rfl rfl) (sumOk_add (bc := 1077952576) (sumOk_add (bc := 4194368) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 6) rfl h_t_42 (maxOk_msafe_fin (M := 32) h_t_379 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 22) rfl h_t_45 (maxOk_msafe_fin (M := 32) h_t_403 hf_att rfl)) rfl rfl) (sumOk_add (bc := 1073758208) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 14) rfl h_t_47 (maxOk_msafe_fin (M := 32) h_t_426 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 30) rfl h_t_50 (maxOk_msafe_fin (M := 32) h_t_450 hf_att rfl)) rfl rfl) rfl rfl) rfl rfl) rfl rfl) (sumOk_add (bc := 2863311530) (sumOk_add (bc := 572662306) (sumOk_add (bc := 33686018) (sumOk_add (bc := 131074) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 1) rfl h_t_55 (maxOk_msafe_fin (M := 32) h_t_463 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 17) rfl h_t_58 (maxOk_msafe_fin (M := 32) h_t_487 hf_att rfl)) rfl rfl) (sumOk_add (bc := 33554944) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 9) rfl h_t_60 (maxOk_msafe_fin (M := 32) h_t_510 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 25) rfl h_t_63 (maxOk_msafe_fin (M := 32) h_t_534 hf_att rfl)) rfl rfl) rfl rfl) (sumOk_add (bc := 538976288) (sumOk_add (bc := 2097184) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 5) rfl h_t_66 (maxOk_msafe_fin (M := 32) h_t_556 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 21) rfl h_t_69 (maxOk_msafe_fin (M := 32) h_t_580 hf_att rfl)) rfl rfl) (sumOk_add (bc := 536879104) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 13) rfl h_t_71 (maxOk_msafe_fin (M := 32) h_t_603 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 29) rfl h_t_74 (maxOk_msafe_fin (M := 32) h_t_627 hf_att rfl)) rfl rfl) rfl rfl) rfl rfl) (sumOk_add (bc := 2290649224) (sumOk_add (bc := 134744072) (sumOk_add (bc := 524296) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 3) rfl h_t_78 (maxOk_msafe_fin (M := 32) h_t_646 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 19) rfl h_t_81 (maxOk_msafe_fin (M := 32) h_t_670 hf_att rfl)) rfl rfl) (sumOk_add (bc := 134219776) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 11) rfl h_t_83 (maxOk_msafe_fin (M := 32) h_t_693 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 27) rfl h_t_86 (maxOk_msafe_fin (M := 32) h_t_717 hf_att rfl)) rfl rfl) rfl rfl) (sumOk_add (bc := 2155905152) (sumOk_add (bc := 8388736) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 7) rfl h_t_89 (maxOk_msafe_fin (M := 32) h_t_739 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 23) rfl h_t_92 (maxOk_msafe_fin (M := 32) h_t_763 hf_att rfl)) rfl rfl) (sumOk_add (bc := 2147516416) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 15) rfl h_t_94 (maxOk_msafe_fin (M := 32) h_t_786 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 31) rfl h_t_97 (maxOk_msafe_fin (M := 32) h_t_810 hf_att rfl)) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)
  clear h_t_11 h_t_13 h_t_16 h_t_19 h_t_22 h_t_24 h_t_27 h_t_31 h_t_34 h_t_36 h_t_39 h_t_42 h_t_45 h_t_47 h_t_50 h_t_55 h_t_58 h_t_60 h_t_63 h_t_66 h_t_69 h_t_71 h_t_74 h_t_78 h_t_81 h_t_83 h_t_86 h_t_89 h_t_92 h_t_94 h_t_97 h_t_127 h_t_150 h_t_174 h_t_196 h_t_220 h_t_243 h_t_267 h_t_286 h_t_310 h_t_333 h_t_357 h_t_379 h_t_403 h_t_426 h_t_450 h_t_463 h_t_487 h_t_510 h_t_534 h_t_556 h_t_580 h_t_603 h_t_627 h_t_646 h_t_670 h_t_693 h_t_717 h_t_739 h_t_763 h_t_786 h_t_810
  have hsum_raw := sumOk_range h_t_811 rfl
  have hsum_eq : (∑ k ∈ Finset.range 32, gExp k) =
      ∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r) - m) := by
    dsimp only [gExp, fRow]
    rw [sum_range_permLane tv (fun s => if rowLse i cf.hB cf.hH r s = ⊥ then (0 : ℝ) else Real.exp (WithBot.unbotD 0 (rowLse i cf.hB cf.hH r s) - m)),
        sum_range_M_eq_keep i cf.hB cf.hH r cf.hNsplit.2 m]
  rw [hsum_eq] at hsum_raw
  obtain ⟨hS_pos, hlog_eq, hscale_eq⟩ := logsumexp_shifted_eq (fun j => i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r) keep rfl hne m
  have hcmp := exactVal_fsetp_f32 .eq true hsum_raw (exactVal_const _ _ 0) rfl FP.ofVal_fp32_int_zero
  have hne0 : (((∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r) - m) : ℝ) : ExtReal ℝ)) ≠ ((0 : ℝ) : ExtReal ℝ) := by
    intro h; have := WithBot.coe_eq_coe.mp (WithTop.coe_eq_coe.mp h); linarith
  simp only [Cmp.eval, decide_eq_true_eq] at hcmp
  rw [if_neg hne0] at hcmp
  obtain ⟨vms, hvms, hfpms⟩ := h_t_103
  have hlse : exactVal envT M₀ (.app3 .selp (.app2 (.fsetp .eq true .f32 false) t_811 (.const 0)) (.const 2139095040)
      (.app3 (.ffma fMod .f32) (.app1 (.fun1 .lg2 exMod .f32) t_811) (.const 1060205080) t_103)) =
      some (.num .fp32 ((Real.log (∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r))) : ℝ) : ExtReal ℝ)) := by
    rw [exactVal_selp_false hcmp (by decide)]
    have hffma := exactVal_ffma_lg2_ln2_f32 (m := fMod) (m' := exMod) rfl hS_pos hsum_raw rfl hvms hfpms
    simpa [Spec.log, fp32Ln2, hlog_eq] using hffma
  obtain ⟨vl0, hvl0, hfpl0⟩ := h_t_7
  have hf0_eq : fRow 0 = i.softmax_lseaccum ⟨tv % 32, hsp⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r := by
    simp [fRow, permLane, rowLse, hsp]
  rw [show fExt 0 = toExt (fRow 0) from rfl, hf0_eq] at hfpl0
  dsimp only [rd_2]
  by_cases hbot : i.softmax_lseaccum ⟨tv % 32, hsp⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = ⊥
  · rw [hbot, toExt_bot] at hfpl0
    simpa [softmaxWeight, r, hbot, fp32Log2e] using exactVal_exp_f32_mulR_bot (m := exMod) (m' := fMod)
      (exactVal_fbin_sub_f32_ext (m := fMod) rfl hvl0 hlse hfpl0 rfl (FP.sub_bot_coe _)) rfl
  · obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.mp hbot
    have hfs : i.softmax_lseaccum ⟨tv % 32, hsp⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = (x : WithBot ℝ) := hx.symm
    rw [hfs, toExt_coe] at hfpl0
    have hsub := exactVal_fbin_sub_f32 (m := fMod) rfl hvl0 hlse hfpl0 rfl
    have hex := exactVal_exp_f32_mulR (m := exMod) (m' := fMod) hsub rfl
    have hsc := hscale_eq ⟨tv % 32, hsp⟩ hbot
    rw [hfs, hlog_eq] at hsc; simp only [WithBot.unbotD_coe] at hsc
    simpa [softmaxWeight, r, hfs, Spec.exp, fp32Log2e, hsc] using hex

set_option maxHeartbeats 8000000 in
private theorem eval_rd2_scale_bot
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t tv : Nat} {kv : ℤ}
    (cf : CoreFacts L M₀ sz i) (hcx : cid.x < L.nctaid.x)
    (htv_act : tv < 128) (hsp : tv % 32 < sz.Nsplit)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : asNumerics.ExactDefsRun env M₀)
    (hne : ¬ (Finset.univ.filter (fun j : Fin sz.Nsplit =>
      i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩
        ⟨4 * cid.x + tv / 32, by have := cf.hgx; have := cf.hLq_mod4; omega⟩ ≠ ⊥)).Nonempty) :
    have hr : 4 * cid.x + tv / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    exactVal (envAt env 0 (tv : ℤ) kv) M₀ rd_2.body =
      some (.num .fp32 ((softmaxWeight i cf.hB cf.hH ⟨4 * cid.x + tv / 32, hr⟩ ⟨tv % 32, hsp⟩ : ℝ) : ExtReal ℝ)) := by
  intro hr
  set envT := envAt env 0 (tv : ℤ) kv
  have htv_lt128 : tv < 128 := by omega
  let r : Fin sz.Lq := ⟨4 * cid.x + tv / 32, hr⟩
  let keep : Finset (Fin sz.Nsplit) := Finset.univ.filter (fun j => i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r ≠ ⊥)
  let fRow (k : Nat) : WithBot ℝ := rowLse i cf.hB cf.hH r (permLane tv k)
  let fExt (k : Nat) : ExtReal ℝ := toExt (fRow k)
  have htid_0 : exactVal envT M₀ (.var .tid) = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := by
    rw [exactVal_var]; simp [envT, envAt]
  have hiter_ex : exactVal envT M₀ (.var (.iter 0)) = some (.int kv) := by
    rw [exactVal_var]; simp [envT, envAt]
  have hleaf_bare : ∀ {idxT : SymTerm} {m_x : Nat},
      exactVal envT M₀ idxT = some (.int ((tv ^^^ m_x : Nat) : ℤ)) → Nat.blt m_x 32 = true →
      ∃ v, exactVal envT M₀ (.app2 (.readOf 0 151 0) idxT (.var (.iter 0))) = some v ∧
        FP.ofVal .fp32 v = some (fExt m_x) := by
    intro idxT m_x hidx hm_b
    have hm : m_x < 32 := Nat.blt_eq.mp hm_b
    have hxor_lt : tv ^^^ m_x < 128 := Nat.xor_lt_two_pow (n := 7) htv_act (by omega)
    have hxor_div : (tv ^^^ m_x) / 32 = tv / 32 := by
      rw [show (32 : Nat) = 2 ^ 5 by decide, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
          Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow m_x 5, Nat.div_eq_of_lt (by omega : m_x < 2 ^ 5), Nat.xor_zero, Nat.shiftRight_eq_div_pow]
    have hxor_mod : (tv ^^^ m_x) % 32 = (tv % 32) ^^^ m_x := by
      have h1 : (tv ^^^ m_x) % 32 = (tv ^^^ m_x) &&& 31 := (Nat.and_two_pow_sub_one_eq_mod _ 5).symm
      have h2 : tv % 32 = tv &&& 31 := (Nat.and_two_pow_sub_one_eq_mod _ 5).symm
      have h3 : m_x &&& 31 = m_x := by rw [Nat.and_two_pow_sub_one_eq_mod _ 5, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2, Nat.and_xor_distrib_right, h3]
    have hrd3 := exactVal_readOf (N := asNumerics) (d := rd_3) (tTerm := idxT) (kTerm := .var (.iter 0))
      (tv := ((tv ^^^ m_x : Nat) : ℤ)) (kv := kv) hruns ((EnvGlobalAgree.refl env).envAt 0 tv kv)
      (List.mem_of_getElem? (i := 3) rfl) hidx hiter_ex
    dsimp only [rd_3] at hrd3
    rw [hrd3]
    obtain ⟨v, hv, hfp⟩ := eval_rd3_sLSE (tv := tv ^^^ m_x) (kv := kv) cf hcx hxor_lt hbase hruns
    refine ⟨v, hv, ?_⟩
    have hpm : permLane tv m_x = (tv ^^^ m_x) % 32 := by
      simp only [permLane, Nat.div_eq_of_lt hm, zero_mul, zero_add, Nat.mod_eq_of_lt hm, hxor_mod]
    have hr_eq : (⟨4 * cid.x + (tv ^^^ m_x) / 32, by have := cf.hgx; have := cf.hLq_mod4; omega⟩ : Fin sz.Lq) = r :=
      Fin.ext (by dsimp [r]; omega)
    simpa [fExt, fRow, hpm, hr_eq] using hfp
  have hleaf_selp : ∀ {gtT idxT : SymTerm} {m_x : Nat},
      exactVal envT M₀ gtT = some (.int 0) →
      exactVal envT M₀ idxT = some (.int ((tv ^^^ m_x : Nat) : ℤ)) → Nat.blt m_x 32 = true →
      ∃ v, exactVal envT M₀ (.app3 .selp gtT (.const 4286578688) (.app2 (.readOf 0 151 0) idxT (.var (.iter 0)))) = some v ∧
        FP.ofVal .fp32 v = some (fExt m_x) := by
    intro gtT idxT m_x hgt hidx hm_b
    rw [exactVal_selp_false hgt (by decide)]
    exact hleaf_bare hidx hm_b
  have hall_bot : ∀ j : Fin sz.Nsplit, i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = ⊥ := by
    intro j; by_contra hne_j; exact hne ⟨j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hne_j⟩
  have hrow_bot : ∀ s, rowLse i cf.hB cf.hH r s = ⊥ := by
    intro s; by_cases hs : s < sz.Nsplit <;> simp [rowLse, hs, hall_bot]
  have hleaf_bot : ∀ {xT : SymTerm} {k : Nat},
      (∃ v, exactVal envT M₀ xT = some v ∧ FP.ofVal .fp32 v = some (fExt k)) →
      ∃ v, exactVal envT M₀ xT = some v ∧ FP.ofVal .fp32 v = some ⊥ := by
    intro xT k ⟨v, hv, hfp⟩
    exact ⟨v, hv, by simpa [fExt, fRow, hrow_bot, toExt_bot] using hfp⟩
  have h_t_7 : ∃ v, exactVal envT M₀ t_7 = some v ∧ FP.ofVal .fp32 v = some (fExt 0) := (hleaf_bare htid_0 rfl)
  have h_t_8 : exactVal envT M₀ t_8 = some (.int ((tv / 32 : Nat) : ℤ)) := (exactVal_shr5_xor htid_0 htv_lt128 rfl)
  have h_t_9 : exactVal envT M₀ t_9 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 h_t_8 htv_lt128)
  have h_t_10 : exactVal envT M₀ t_10 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_9 htid_0 htv_lt128 rfl rfl rfl)
  have h_t_11 : ∃ v, exactVal envT M₀ t_11 = some v ∧ FP.ofVal .fp32 v = some (fExt 16) := (hleaf_bare h_t_10 rfl)
  have h_t_12 : exactVal envT M₀ t_12 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_9 htid_0 htv_lt128 rfl rfl rfl)
  have h_t_13 : ∃ v, exactVal envT M₀ t_13 = some v ∧ FP.ofVal .fp32 v = some (fExt 8) := (hleaf_bare h_t_12 rfl)
  have h_t_14 : exactVal envT M₀ t_14 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_12 htv_lt128 rfl) htv_lt128)
  have h_t_15 : exactVal envT M₀ t_15 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_14 h_t_12 htv_lt128 rfl rfl rfl)
  have h_t_16 : ∃ v, exactVal envT M₀ t_16 = some v ∧ FP.ofVal .fp32 v = some (fExt 24) := (hleaf_bare h_t_15 rfl)
  have h_t_17 : ∃ v, exactVal envT M₀ t_17 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (hleaf_bot h_t_13) (hleaf_bot h_t_16))
  have h_t_18 : exactVal envT M₀ t_18 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_9 htid_0 htv_lt128 rfl rfl rfl)
  have h_t_19 : ∃ v, exactVal envT M₀ t_19 = some v ∧ FP.ofVal .fp32 v = some (fExt 4) := (hleaf_bare h_t_18 rfl)
  have h_t_20 : exactVal envT M₀ t_20 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_18 htv_lt128 rfl) htv_lt128)
  have h_t_21 : exactVal envT M₀ t_21 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_20 h_t_18 htv_lt128 rfl rfl rfl)
  have h_t_22 : ∃ v, exactVal envT M₀ t_22 = some v ∧ FP.ofVal .fp32 v = some (fExt 20) := (hleaf_bare h_t_21 rfl)
  have h_t_23 : exactVal envT M₀ t_23 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_20 h_t_18 htv_lt128 rfl rfl rfl)
  have h_t_24 : ∃ v, exactVal envT M₀ t_24 = some v ∧ FP.ofVal .fp32 v = some (fExt 12) := (hleaf_bare h_t_23 rfl)
  have h_t_25 : exactVal envT M₀ t_25 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_23 htv_lt128 rfl) htv_lt128)
  have h_t_26 : exactVal envT M₀ t_26 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_25 h_t_23 htv_lt128 rfl rfl rfl)
  have h_t_27 : ∃ v, exactVal envT M₀ t_27 = some v ∧ FP.ofVal .fp32 v = some (fExt 28) := (hleaf_bare h_t_26 rfl)
  have h_t_28 : ∃ v, exactVal envT M₀ t_28 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (hleaf_bot h_t_24) (hleaf_bot h_t_27))
  have h_t_29 : ∃ v, exactVal envT M₀ t_29 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_19) (hleaf_bot h_t_22)) h_t_28)
  have h_t_30 : exactVal envT M₀ t_30 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_9 htid_0 htv_lt128 rfl rfl rfl)
  have h_t_31 : ∃ v, exactVal envT M₀ t_31 = some v ∧ FP.ofVal .fp32 v = some (fExt 2) := (hleaf_bare h_t_30 rfl)
  have h_t_32 : exactVal envT M₀ t_32 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_30 htv_lt128 rfl) htv_lt128)
  have h_t_33 : exactVal envT M₀ t_33 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_32 h_t_30 htv_lt128 rfl rfl rfl)
  have h_t_34 : ∃ v, exactVal envT M₀ t_34 = some v ∧ FP.ofVal .fp32 v = some (fExt 18) := (hleaf_bare h_t_33 rfl)
  have h_t_35 : exactVal envT M₀ t_35 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_32 h_t_30 htv_lt128 rfl rfl rfl)
  have h_t_36 : ∃ v, exactVal envT M₀ t_36 = some v ∧ FP.ofVal .fp32 v = some (fExt 10) := (hleaf_bare h_t_35 rfl)
  have h_t_37 : exactVal envT M₀ t_37 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_35 htv_lt128 rfl) htv_lt128)
  have h_t_38 : exactVal envT M₀ t_38 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_37 h_t_35 htv_lt128 rfl rfl rfl)
  have h_t_39 : ∃ v, exactVal envT M₀ t_39 = some v ∧ FP.ofVal .fp32 v = some (fExt 26) := (hleaf_bare h_t_38 rfl)
  have h_t_40 : ∃ v, exactVal envT M₀ t_40 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (hleaf_bot h_t_36) (hleaf_bot h_t_39))
  have h_t_41 : exactVal envT M₀ t_41 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_32 h_t_30 htv_lt128 rfl rfl rfl)
  have h_t_42 : ∃ v, exactVal envT M₀ t_42 = some v ∧ FP.ofVal .fp32 v = some (fExt 6) := (hleaf_bare h_t_41 rfl)
  have h_t_43 : exactVal envT M₀ t_43 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_41 htv_lt128 rfl) htv_lt128)
  have h_t_44 : exactVal envT M₀ t_44 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_43 h_t_41 htv_lt128 rfl rfl rfl)
  have h_t_45 : ∃ v, exactVal envT M₀ t_45 = some v ∧ FP.ofVal .fp32 v = some (fExt 22) := (hleaf_bare h_t_44 rfl)
  have h_t_46 : exactVal envT M₀ t_46 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_43 h_t_41 htv_lt128 rfl rfl rfl)
  have h_t_47 : ∃ v, exactVal envT M₀ t_47 = some v ∧ FP.ofVal .fp32 v = some (fExt 14) := (hleaf_bare h_t_46 rfl)
  have h_t_48 : exactVal envT M₀ t_48 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_46 htv_lt128 rfl) htv_lt128)
  have h_t_49 : exactVal envT M₀ t_49 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_48 h_t_46 htv_lt128 rfl rfl rfl)
  have h_t_50 : ∃ v, exactVal envT M₀ t_50 = some v ∧ FP.ofVal .fp32 v = some (fExt 30) := (hleaf_bare h_t_49 rfl)
  have h_t_51 : ∃ v, exactVal envT M₀ t_51 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (hleaf_bot h_t_47) (hleaf_bot h_t_50))
  have h_t_52 : ∃ v, exactVal envT M₀ t_52 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_42) (hleaf_bot h_t_45)) h_t_51)
  have h_t_53 : ∃ v, exactVal envT M₀ t_53 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_31) (hleaf_bot h_t_34)) h_t_40) h_t_52)
  have h_t_54 : exactVal envT M₀ t_54 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_9 htid_0 htv_lt128 rfl rfl rfl)
  have h_t_55 : ∃ v, exactVal envT M₀ t_55 = some v ∧ FP.ofVal .fp32 v = some (fExt 1) := (hleaf_bare h_t_54 rfl)
  have h_t_56 : exactVal envT M₀ t_56 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_54 htv_lt128 rfl) htv_lt128)
  have h_t_57 : exactVal envT M₀ t_57 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_56 h_t_54 htv_lt128 rfl rfl rfl)
  have h_t_58 : ∃ v, exactVal envT M₀ t_58 = some v ∧ FP.ofVal .fp32 v = some (fExt 17) := (hleaf_bare h_t_57 rfl)
  have h_t_59 : exactVal envT M₀ t_59 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_56 h_t_54 htv_lt128 rfl rfl rfl)
  have h_t_60 : ∃ v, exactVal envT M₀ t_60 = some v ∧ FP.ofVal .fp32 v = some (fExt 9) := (hleaf_bare h_t_59 rfl)
  have h_t_61 : exactVal envT M₀ t_61 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_59 htv_lt128 rfl) htv_lt128)
  have h_t_62 : exactVal envT M₀ t_62 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_61 h_t_59 htv_lt128 rfl rfl rfl)
  have h_t_63 : ∃ v, exactVal envT M₀ t_63 = some v ∧ FP.ofVal .fp32 v = some (fExt 25) := (hleaf_bare h_t_62 rfl)
  have h_t_64 : ∃ v, exactVal envT M₀ t_64 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (hleaf_bot h_t_60) (hleaf_bot h_t_63))
  have h_t_65 : exactVal envT M₀ t_65 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_56 h_t_54 htv_lt128 rfl rfl rfl)
  have h_t_66 : ∃ v, exactVal envT M₀ t_66 = some v ∧ FP.ofVal .fp32 v = some (fExt 5) := (hleaf_bare h_t_65 rfl)
  have h_t_67 : exactVal envT M₀ t_67 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_65 htv_lt128 rfl) htv_lt128)
  have h_t_68 : exactVal envT M₀ t_68 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_67 h_t_65 htv_lt128 rfl rfl rfl)
  have h_t_69 : ∃ v, exactVal envT M₀ t_69 = some v ∧ FP.ofVal .fp32 v = some (fExt 21) := (hleaf_bare h_t_68 rfl)
  have h_t_70 : exactVal envT M₀ t_70 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_67 h_t_65 htv_lt128 rfl rfl rfl)
  have h_t_71 : ∃ v, exactVal envT M₀ t_71 = some v ∧ FP.ofVal .fp32 v = some (fExt 13) := (hleaf_bare h_t_70 rfl)
  have h_t_72 : exactVal envT M₀ t_72 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_70 htv_lt128 rfl) htv_lt128)
  have h_t_73 : exactVal envT M₀ t_73 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_72 h_t_70 htv_lt128 rfl rfl rfl)
  have h_t_74 : ∃ v, exactVal envT M₀ t_74 = some v ∧ FP.ofVal .fp32 v = some (fExt 29) := (hleaf_bare h_t_73 rfl)
  have h_t_75 : ∃ v, exactVal envT M₀ t_75 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (hleaf_bot h_t_71) (hleaf_bot h_t_74))
  have h_t_76 : ∃ v, exactVal envT M₀ t_76 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_66) (hleaf_bot h_t_69)) h_t_75)
  have h_t_77 : exactVal envT M₀ t_77 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_56 h_t_54 htv_lt128 rfl rfl rfl)
  have h_t_78 : ∃ v, exactVal envT M₀ t_78 = some v ∧ FP.ofVal .fp32 v = some (fExt 3) := (hleaf_bare h_t_77 rfl)
  have h_t_79 : exactVal envT M₀ t_79 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_77 htv_lt128 rfl) htv_lt128)
  have h_t_80 : exactVal envT M₀ t_80 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_79 h_t_77 htv_lt128 rfl rfl rfl)
  have h_t_81 : ∃ v, exactVal envT M₀ t_81 = some v ∧ FP.ofVal .fp32 v = some (fExt 19) := (hleaf_bare h_t_80 rfl)
  have h_t_82 : exactVal envT M₀ t_82 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_79 h_t_77 htv_lt128 rfl rfl rfl)
  have h_t_83 : ∃ v, exactVal envT M₀ t_83 = some v ∧ FP.ofVal .fp32 v = some (fExt 11) := (hleaf_bare h_t_82 rfl)
  have h_t_84 : exactVal envT M₀ t_84 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_82 htv_lt128 rfl) htv_lt128)
  have h_t_85 : exactVal envT M₀ t_85 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_84 h_t_82 htv_lt128 rfl rfl rfl)
  have h_t_86 : ∃ v, exactVal envT M₀ t_86 = some v ∧ FP.ofVal .fp32 v = some (fExt 27) := (hleaf_bare h_t_85 rfl)
  have h_t_87 : ∃ v, exactVal envT M₀ t_87 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (hleaf_bot h_t_83) (hleaf_bot h_t_86))
  have h_t_88 : exactVal envT M₀ t_88 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_79 h_t_77 htv_lt128 rfl rfl rfl)
  have h_t_89 : ∃ v, exactVal envT M₀ t_89 = some v ∧ FP.ofVal .fp32 v = some (fExt 7) := (hleaf_bare h_t_88 rfl)
  have h_t_90 : exactVal envT M₀ t_90 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_88 htv_lt128 rfl) htv_lt128)
  have h_t_91 : exactVal envT M₀ t_91 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_90 h_t_88 htv_lt128 rfl rfl rfl)
  have h_t_92 : ∃ v, exactVal envT M₀ t_92 = some v ∧ FP.ofVal .fp32 v = some (fExt 23) := (hleaf_bare h_t_91 rfl)
  have h_t_93 : exactVal envT M₀ t_93 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_90 h_t_88 htv_lt128 rfl rfl rfl)
  have h_t_94 : ∃ v, exactVal envT M₀ t_94 = some v ∧ FP.ofVal .fp32 v = some (fExt 15) := (hleaf_bare h_t_93 rfl)
  have h_t_95 : exactVal envT M₀ t_95 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_93 htv_lt128 rfl) htv_lt128)
  have h_t_96 : exactVal envT M₀ t_96 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_95 h_t_93 htv_lt128 rfl rfl rfl)
  have h_t_97 : ∃ v, exactVal envT M₀ t_97 = some v ∧ FP.ofVal .fp32 v = some (fExt 31) := (hleaf_bare h_t_96 rfl)
  have h_t_98 : ∃ v, exactVal envT M₀ t_98 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (hleaf_bot h_t_94) (hleaf_bot h_t_97))
  have h_t_99 : ∃ v, exactVal envT M₀ t_99 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_89) (hleaf_bot h_t_92)) h_t_98)
  have h_t_100 : ∃ v, exactVal envT M₀ t_100 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_78) (hleaf_bot h_t_81)) h_t_87) h_t_99)
  have h_t_101 : ∃ v, exactVal envT M₀ t_101 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_55) (hleaf_bot h_t_58)) h_t_64) h_t_76) h_t_100)
  have h_t_102 : ∃ v, exactVal envT M₀ t_102 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_7) (hleaf_bot h_t_11)) h_t_17) h_t_29) h_t_53) h_t_101)
  have h_t_103 : exactVal envT M₀ t_103 = some (.int 0) := (exactVal_msafe_bot h_t_102)
  have h_t_104 : exactVal envT M₀ t_104 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_10 htv_lt128 rfl) htv_lt128)
  have h_t_105 : exactVal envT M₀ t_105 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_104 h_t_10 htv_lt128 rfl rfl rfl)
  have h_t_106 : exactVal envT M₀ t_106 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_104 h_t_10 htv_lt128 rfl rfl rfl)
  have h_t_107 : exactVal envT M₀ t_107 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_106 htv_lt128 rfl) htv_lt128)
  have h_t_108 : exactVal envT M₀ t_108 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_107 h_t_106 htv_lt128 rfl rfl rfl)
  have h_t_109 : exactVal envT M₀ t_109 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_104 h_t_10 htv_lt128 rfl rfl rfl)
  have h_t_110 : exactVal envT M₀ t_110 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_109 htv_lt128 rfl) htv_lt128)
  have h_t_111 : exactVal envT M₀ t_111 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_110 h_t_109 htv_lt128 rfl rfl rfl)
  have h_t_112 : exactVal envT M₀ t_112 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_110 h_t_109 htv_lt128 rfl rfl rfl)
  have h_t_113 : exactVal envT M₀ t_113 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_112 htv_lt128 rfl) htv_lt128)
  have h_t_114 : exactVal envT M₀ t_114 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_113 h_t_112 htv_lt128 rfl rfl rfl)
  have h_t_115 : exactVal envT M₀ t_115 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_104 h_t_10 htv_lt128 rfl rfl rfl)
  have h_t_116 : exactVal envT M₀ t_116 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_115 htv_lt128 rfl) htv_lt128)
  have h_t_117 : exactVal envT M₀ t_117 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_116 h_t_115 htv_lt128 rfl rfl rfl)
  have h_t_118 : exactVal envT M₀ t_118 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_116 h_t_115 htv_lt128 rfl rfl rfl)
  have h_t_119 : exactVal envT M₀ t_119 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_118 htv_lt128 rfl) htv_lt128)
  have h_t_120 : exactVal envT M₀ t_120 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_119 h_t_118 htv_lt128 rfl rfl rfl)
  have h_t_121 : exactVal envT M₀ t_121 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_116 h_t_115 htv_lt128 rfl rfl rfl)
  have h_t_122 : exactVal envT M₀ t_122 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_121 htv_lt128 rfl) htv_lt128)
  have h_t_123 : exactVal envT M₀ t_123 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_122 h_t_121 htv_lt128 rfl rfl rfl)
  have h_t_124 : exactVal envT M₀ t_124 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_122 h_t_121 htv_lt128 rfl rfl rfl)
  have h_t_125 : exactVal envT M₀ t_125 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_124 htv_lt128 rfl) htv_lt128)
  have h_t_126 : exactVal envT M₀ t_126 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_125 h_t_124 htv_lt128 rfl rfl rfl)
  have h_t_127 : ∃ v, exactVal envT M₀ t_127 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_11) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 0) h_t_104 h_t_10 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_105 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 8) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_105 htv_lt128 rfl) htv_lt128) h_t_105 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_106 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 4) h_t_107 h_t_106 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_108 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 12) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_108 htv_lt128 rfl) htv_lt128) h_t_108 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_109 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 2) h_t_110 h_t_109 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_111 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 10) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_111 htv_lt128 rfl) htv_lt128) h_t_111 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_112 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 6) h_t_113 h_t_112 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_114 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 14) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_114 htv_lt128 rfl) htv_lt128) h_t_114 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_115 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 1) h_t_116 h_t_115 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_117 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 9) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_117 htv_lt128 rfl) htv_lt128) h_t_117 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_118 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 5) h_t_119 h_t_118 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_120 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 13) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_120 htv_lt128 rfl) htv_lt128) h_t_120 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_121 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 3) h_t_122 h_t_121 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_123 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 11) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_123 htv_lt128 rfl) htv_lt128) h_t_123 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_124 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 7) h_t_125 h_t_124 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_126 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 15) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_126 htv_lt128 rfl) htv_lt128) h_t_126 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_8 h_t_9 h_t_102 h_t_10 h_t_104 h_t_105 h_t_106 h_t_107 h_t_108 h_t_109 h_t_110 h_t_111 h_t_112 h_t_113 h_t_114 h_t_115 h_t_116 h_t_117 h_t_118 h_t_119 h_t_120 h_t_121 h_t_122 h_t_123 h_t_124 h_t_125 h_t_126
  have h_t_128 : exactVal envT M₀ t_128 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_14 h_t_12 htv_lt128 rfl rfl rfl)
  have h_t_129 : exactVal envT M₀ t_129 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_14 h_t_12 htv_lt128 rfl rfl rfl)
  have h_t_130 : exactVal envT M₀ t_130 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_129 htv_lt128 rfl) htv_lt128)
  have h_t_131 : exactVal envT M₀ t_131 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_130 h_t_129 htv_lt128 rfl rfl rfl)
  have h_t_132 : exactVal envT M₀ t_132 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_14 h_t_12 htv_lt128 rfl rfl rfl)
  have h_t_133 : exactVal envT M₀ t_133 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_132 htv_lt128 rfl) htv_lt128)
  have h_t_134 : exactVal envT M₀ t_134 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_133 h_t_132 htv_lt128 rfl rfl rfl)
  have h_t_135 : exactVal envT M₀ t_135 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_133 h_t_132 htv_lt128 rfl rfl rfl)
  have h_t_136 : exactVal envT M₀ t_136 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_135 htv_lt128 rfl) htv_lt128)
  have h_t_137 : exactVal envT M₀ t_137 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_136 h_t_135 htv_lt128 rfl rfl rfl)
  have h_t_138 : exactVal envT M₀ t_138 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_14 h_t_12 htv_lt128 rfl rfl rfl)
  have h_t_139 : exactVal envT M₀ t_139 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_138 htv_lt128 rfl) htv_lt128)
  have h_t_140 : exactVal envT M₀ t_140 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_139 h_t_138 htv_lt128 rfl rfl rfl)
  have h_t_141 : exactVal envT M₀ t_141 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_139 h_t_138 htv_lt128 rfl rfl rfl)
  have h_t_142 : exactVal envT M₀ t_142 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_141 htv_lt128 rfl) htv_lt128)
  have h_t_143 : exactVal envT M₀ t_143 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_142 h_t_141 htv_lt128 rfl rfl rfl)
  have h_t_144 : exactVal envT M₀ t_144 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_139 h_t_138 htv_lt128 rfl rfl rfl)
  have h_t_145 : exactVal envT M₀ t_145 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_144 htv_lt128 rfl) htv_lt128)
  have h_t_146 : exactVal envT M₀ t_146 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_145 h_t_144 htv_lt128 rfl rfl rfl)
  have h_t_147 : exactVal envT M₀ t_147 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_145 h_t_144 htv_lt128 rfl rfl rfl)
  have h_t_148 : exactVal envT M₀ t_148 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_147 htv_lt128 rfl) htv_lt128)
  have h_t_149 : exactVal envT M₀ t_149 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_148 h_t_147 htv_lt128 rfl rfl rfl)
  have h_t_150 : ∃ v, exactVal envT M₀ t_150 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot h_t_17 (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_128 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 16) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_128 htv_lt128 rfl) htv_lt128) h_t_128 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_129 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 28) h_t_130 h_t_129 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_131 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 20) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_131 htv_lt128 rfl) htv_lt128) h_t_131 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_132 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 26) h_t_133 h_t_132 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_134 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 18) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_134 htv_lt128 rfl) htv_lt128) h_t_134 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_135 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 30) h_t_136 h_t_135 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_137 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 22) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_137 htv_lt128 rfl) htv_lt128) h_t_137 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_138 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 25) h_t_139 h_t_138 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_140 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 17) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_140 htv_lt128 rfl) htv_lt128) h_t_140 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_141 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 29) h_t_142 h_t_141 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_143 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 21) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_143 htv_lt128 rfl) htv_lt128) h_t_143 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_144 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 27) h_t_145 h_t_144 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_146 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 19) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_146 htv_lt128 rfl) htv_lt128) h_t_146 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_147 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 31) h_t_148 h_t_147 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_149 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 23) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_149 htv_lt128 rfl) htv_lt128) h_t_149 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_12 h_t_14 h_t_17 h_t_128 h_t_129 h_t_130 h_t_131 h_t_132 h_t_133 h_t_134 h_t_135 h_t_136 h_t_137 h_t_138 h_t_139 h_t_140 h_t_141 h_t_142 h_t_143 h_t_144 h_t_145 h_t_146 h_t_147 h_t_148 h_t_149
  have h_t_151 : exactVal envT M₀ t_151 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_15 htv_lt128 rfl) htv_lt128)
  have h_t_152 : exactVal envT M₀ t_152 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_151 h_t_15 htv_lt128 rfl rfl rfl)
  have h_t_153 : exactVal envT M₀ t_153 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_151 h_t_15 htv_lt128 rfl rfl rfl)
  have h_t_154 : exactVal envT M₀ t_154 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_153 htv_lt128 rfl) htv_lt128)
  have h_t_155 : exactVal envT M₀ t_155 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_154 h_t_153 htv_lt128 rfl rfl rfl)
  have h_t_156 : exactVal envT M₀ t_156 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_151 h_t_15 htv_lt128 rfl rfl rfl)
  have h_t_157 : exactVal envT M₀ t_157 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_156 htv_lt128 rfl) htv_lt128)
  have h_t_158 : exactVal envT M₀ t_158 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_157 h_t_156 htv_lt128 rfl rfl rfl)
  have h_t_159 : exactVal envT M₀ t_159 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_157 h_t_156 htv_lt128 rfl rfl rfl)
  have h_t_160 : exactVal envT M₀ t_160 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_159 htv_lt128 rfl) htv_lt128)
  have h_t_161 : exactVal envT M₀ t_161 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_160 h_t_159 htv_lt128 rfl rfl rfl)
  have h_t_162 : exactVal envT M₀ t_162 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_151 h_t_15 htv_lt128 rfl rfl rfl)
  have h_t_163 : exactVal envT M₀ t_163 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_162 htv_lt128 rfl) htv_lt128)
  have h_t_164 : exactVal envT M₀ t_164 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_163 h_t_162 htv_lt128 rfl rfl rfl)
  have h_t_165 : exactVal envT M₀ t_165 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_163 h_t_162 htv_lt128 rfl rfl rfl)
  have h_t_166 : exactVal envT M₀ t_166 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_165 htv_lt128 rfl) htv_lt128)
  have h_t_167 : exactVal envT M₀ t_167 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_166 h_t_165 htv_lt128 rfl rfl rfl)
  have h_t_168 : exactVal envT M₀ t_168 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_163 h_t_162 htv_lt128 rfl rfl rfl)
  have h_t_169 : exactVal envT M₀ t_169 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_168 htv_lt128 rfl) htv_lt128)
  have h_t_170 : exactVal envT M₀ t_170 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_169 h_t_168 htv_lt128 rfl rfl rfl)
  have h_t_171 : exactVal envT M₀ t_171 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_169 h_t_168 htv_lt128 rfl rfl rfl)
  have h_t_172 : exactVal envT M₀ t_172 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_171 htv_lt128 rfl) htv_lt128)
  have h_t_173 : exactVal envT M₀ t_173 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_172 h_t_171 htv_lt128 rfl rfl rfl)
  have h_t_174 : ∃ v, exactVal envT M₀ t_174 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_16) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 8) h_t_151 h_t_15 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_152 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 0) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_152 htv_lt128 rfl) htv_lt128) h_t_152 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_153 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 12) h_t_154 h_t_153 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_155 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 4) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_155 htv_lt128 rfl) htv_lt128) h_t_155 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_156 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 10) h_t_157 h_t_156 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_158 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 2) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_158 htv_lt128 rfl) htv_lt128) h_t_158 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_159 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 14) h_t_160 h_t_159 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_161 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 6) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_161 htv_lt128 rfl) htv_lt128) h_t_161 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_162 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 9) h_t_163 h_t_162 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_164 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 1) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_164 htv_lt128 rfl) htv_lt128) h_t_164 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_165 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 13) h_t_166 h_t_165 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_167 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 5) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_167 htv_lt128 rfl) htv_lt128) h_t_167 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_168 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 11) h_t_169 h_t_168 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_170 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 3) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_170 htv_lt128 rfl) htv_lt128) h_t_170 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_171 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 15) h_t_172 h_t_171 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_173 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 7) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_173 htv_lt128 rfl) htv_lt128) h_t_173 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_15 h_t_151 h_t_152 h_t_153 h_t_154 h_t_155 h_t_156 h_t_157 h_t_158 h_t_159 h_t_160 h_t_161 h_t_162 h_t_163 h_t_164 h_t_165 h_t_166 h_t_167 h_t_168 h_t_169 h_t_170 h_t_171 h_t_172 h_t_173
  have h_t_175 : exactVal envT M₀ t_175 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_20 h_t_18 htv_lt128 rfl rfl rfl)
  have h_t_176 : exactVal envT M₀ t_176 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_175 htv_lt128 rfl) htv_lt128)
  have h_t_177 : exactVal envT M₀ t_177 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_176 h_t_175 htv_lt128 rfl rfl rfl)
  have h_t_178 : exactVal envT M₀ t_178 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_20 h_t_18 htv_lt128 rfl rfl rfl)
  have h_t_179 : exactVal envT M₀ t_179 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_178 htv_lt128 rfl) htv_lt128)
  have h_t_180 : exactVal envT M₀ t_180 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_179 h_t_178 htv_lt128 rfl rfl rfl)
  have h_t_181 : exactVal envT M₀ t_181 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_179 h_t_178 htv_lt128 rfl rfl rfl)
  have h_t_182 : exactVal envT M₀ t_182 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_181 htv_lt128 rfl) htv_lt128)
  have h_t_183 : exactVal envT M₀ t_183 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_182 h_t_181 htv_lt128 rfl rfl rfl)
  have h_t_184 : exactVal envT M₀ t_184 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_20 h_t_18 htv_lt128 rfl rfl rfl)
  have h_t_185 : exactVal envT M₀ t_185 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_184 htv_lt128 rfl) htv_lt128)
  have h_t_186 : exactVal envT M₀ t_186 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_185 h_t_184 htv_lt128 rfl rfl rfl)
  have h_t_187 : exactVal envT M₀ t_187 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_185 h_t_184 htv_lt128 rfl rfl rfl)
  have h_t_188 : exactVal envT M₀ t_188 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_187 htv_lt128 rfl) htv_lt128)
  have h_t_189 : exactVal envT M₀ t_189 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_188 h_t_187 htv_lt128 rfl rfl rfl)
  have h_t_190 : exactVal envT M₀ t_190 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_185 h_t_184 htv_lt128 rfl rfl rfl)
  have h_t_191 : exactVal envT M₀ t_191 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_190 htv_lt128 rfl) htv_lt128)
  have h_t_192 : exactVal envT M₀ t_192 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_191 h_t_190 htv_lt128 rfl rfl rfl)
  have h_t_193 : exactVal envT M₀ t_193 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_191 h_t_190 htv_lt128 rfl rfl rfl)
  have h_t_194 : exactVal envT M₀ t_194 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_193 htv_lt128 rfl) htv_lt128)
  have h_t_195 : exactVal envT M₀ t_195 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_194 h_t_193 htv_lt128 rfl rfl rfl)
  have h_t_196 : ∃ v, exactVal envT M₀ t_196 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot h_t_29 (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_175 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 16) h_t_176 h_t_175 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_177 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 24) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_177 htv_lt128 rfl) htv_lt128) h_t_177 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_178 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 22) h_t_179 h_t_178 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_180 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 30) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_180 htv_lt128 rfl) htv_lt128) h_t_180 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_181 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 18) h_t_182 h_t_181 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_183 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 26) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_183 htv_lt128 rfl) htv_lt128) h_t_183 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_184 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 21) h_t_185 h_t_184 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_186 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 29) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_186 htv_lt128 rfl) htv_lt128) h_t_186 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_187 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 17) h_t_188 h_t_187 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_189 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 25) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_189 htv_lt128 rfl) htv_lt128) h_t_189 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_190 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 23) h_t_191 h_t_190 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_192 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 31) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_192 htv_lt128 rfl) htv_lt128) h_t_192 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_193 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 19) h_t_194 h_t_193 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_195 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 27) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_195 htv_lt128 rfl) htv_lt128) h_t_195 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_18 h_t_20 h_t_29 h_t_175 h_t_176 h_t_177 h_t_178 h_t_179 h_t_180 h_t_181 h_t_182 h_t_183 h_t_184 h_t_185 h_t_186 h_t_187 h_t_188 h_t_189 h_t_190 h_t_191 h_t_192 h_t_193 h_t_194 h_t_195
  have h_t_197 : exactVal envT M₀ t_197 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_21 htv_lt128 rfl) htv_lt128)
  have h_t_198 : exactVal envT M₀ t_198 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_197 h_t_21 htv_lt128 rfl rfl rfl)
  have h_t_199 : exactVal envT M₀ t_199 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_197 h_t_21 htv_lt128 rfl rfl rfl)
  have h_t_200 : exactVal envT M₀ t_200 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_199 htv_lt128 rfl) htv_lt128)
  have h_t_201 : exactVal envT M₀ t_201 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_200 h_t_199 htv_lt128 rfl rfl rfl)
  have h_t_202 : exactVal envT M₀ t_202 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_197 h_t_21 htv_lt128 rfl rfl rfl)
  have h_t_203 : exactVal envT M₀ t_203 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_202 htv_lt128 rfl) htv_lt128)
  have h_t_204 : exactVal envT M₀ t_204 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_203 h_t_202 htv_lt128 rfl rfl rfl)
  have h_t_205 : exactVal envT M₀ t_205 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_203 h_t_202 htv_lt128 rfl rfl rfl)
  have h_t_206 : exactVal envT M₀ t_206 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_205 htv_lt128 rfl) htv_lt128)
  have h_t_207 : exactVal envT M₀ t_207 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_206 h_t_205 htv_lt128 rfl rfl rfl)
  have h_t_208 : exactVal envT M₀ t_208 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_197 h_t_21 htv_lt128 rfl rfl rfl)
  have h_t_209 : exactVal envT M₀ t_209 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_208 htv_lt128 rfl) htv_lt128)
  have h_t_210 : exactVal envT M₀ t_210 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_209 h_t_208 htv_lt128 rfl rfl rfl)
  have h_t_211 : exactVal envT M₀ t_211 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_209 h_t_208 htv_lt128 rfl rfl rfl)
  have h_t_212 : exactVal envT M₀ t_212 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_211 htv_lt128 rfl) htv_lt128)
  have h_t_213 : exactVal envT M₀ t_213 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_212 h_t_211 htv_lt128 rfl rfl rfl)
  have h_t_214 : exactVal envT M₀ t_214 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_209 h_t_208 htv_lt128 rfl rfl rfl)
  have h_t_215 : exactVal envT M₀ t_215 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_214 htv_lt128 rfl) htv_lt128)
  have h_t_216 : exactVal envT M₀ t_216 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_215 h_t_214 htv_lt128 rfl rfl rfl)
  have h_t_217 : exactVal envT M₀ t_217 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_215 h_t_214 htv_lt128 rfl rfl rfl)
  have h_t_218 : exactVal envT M₀ t_218 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_217 htv_lt128 rfl) htv_lt128)
  have h_t_219 : exactVal envT M₀ t_219 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_218 h_t_217 htv_lt128 rfl rfl rfl)
  have h_t_220 : ∃ v, exactVal envT M₀ t_220 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_22) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 4) h_t_197 h_t_21 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_198 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 12) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_198 htv_lt128 rfl) htv_lt128) h_t_198 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_199 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 0) h_t_200 h_t_199 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_201 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 8) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_201 htv_lt128 rfl) htv_lt128) h_t_201 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_202 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 6) h_t_203 h_t_202 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_204 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 14) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_204 htv_lt128 rfl) htv_lt128) h_t_204 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_205 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 2) h_t_206 h_t_205 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_207 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 10) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_207 htv_lt128 rfl) htv_lt128) h_t_207 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_208 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 5) h_t_209 h_t_208 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_210 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 13) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_210 htv_lt128 rfl) htv_lt128) h_t_210 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_211 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 1) h_t_212 h_t_211 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_213 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 9) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_213 htv_lt128 rfl) htv_lt128) h_t_213 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_214 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 7) h_t_215 h_t_214 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_216 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 15) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_216 htv_lt128 rfl) htv_lt128) h_t_216 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_217 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 3) h_t_218 h_t_217 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_219 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 11) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_219 htv_lt128 rfl) htv_lt128) h_t_219 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_21 h_t_197 h_t_198 h_t_199 h_t_200 h_t_201 h_t_202 h_t_203 h_t_204 h_t_205 h_t_206 h_t_207 h_t_208 h_t_209 h_t_210 h_t_211 h_t_212 h_t_213 h_t_214 h_t_215 h_t_216 h_t_217 h_t_218 h_t_219
  have h_t_221 : exactVal envT M₀ t_221 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_25 h_t_23 htv_lt128 rfl rfl rfl)
  have h_t_222 : exactVal envT M₀ t_222 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_25 h_t_23 htv_lt128 rfl rfl rfl)
  have h_t_223 : exactVal envT M₀ t_223 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_222 htv_lt128 rfl) htv_lt128)
  have h_t_224 : exactVal envT M₀ t_224 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_223 h_t_222 htv_lt128 rfl rfl rfl)
  have h_t_225 : exactVal envT M₀ t_225 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_25 h_t_23 htv_lt128 rfl rfl rfl)
  have h_t_226 : exactVal envT M₀ t_226 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_225 htv_lt128 rfl) htv_lt128)
  have h_t_227 : exactVal envT M₀ t_227 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_226 h_t_225 htv_lt128 rfl rfl rfl)
  have h_t_228 : exactVal envT M₀ t_228 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_226 h_t_225 htv_lt128 rfl rfl rfl)
  have h_t_229 : exactVal envT M₀ t_229 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_228 htv_lt128 rfl) htv_lt128)
  have h_t_230 : exactVal envT M₀ t_230 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_229 h_t_228 htv_lt128 rfl rfl rfl)
  have h_t_231 : exactVal envT M₀ t_231 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_25 h_t_23 htv_lt128 rfl rfl rfl)
  have h_t_232 : exactVal envT M₀ t_232 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_231 htv_lt128 rfl) htv_lt128)
  have h_t_233 : exactVal envT M₀ t_233 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_232 h_t_231 htv_lt128 rfl rfl rfl)
  have h_t_234 : exactVal envT M₀ t_234 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_232 h_t_231 htv_lt128 rfl rfl rfl)
  have h_t_235 : exactVal envT M₀ t_235 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_234 htv_lt128 rfl) htv_lt128)
  have h_t_236 : exactVal envT M₀ t_236 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_235 h_t_234 htv_lt128 rfl rfl rfl)
  have h_t_237 : exactVal envT M₀ t_237 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_232 h_t_231 htv_lt128 rfl rfl rfl)
  have h_t_238 : exactVal envT M₀ t_238 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_237 htv_lt128 rfl) htv_lt128)
  have h_t_239 : exactVal envT M₀ t_239 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_238 h_t_237 htv_lt128 rfl rfl rfl)
  have h_t_240 : exactVal envT M₀ t_240 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_238 h_t_237 htv_lt128 rfl rfl rfl)
  have h_t_241 : exactVal envT M₀ t_241 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_240 htv_lt128 rfl) htv_lt128)
  have h_t_242 : exactVal envT M₀ t_242 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_241 h_t_240 htv_lt128 rfl rfl rfl)
  have h_t_243 : ∃ v, exactVal envT M₀ t_243 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot h_t_28 (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_221 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 20) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_221 htv_lt128 rfl) htv_lt128) h_t_221 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_222 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 24) h_t_223 h_t_222 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_224 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 16) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_224 htv_lt128 rfl) htv_lt128) h_t_224 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_225 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 30) h_t_226 h_t_225 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_227 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 22) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_227 htv_lt128 rfl) htv_lt128) h_t_227 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_228 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 26) h_t_229 h_t_228 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_230 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 18) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_230 htv_lt128 rfl) htv_lt128) h_t_230 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_231 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 29) h_t_232 h_t_231 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_233 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 21) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_233 htv_lt128 rfl) htv_lt128) h_t_233 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_234 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 25) h_t_235 h_t_234 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_236 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 17) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_236 htv_lt128 rfl) htv_lt128) h_t_236 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_237 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 31) h_t_238 h_t_237 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_239 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 23) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_239 htv_lt128 rfl) htv_lt128) h_t_239 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_240 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 27) h_t_241 h_t_240 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_242 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 19) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_242 htv_lt128 rfl) htv_lt128) h_t_242 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_23 h_t_25 h_t_28 h_t_221 h_t_222 h_t_223 h_t_224 h_t_225 h_t_226 h_t_227 h_t_228 h_t_229 h_t_230 h_t_231 h_t_232 h_t_233 h_t_234 h_t_235 h_t_236 h_t_237 h_t_238 h_t_239 h_t_240 h_t_241 h_t_242
  have h_t_244 : exactVal envT M₀ t_244 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_26 htv_lt128 rfl) htv_lt128)
  have h_t_245 : exactVal envT M₀ t_245 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_244 h_t_26 htv_lt128 rfl rfl rfl)
  have h_t_246 : exactVal envT M₀ t_246 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_244 h_t_26 htv_lt128 rfl rfl rfl)
  have h_t_247 : exactVal envT M₀ t_247 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_246 htv_lt128 rfl) htv_lt128)
  have h_t_248 : exactVal envT M₀ t_248 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_247 h_t_246 htv_lt128 rfl rfl rfl)
  have h_t_249 : exactVal envT M₀ t_249 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_244 h_t_26 htv_lt128 rfl rfl rfl)
  have h_t_250 : exactVal envT M₀ t_250 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_249 htv_lt128 rfl) htv_lt128)
  have h_t_251 : exactVal envT M₀ t_251 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_250 h_t_249 htv_lt128 rfl rfl rfl)
  have h_t_252 : exactVal envT M₀ t_252 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_250 h_t_249 htv_lt128 rfl rfl rfl)
  have h_t_253 : exactVal envT M₀ t_253 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_252 htv_lt128 rfl) htv_lt128)
  have h_t_254 : exactVal envT M₀ t_254 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_253 h_t_252 htv_lt128 rfl rfl rfl)
  have h_t_255 : exactVal envT M₀ t_255 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_244 h_t_26 htv_lt128 rfl rfl rfl)
  have h_t_256 : exactVal envT M₀ t_256 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_255 htv_lt128 rfl) htv_lt128)
  have h_t_257 : exactVal envT M₀ t_257 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_256 h_t_255 htv_lt128 rfl rfl rfl)
  have h_t_258 : exactVal envT M₀ t_258 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_256 h_t_255 htv_lt128 rfl rfl rfl)
  have h_t_259 : exactVal envT M₀ t_259 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_258 htv_lt128 rfl) htv_lt128)
  have h_t_260 : exactVal envT M₀ t_260 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_259 h_t_258 htv_lt128 rfl rfl rfl)
  have h_t_261 : exactVal envT M₀ t_261 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_256 h_t_255 htv_lt128 rfl rfl rfl)
  have h_t_262 : exactVal envT M₀ t_262 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_261 htv_lt128 rfl) htv_lt128)
  have h_t_263 : exactVal envT M₀ t_263 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_262 h_t_261 htv_lt128 rfl rfl rfl)
  have h_t_264 : exactVal envT M₀ t_264 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_262 h_t_261 htv_lt128 rfl rfl rfl)
  have h_t_265 : exactVal envT M₀ t_265 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_264 htv_lt128 rfl) htv_lt128)
  have h_t_266 : exactVal envT M₀ t_266 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_265 h_t_264 htv_lt128 rfl rfl rfl)
  have h_t_267 : ∃ v, exactVal envT M₀ t_267 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_27) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 12) h_t_244 h_t_26 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_245 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 4) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_245 htv_lt128 rfl) htv_lt128) h_t_245 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_246 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 8) h_t_247 h_t_246 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_248 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 0) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_248 htv_lt128 rfl) htv_lt128) h_t_248 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_249 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 14) h_t_250 h_t_249 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_251 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 6) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_251 htv_lt128 rfl) htv_lt128) h_t_251 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_252 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 10) h_t_253 h_t_252 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_254 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 2) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_254 htv_lt128 rfl) htv_lt128) h_t_254 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_255 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 13) h_t_256 h_t_255 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_257 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 5) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_257 htv_lt128 rfl) htv_lt128) h_t_257 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_258 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 9) h_t_259 h_t_258 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_260 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 1) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_260 htv_lt128 rfl) htv_lt128) h_t_260 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_261 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 15) h_t_262 h_t_261 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_263 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 7) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_263 htv_lt128 rfl) htv_lt128) h_t_263 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_264 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 11) h_t_265 h_t_264 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_266 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 3) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_266 htv_lt128 rfl) htv_lt128) h_t_266 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_26 h_t_244 h_t_245 h_t_246 h_t_247 h_t_248 h_t_249 h_t_250 h_t_251 h_t_252 h_t_253 h_t_254 h_t_255 h_t_256 h_t_257 h_t_258 h_t_259 h_t_260 h_t_261 h_t_262 h_t_263 h_t_264 h_t_265 h_t_266
  have h_t_268 : exactVal envT M₀ t_268 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_32 h_t_30 htv_lt128 rfl rfl rfl)
  have h_t_269 : exactVal envT M₀ t_269 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_268 htv_lt128 rfl) htv_lt128)
  have h_t_270 : exactVal envT M₀ t_270 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_269 h_t_268 htv_lt128 rfl rfl rfl)
  have h_t_271 : exactVal envT M₀ t_271 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_269 h_t_268 htv_lt128 rfl rfl rfl)
  have h_t_272 : exactVal envT M₀ t_272 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_271 htv_lt128 rfl) htv_lt128)
  have h_t_273 : exactVal envT M₀ t_273 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_272 h_t_271 htv_lt128 rfl rfl rfl)
  have h_t_274 : exactVal envT M₀ t_274 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_32 h_t_30 htv_lt128 rfl rfl rfl)
  have h_t_275 : exactVal envT M₀ t_275 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_274 htv_lt128 rfl) htv_lt128)
  have h_t_276 : exactVal envT M₀ t_276 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_275 h_t_274 htv_lt128 rfl rfl rfl)
  have h_t_277 : exactVal envT M₀ t_277 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_275 h_t_274 htv_lt128 rfl rfl rfl)
  have h_t_278 : exactVal envT M₀ t_278 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_277 htv_lt128 rfl) htv_lt128)
  have h_t_279 : exactVal envT M₀ t_279 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_278 h_t_277 htv_lt128 rfl rfl rfl)
  have h_t_280 : exactVal envT M₀ t_280 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_275 h_t_274 htv_lt128 rfl rfl rfl)
  have h_t_281 : exactVal envT M₀ t_281 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_280 htv_lt128 rfl) htv_lt128)
  have h_t_282 : exactVal envT M₀ t_282 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_281 h_t_280 htv_lt128 rfl rfl rfl)
  have h_t_283 : exactVal envT M₀ t_283 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_281 h_t_280 htv_lt128 rfl rfl rfl)
  have h_t_284 : exactVal envT M₀ t_284 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_283 htv_lt128 rfl) htv_lt128)
  have h_t_285 : exactVal envT M₀ t_285 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_284 h_t_283 htv_lt128 rfl rfl rfl)
  have h_t_286 : ∃ v, exactVal envT M₀ t_286 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot h_t_53 (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_268 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 16) h_t_269 h_t_268 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_270 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 24) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_270 htv_lt128 rfl) htv_lt128) h_t_270 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_271 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 20) h_t_272 h_t_271 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_273 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 28) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_273 htv_lt128 rfl) htv_lt128) h_t_273 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_274 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 19) h_t_275 h_t_274 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_276 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 27) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_276 htv_lt128 rfl) htv_lt128) h_t_276 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_277 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 23) h_t_278 h_t_277 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_279 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 31) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_279 htv_lt128 rfl) htv_lt128) h_t_279 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_280 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 17) h_t_281 h_t_280 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_282 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 25) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_282 htv_lt128 rfl) htv_lt128) h_t_282 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_283 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 21) h_t_284 h_t_283 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_285 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 29) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_285 htv_lt128 rfl) htv_lt128) h_t_285 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_30 h_t_32 h_t_53 h_t_268 h_t_269 h_t_270 h_t_271 h_t_272 h_t_273 h_t_274 h_t_275 h_t_276 h_t_277 h_t_278 h_t_279 h_t_280 h_t_281 h_t_282 h_t_283 h_t_284 h_t_285
  have h_t_287 : exactVal envT M₀ t_287 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_33 htv_lt128 rfl) htv_lt128)
  have h_t_288 : exactVal envT M₀ t_288 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_287 h_t_33 htv_lt128 rfl rfl rfl)
  have h_t_289 : exactVal envT M₀ t_289 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_287 h_t_33 htv_lt128 rfl rfl rfl)
  have h_t_290 : exactVal envT M₀ t_290 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_289 htv_lt128 rfl) htv_lt128)
  have h_t_291 : exactVal envT M₀ t_291 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_290 h_t_289 htv_lt128 rfl rfl rfl)
  have h_t_292 : exactVal envT M₀ t_292 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_287 h_t_33 htv_lt128 rfl rfl rfl)
  have h_t_293 : exactVal envT M₀ t_293 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_292 htv_lt128 rfl) htv_lt128)
  have h_t_294 : exactVal envT M₀ t_294 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_293 h_t_292 htv_lt128 rfl rfl rfl)
  have h_t_295 : exactVal envT M₀ t_295 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_293 h_t_292 htv_lt128 rfl rfl rfl)
  have h_t_296 : exactVal envT M₀ t_296 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_295 htv_lt128 rfl) htv_lt128)
  have h_t_297 : exactVal envT M₀ t_297 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_296 h_t_295 htv_lt128 rfl rfl rfl)
  have h_t_298 : exactVal envT M₀ t_298 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_287 h_t_33 htv_lt128 rfl rfl rfl)
  have h_t_299 : exactVal envT M₀ t_299 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_298 htv_lt128 rfl) htv_lt128)
  have h_t_300 : exactVal envT M₀ t_300 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_299 h_t_298 htv_lt128 rfl rfl rfl)
  have h_t_301 : exactVal envT M₀ t_301 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_299 h_t_298 htv_lt128 rfl rfl rfl)
  have h_t_302 : exactVal envT M₀ t_302 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_301 htv_lt128 rfl) htv_lt128)
  have h_t_303 : exactVal envT M₀ t_303 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_302 h_t_301 htv_lt128 rfl rfl rfl)
  have h_t_304 : exactVal envT M₀ t_304 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_299 h_t_298 htv_lt128 rfl rfl rfl)
  have h_t_305 : exactVal envT M₀ t_305 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_304 htv_lt128 rfl) htv_lt128)
  have h_t_306 : exactVal envT M₀ t_306 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_305 h_t_304 htv_lt128 rfl rfl rfl)
  have h_t_307 : exactVal envT M₀ t_307 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_305 h_t_304 htv_lt128 rfl rfl rfl)
  have h_t_308 : exactVal envT M₀ t_308 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_307 htv_lt128 rfl) htv_lt128)
  have h_t_309 : exactVal envT M₀ t_309 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_308 h_t_307 htv_lt128 rfl rfl rfl)
  have h_t_310 : ∃ v, exactVal envT M₀ t_310 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_34) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 2) h_t_287 h_t_33 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_288 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 10) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_288 htv_lt128 rfl) htv_lt128) h_t_288 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_289 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 6) h_t_290 h_t_289 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_291 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 14) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_291 htv_lt128 rfl) htv_lt128) h_t_291 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_292 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 0) h_t_293 h_t_292 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_294 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 8) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_294 htv_lt128 rfl) htv_lt128) h_t_294 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_295 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 4) h_t_296 h_t_295 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_297 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 12) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_297 htv_lt128 rfl) htv_lt128) h_t_297 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_298 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 3) h_t_299 h_t_298 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_300 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 11) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_300 htv_lt128 rfl) htv_lt128) h_t_300 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_301 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 7) h_t_302 h_t_301 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_303 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 15) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_303 htv_lt128 rfl) htv_lt128) h_t_303 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_304 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 1) h_t_305 h_t_304 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_306 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 9) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_306 htv_lt128 rfl) htv_lt128) h_t_306 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_307 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 5) h_t_308 h_t_307 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_309 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 13) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_309 htv_lt128 rfl) htv_lt128) h_t_309 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_33 h_t_287 h_t_288 h_t_289 h_t_290 h_t_291 h_t_292 h_t_293 h_t_294 h_t_295 h_t_296 h_t_297 h_t_298 h_t_299 h_t_300 h_t_301 h_t_302 h_t_303 h_t_304 h_t_305 h_t_306 h_t_307 h_t_308 h_t_309
  have h_t_311 : exactVal envT M₀ t_311 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_37 h_t_35 htv_lt128 rfl rfl rfl)
  have h_t_312 : exactVal envT M₀ t_312 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_37 h_t_35 htv_lt128 rfl rfl rfl)
  have h_t_313 : exactVal envT M₀ t_313 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_312 htv_lt128 rfl) htv_lt128)
  have h_t_314 : exactVal envT M₀ t_314 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_313 h_t_312 htv_lt128 rfl rfl rfl)
  have h_t_315 : exactVal envT M₀ t_315 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_37 h_t_35 htv_lt128 rfl rfl rfl)
  have h_t_316 : exactVal envT M₀ t_316 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_315 htv_lt128 rfl) htv_lt128)
  have h_t_317 : exactVal envT M₀ t_317 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_316 h_t_315 htv_lt128 rfl rfl rfl)
  have h_t_318 : exactVal envT M₀ t_318 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_316 h_t_315 htv_lt128 rfl rfl rfl)
  have h_t_319 : exactVal envT M₀ t_319 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_318 htv_lt128 rfl) htv_lt128)
  have h_t_320 : exactVal envT M₀ t_320 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_319 h_t_318 htv_lt128 rfl rfl rfl)
  have h_t_321 : exactVal envT M₀ t_321 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_37 h_t_35 htv_lt128 rfl rfl rfl)
  have h_t_322 : exactVal envT M₀ t_322 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_321 htv_lt128 rfl) htv_lt128)
  have h_t_323 : exactVal envT M₀ t_323 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_322 h_t_321 htv_lt128 rfl rfl rfl)
  have h_t_324 : exactVal envT M₀ t_324 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_322 h_t_321 htv_lt128 rfl rfl rfl)
  have h_t_325 : exactVal envT M₀ t_325 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_324 htv_lt128 rfl) htv_lt128)
  have h_t_326 : exactVal envT M₀ t_326 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_325 h_t_324 htv_lt128 rfl rfl rfl)
  have h_t_327 : exactVal envT M₀ t_327 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_322 h_t_321 htv_lt128 rfl rfl rfl)
  have h_t_328 : exactVal envT M₀ t_328 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_327 htv_lt128 rfl) htv_lt128)
  have h_t_329 : exactVal envT M₀ t_329 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_328 h_t_327 htv_lt128 rfl rfl rfl)
  have h_t_330 : exactVal envT M₀ t_330 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_328 h_t_327 htv_lt128 rfl rfl rfl)
  have h_t_331 : exactVal envT M₀ t_331 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_330 htv_lt128 rfl) htv_lt128)
  have h_t_332 : exactVal envT M₀ t_332 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_331 h_t_330 htv_lt128 rfl rfl rfl)
  have h_t_333 : ∃ v, exactVal envT M₀ t_333 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot h_t_40 (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_311 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 18) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_311 htv_lt128 rfl) htv_lt128) h_t_311 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_312 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 30) h_t_313 h_t_312 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_314 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 22) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_314 htv_lt128 rfl) htv_lt128) h_t_314 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_315 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 24) h_t_316 h_t_315 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_317 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 16) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_317 htv_lt128 rfl) htv_lt128) h_t_317 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_318 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 28) h_t_319 h_t_318 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_320 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 20) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_320 htv_lt128 rfl) htv_lt128) h_t_320 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_321 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 27) h_t_322 h_t_321 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_323 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 19) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_323 htv_lt128 rfl) htv_lt128) h_t_323 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_324 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 31) h_t_325 h_t_324 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_326 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 23) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_326 htv_lt128 rfl) htv_lt128) h_t_326 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_327 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 25) h_t_328 h_t_327 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_329 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 17) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_329 htv_lt128 rfl) htv_lt128) h_t_329 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_330 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 29) h_t_331 h_t_330 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_332 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 21) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_332 htv_lt128 rfl) htv_lt128) h_t_332 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_35 h_t_37 h_t_40 h_t_311 h_t_312 h_t_313 h_t_314 h_t_315 h_t_316 h_t_317 h_t_318 h_t_319 h_t_320 h_t_321 h_t_322 h_t_323 h_t_324 h_t_325 h_t_326 h_t_327 h_t_328 h_t_329 h_t_330 h_t_331 h_t_332
  have h_t_334 : exactVal envT M₀ t_334 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_38 htv_lt128 rfl) htv_lt128)
  have h_t_335 : exactVal envT M₀ t_335 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_334 h_t_38 htv_lt128 rfl rfl rfl)
  have h_t_336 : exactVal envT M₀ t_336 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_334 h_t_38 htv_lt128 rfl rfl rfl)
  have h_t_337 : exactVal envT M₀ t_337 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_336 htv_lt128 rfl) htv_lt128)
  have h_t_338 : exactVal envT M₀ t_338 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_337 h_t_336 htv_lt128 rfl rfl rfl)
  have h_t_339 : exactVal envT M₀ t_339 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_334 h_t_38 htv_lt128 rfl rfl rfl)
  have h_t_340 : exactVal envT M₀ t_340 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_339 htv_lt128 rfl) htv_lt128)
  have h_t_341 : exactVal envT M₀ t_341 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_340 h_t_339 htv_lt128 rfl rfl rfl)
  have h_t_342 : exactVal envT M₀ t_342 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_340 h_t_339 htv_lt128 rfl rfl rfl)
  have h_t_343 : exactVal envT M₀ t_343 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_342 htv_lt128 rfl) htv_lt128)
  have h_t_344 : exactVal envT M₀ t_344 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_343 h_t_342 htv_lt128 rfl rfl rfl)
  have h_t_345 : exactVal envT M₀ t_345 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_334 h_t_38 htv_lt128 rfl rfl rfl)
  have h_t_346 : exactVal envT M₀ t_346 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_345 htv_lt128 rfl) htv_lt128)
  have h_t_347 : exactVal envT M₀ t_347 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_346 h_t_345 htv_lt128 rfl rfl rfl)
  have h_t_348 : exactVal envT M₀ t_348 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_346 h_t_345 htv_lt128 rfl rfl rfl)
  have h_t_349 : exactVal envT M₀ t_349 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_348 htv_lt128 rfl) htv_lt128)
  have h_t_350 : exactVal envT M₀ t_350 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_349 h_t_348 htv_lt128 rfl rfl rfl)
  have h_t_351 : exactVal envT M₀ t_351 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_346 h_t_345 htv_lt128 rfl rfl rfl)
  have h_t_352 : exactVal envT M₀ t_352 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_351 htv_lt128 rfl) htv_lt128)
  have h_t_353 : exactVal envT M₀ t_353 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_352 h_t_351 htv_lt128 rfl rfl rfl)
  have h_t_354 : exactVal envT M₀ t_354 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_352 h_t_351 htv_lt128 rfl rfl rfl)
  have h_t_355 : exactVal envT M₀ t_355 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_354 htv_lt128 rfl) htv_lt128)
  have h_t_356 : exactVal envT M₀ t_356 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_355 h_t_354 htv_lt128 rfl rfl rfl)
  have h_t_357 : ∃ v, exactVal envT M₀ t_357 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_39) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 10) h_t_334 h_t_38 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_335 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 2) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_335 htv_lt128 rfl) htv_lt128) h_t_335 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_336 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 14) h_t_337 h_t_336 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_338 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 6) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_338 htv_lt128 rfl) htv_lt128) h_t_338 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_339 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 8) h_t_340 h_t_339 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_341 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 0) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_341 htv_lt128 rfl) htv_lt128) h_t_341 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_342 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 12) h_t_343 h_t_342 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_344 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 4) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_344 htv_lt128 rfl) htv_lt128) h_t_344 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_345 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 11) h_t_346 h_t_345 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_347 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 3) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_347 htv_lt128 rfl) htv_lt128) h_t_347 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_348 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 15) h_t_349 h_t_348 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_350 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 7) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_350 htv_lt128 rfl) htv_lt128) h_t_350 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_351 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 9) h_t_352 h_t_351 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_353 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 1) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_353 htv_lt128 rfl) htv_lt128) h_t_353 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_354 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 13) h_t_355 h_t_354 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_356 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 5) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_356 htv_lt128 rfl) htv_lt128) h_t_356 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_38 h_t_334 h_t_335 h_t_336 h_t_337 h_t_338 h_t_339 h_t_340 h_t_341 h_t_342 h_t_343 h_t_344 h_t_345 h_t_346 h_t_347 h_t_348 h_t_349 h_t_350 h_t_351 h_t_352 h_t_353 h_t_354 h_t_355 h_t_356
  have h_t_358 : exactVal envT M₀ t_358 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_43 h_t_41 htv_lt128 rfl rfl rfl)
  have h_t_359 : exactVal envT M₀ t_359 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_358 htv_lt128 rfl) htv_lt128)
  have h_t_360 : exactVal envT M₀ t_360 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_359 h_t_358 htv_lt128 rfl rfl rfl)
  have h_t_361 : exactVal envT M₀ t_361 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_43 h_t_41 htv_lt128 rfl rfl rfl)
  have h_t_362 : exactVal envT M₀ t_362 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_361 htv_lt128 rfl) htv_lt128)
  have h_t_363 : exactVal envT M₀ t_363 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_362 h_t_361 htv_lt128 rfl rfl rfl)
  have h_t_364 : exactVal envT M₀ t_364 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_362 h_t_361 htv_lt128 rfl rfl rfl)
  have h_t_365 : exactVal envT M₀ t_365 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_364 htv_lt128 rfl) htv_lt128)
  have h_t_366 : exactVal envT M₀ t_366 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_365 h_t_364 htv_lt128 rfl rfl rfl)
  have h_t_367 : exactVal envT M₀ t_367 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_43 h_t_41 htv_lt128 rfl rfl rfl)
  have h_t_368 : exactVal envT M₀ t_368 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_367 htv_lt128 rfl) htv_lt128)
  have h_t_369 : exactVal envT M₀ t_369 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_368 h_t_367 htv_lt128 rfl rfl rfl)
  have h_t_370 : exactVal envT M₀ t_370 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_368 h_t_367 htv_lt128 rfl rfl rfl)
  have h_t_371 : exactVal envT M₀ t_371 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_370 htv_lt128 rfl) htv_lt128)
  have h_t_372 : exactVal envT M₀ t_372 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_371 h_t_370 htv_lt128 rfl rfl rfl)
  have h_t_373 : exactVal envT M₀ t_373 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_368 h_t_367 htv_lt128 rfl rfl rfl)
  have h_t_374 : exactVal envT M₀ t_374 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_373 htv_lt128 rfl) htv_lt128)
  have h_t_375 : exactVal envT M₀ t_375 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_374 h_t_373 htv_lt128 rfl rfl rfl)
  have h_t_376 : exactVal envT M₀ t_376 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_374 h_t_373 htv_lt128 rfl rfl rfl)
  have h_t_377 : exactVal envT M₀ t_377 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_376 htv_lt128 rfl) htv_lt128)
  have h_t_378 : exactVal envT M₀ t_378 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_377 h_t_376 htv_lt128 rfl rfl rfl)
  have h_t_379 : ∃ v, exactVal envT M₀ t_379 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot h_t_52 (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_358 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 18) h_t_359 h_t_358 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_360 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 26) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_360 htv_lt128 rfl) htv_lt128) h_t_360 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_361 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 20) h_t_362 h_t_361 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_363 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 28) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_363 htv_lt128 rfl) htv_lt128) h_t_363 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_364 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 16) h_t_365 h_t_364 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_366 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 24) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_366 htv_lt128 rfl) htv_lt128) h_t_366 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_367 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 23) h_t_368 h_t_367 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_369 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 31) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_369 htv_lt128 rfl) htv_lt128) h_t_369 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_370 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 19) h_t_371 h_t_370 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_372 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 27) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_372 htv_lt128 rfl) htv_lt128) h_t_372 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_373 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 21) h_t_374 h_t_373 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_375 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 29) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_375 htv_lt128 rfl) htv_lt128) h_t_375 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_376 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 17) h_t_377 h_t_376 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_378 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 25) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_378 htv_lt128 rfl) htv_lt128) h_t_378 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_41 h_t_43 h_t_52 h_t_358 h_t_359 h_t_360 h_t_361 h_t_362 h_t_363 h_t_364 h_t_365 h_t_366 h_t_367 h_t_368 h_t_369 h_t_370 h_t_371 h_t_372 h_t_373 h_t_374 h_t_375 h_t_376 h_t_377 h_t_378
  have h_t_380 : exactVal envT M₀ t_380 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_44 htv_lt128 rfl) htv_lt128)
  have h_t_381 : exactVal envT M₀ t_381 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_380 h_t_44 htv_lt128 rfl rfl rfl)
  have h_t_382 : exactVal envT M₀ t_382 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_380 h_t_44 htv_lt128 rfl rfl rfl)
  have h_t_383 : exactVal envT M₀ t_383 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_382 htv_lt128 rfl) htv_lt128)
  have h_t_384 : exactVal envT M₀ t_384 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_383 h_t_382 htv_lt128 rfl rfl rfl)
  have h_t_385 : exactVal envT M₀ t_385 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_380 h_t_44 htv_lt128 rfl rfl rfl)
  have h_t_386 : exactVal envT M₀ t_386 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_385 htv_lt128 rfl) htv_lt128)
  have h_t_387 : exactVal envT M₀ t_387 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_386 h_t_385 htv_lt128 rfl rfl rfl)
  have h_t_388 : exactVal envT M₀ t_388 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_386 h_t_385 htv_lt128 rfl rfl rfl)
  have h_t_389 : exactVal envT M₀ t_389 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_388 htv_lt128 rfl) htv_lt128)
  have h_t_390 : exactVal envT M₀ t_390 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_389 h_t_388 htv_lt128 rfl rfl rfl)
  have h_t_391 : exactVal envT M₀ t_391 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_380 h_t_44 htv_lt128 rfl rfl rfl)
  have h_t_392 : exactVal envT M₀ t_392 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_391 htv_lt128 rfl) htv_lt128)
  have h_t_393 : exactVal envT M₀ t_393 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_392 h_t_391 htv_lt128 rfl rfl rfl)
  have h_t_394 : exactVal envT M₀ t_394 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_392 h_t_391 htv_lt128 rfl rfl rfl)
  have h_t_395 : exactVal envT M₀ t_395 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_394 htv_lt128 rfl) htv_lt128)
  have h_t_396 : exactVal envT M₀ t_396 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_395 h_t_394 htv_lt128 rfl rfl rfl)
  have h_t_397 : exactVal envT M₀ t_397 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_392 h_t_391 htv_lt128 rfl rfl rfl)
  have h_t_398 : exactVal envT M₀ t_398 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_397 htv_lt128 rfl) htv_lt128)
  have h_t_399 : exactVal envT M₀ t_399 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_398 h_t_397 htv_lt128 rfl rfl rfl)
  have h_t_400 : exactVal envT M₀ t_400 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_398 h_t_397 htv_lt128 rfl rfl rfl)
  have h_t_401 : exactVal envT M₀ t_401 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_400 htv_lt128 rfl) htv_lt128)
  have h_t_402 : exactVal envT M₀ t_402 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_401 h_t_400 htv_lt128 rfl rfl rfl)
  have h_t_403 : ∃ v, exactVal envT M₀ t_403 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_45) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 6) h_t_380 h_t_44 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_381 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 14) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_381 htv_lt128 rfl) htv_lt128) h_t_381 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_382 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 2) h_t_383 h_t_382 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_384 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 10) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_384 htv_lt128 rfl) htv_lt128) h_t_384 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_385 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 4) h_t_386 h_t_385 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_387 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 12) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_387 htv_lt128 rfl) htv_lt128) h_t_387 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_388 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 0) h_t_389 h_t_388 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_390 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 8) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_390 htv_lt128 rfl) htv_lt128) h_t_390 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_391 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 7) h_t_392 h_t_391 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_393 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 15) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_393 htv_lt128 rfl) htv_lt128) h_t_393 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_394 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 3) h_t_395 h_t_394 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_396 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 11) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_396 htv_lt128 rfl) htv_lt128) h_t_396 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_397 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 5) h_t_398 h_t_397 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_399 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 13) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_399 htv_lt128 rfl) htv_lt128) h_t_399 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_400 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 1) h_t_401 h_t_400 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_402 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 9) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_402 htv_lt128 rfl) htv_lt128) h_t_402 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_44 h_t_380 h_t_381 h_t_382 h_t_383 h_t_384 h_t_385 h_t_386 h_t_387 h_t_388 h_t_389 h_t_390 h_t_391 h_t_392 h_t_393 h_t_394 h_t_395 h_t_396 h_t_397 h_t_398 h_t_399 h_t_400 h_t_401 h_t_402
  have h_t_404 : exactVal envT M₀ t_404 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_48 h_t_46 htv_lt128 rfl rfl rfl)
  have h_t_405 : exactVal envT M₀ t_405 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_48 h_t_46 htv_lt128 rfl rfl rfl)
  have h_t_406 : exactVal envT M₀ t_406 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_405 htv_lt128 rfl) htv_lt128)
  have h_t_407 : exactVal envT M₀ t_407 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_406 h_t_405 htv_lt128 rfl rfl rfl)
  have h_t_408 : exactVal envT M₀ t_408 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_48 h_t_46 htv_lt128 rfl rfl rfl)
  have h_t_409 : exactVal envT M₀ t_409 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_408 htv_lt128 rfl) htv_lt128)
  have h_t_410 : exactVal envT M₀ t_410 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_409 h_t_408 htv_lt128 rfl rfl rfl)
  have h_t_411 : exactVal envT M₀ t_411 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_409 h_t_408 htv_lt128 rfl rfl rfl)
  have h_t_412 : exactVal envT M₀ t_412 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_411 htv_lt128 rfl) htv_lt128)
  have h_t_413 : exactVal envT M₀ t_413 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_412 h_t_411 htv_lt128 rfl rfl rfl)
  have h_t_414 : exactVal envT M₀ t_414 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_48 h_t_46 htv_lt128 rfl rfl rfl)
  have h_t_415 : exactVal envT M₀ t_415 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_414 htv_lt128 rfl) htv_lt128)
  have h_t_416 : exactVal envT M₀ t_416 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_415 h_t_414 htv_lt128 rfl rfl rfl)
  have h_t_417 : exactVal envT M₀ t_417 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_415 h_t_414 htv_lt128 rfl rfl rfl)
  have h_t_418 : exactVal envT M₀ t_418 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_417 htv_lt128 rfl) htv_lt128)
  have h_t_419 : exactVal envT M₀ t_419 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_418 h_t_417 htv_lt128 rfl rfl rfl)
  have h_t_420 : exactVal envT M₀ t_420 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_415 h_t_414 htv_lt128 rfl rfl rfl)
  have h_t_421 : exactVal envT M₀ t_421 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_420 htv_lt128 rfl) htv_lt128)
  have h_t_422 : exactVal envT M₀ t_422 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_421 h_t_420 htv_lt128 rfl rfl rfl)
  have h_t_423 : exactVal envT M₀ t_423 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_421 h_t_420 htv_lt128 rfl rfl rfl)
  have h_t_424 : exactVal envT M₀ t_424 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_423 htv_lt128 rfl) htv_lt128)
  have h_t_425 : exactVal envT M₀ t_425 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_424 h_t_423 htv_lt128 rfl rfl rfl)
  have h_t_426 : ∃ v, exactVal envT M₀ t_426 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot h_t_51 (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_404 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 22) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_404 htv_lt128 rfl) htv_lt128) h_t_404 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_405 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 26) h_t_406 h_t_405 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_407 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 18) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_407 htv_lt128 rfl) htv_lt128) h_t_407 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_408 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 28) h_t_409 h_t_408 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_410 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 20) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_410 htv_lt128 rfl) htv_lt128) h_t_410 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_411 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 24) h_t_412 h_t_411 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_413 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 16) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_413 htv_lt128 rfl) htv_lt128) h_t_413 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_414 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 31) h_t_415 h_t_414 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_416 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 23) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_416 htv_lt128 rfl) htv_lt128) h_t_416 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_417 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 27) h_t_418 h_t_417 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_419 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 19) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_419 htv_lt128 rfl) htv_lt128) h_t_419 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_420 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 29) h_t_421 h_t_420 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_422 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 21) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_422 htv_lt128 rfl) htv_lt128) h_t_422 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_423 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 25) h_t_424 h_t_423 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_425 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 17) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_425 htv_lt128 rfl) htv_lt128) h_t_425 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_46 h_t_48 h_t_51 h_t_404 h_t_405 h_t_406 h_t_407 h_t_408 h_t_409 h_t_410 h_t_411 h_t_412 h_t_413 h_t_414 h_t_415 h_t_416 h_t_417 h_t_418 h_t_419 h_t_420 h_t_421 h_t_422 h_t_423 h_t_424 h_t_425
  have h_t_427 : exactVal envT M₀ t_427 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_49 htv_lt128 rfl) htv_lt128)
  have h_t_428 : exactVal envT M₀ t_428 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_427 h_t_49 htv_lt128 rfl rfl rfl)
  have h_t_429 : exactVal envT M₀ t_429 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_427 h_t_49 htv_lt128 rfl rfl rfl)
  have h_t_430 : exactVal envT M₀ t_430 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_429 htv_lt128 rfl) htv_lt128)
  have h_t_431 : exactVal envT M₀ t_431 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_430 h_t_429 htv_lt128 rfl rfl rfl)
  have h_t_432 : exactVal envT M₀ t_432 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_427 h_t_49 htv_lt128 rfl rfl rfl)
  have h_t_433 : exactVal envT M₀ t_433 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_432 htv_lt128 rfl) htv_lt128)
  have h_t_434 : exactVal envT M₀ t_434 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_433 h_t_432 htv_lt128 rfl rfl rfl)
  have h_t_435 : exactVal envT M₀ t_435 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_433 h_t_432 htv_lt128 rfl rfl rfl)
  have h_t_436 : exactVal envT M₀ t_436 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_435 htv_lt128 rfl) htv_lt128)
  have h_t_437 : exactVal envT M₀ t_437 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_436 h_t_435 htv_lt128 rfl rfl rfl)
  have h_t_438 : exactVal envT M₀ t_438 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_427 h_t_49 htv_lt128 rfl rfl rfl)
  have h_t_439 : exactVal envT M₀ t_439 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_438 htv_lt128 rfl) htv_lt128)
  have h_t_440 : exactVal envT M₀ t_440 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_439 h_t_438 htv_lt128 rfl rfl rfl)
  have h_t_441 : exactVal envT M₀ t_441 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_439 h_t_438 htv_lt128 rfl rfl rfl)
  have h_t_442 : exactVal envT M₀ t_442 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_441 htv_lt128 rfl) htv_lt128)
  have h_t_443 : exactVal envT M₀ t_443 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_442 h_t_441 htv_lt128 rfl rfl rfl)
  have h_t_444 : exactVal envT M₀ t_444 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_439 h_t_438 htv_lt128 rfl rfl rfl)
  have h_t_445 : exactVal envT M₀ t_445 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_444 htv_lt128 rfl) htv_lt128)
  have h_t_446 : exactVal envT M₀ t_446 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_445 h_t_444 htv_lt128 rfl rfl rfl)
  have h_t_447 : exactVal envT M₀ t_447 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_445 h_t_444 htv_lt128 rfl rfl rfl)
  have h_t_448 : exactVal envT M₀ t_448 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_447 htv_lt128 rfl) htv_lt128)
  have h_t_449 : exactVal envT M₀ t_449 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_448 h_t_447 htv_lt128 rfl rfl rfl)
  have h_t_450 : ∃ v, exactVal envT M₀ t_450 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_50) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 14) h_t_427 h_t_49 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_428 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 6) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_428 htv_lt128 rfl) htv_lt128) h_t_428 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_429 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 10) h_t_430 h_t_429 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_431 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 2) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_431 htv_lt128 rfl) htv_lt128) h_t_431 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_432 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 12) h_t_433 h_t_432 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_434 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 4) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_434 htv_lt128 rfl) htv_lt128) h_t_434 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_435 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 8) h_t_436 h_t_435 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_437 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 0) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_437 htv_lt128 rfl) htv_lt128) h_t_437 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_438 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 15) h_t_439 h_t_438 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_440 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 7) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_440 htv_lt128 rfl) htv_lt128) h_t_440 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_441 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 11) h_t_442 h_t_441 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_443 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 3) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_443 htv_lt128 rfl) htv_lt128) h_t_443 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_444 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 13) h_t_445 h_t_444 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_446 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 5) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_446 htv_lt128 rfl) htv_lt128) h_t_446 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_447 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 9) h_t_448 h_t_447 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_449 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 1) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_449 htv_lt128 rfl) htv_lt128) h_t_449 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_49 h_t_427 h_t_428 h_t_429 h_t_430 h_t_431 h_t_432 h_t_433 h_t_434 h_t_435 h_t_436 h_t_437 h_t_438 h_t_439 h_t_440 h_t_441 h_t_442 h_t_443 h_t_444 h_t_445 h_t_446 h_t_447 h_t_448 h_t_449
  have h_t_451 : exactVal envT M₀ t_451 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_56 h_t_54 htv_lt128 rfl rfl rfl)
  have h_t_452 : exactVal envT M₀ t_452 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_451 htv_lt128 rfl) htv_lt128)
  have h_t_453 : exactVal envT M₀ t_453 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_452 h_t_451 htv_lt128 rfl rfl rfl)
  have h_t_454 : exactVal envT M₀ t_454 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_452 h_t_451 htv_lt128 rfl rfl rfl)
  have h_t_455 : exactVal envT M₀ t_455 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_454 htv_lt128 rfl) htv_lt128)
  have h_t_456 : exactVal envT M₀ t_456 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_455 h_t_454 htv_lt128 rfl rfl rfl)
  have h_t_457 : exactVal envT M₀ t_457 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_452 h_t_451 htv_lt128 rfl rfl rfl)
  have h_t_458 : exactVal envT M₀ t_458 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_457 htv_lt128 rfl) htv_lt128)
  have h_t_459 : exactVal envT M₀ t_459 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_458 h_t_457 htv_lt128 rfl rfl rfl)
  have h_t_460 : exactVal envT M₀ t_460 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_458 h_t_457 htv_lt128 rfl rfl rfl)
  have h_t_461 : exactVal envT M₀ t_461 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_460 htv_lt128 rfl) htv_lt128)
  have h_t_462 : exactVal envT M₀ t_462 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_461 h_t_460 htv_lt128 rfl rfl rfl)
  have h_t_463 : ∃ v, exactVal envT M₀ t_463 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot h_t_101 (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_451 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 16) h_t_452 h_t_451 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_453 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 24) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_453 htv_lt128 rfl) htv_lt128) h_t_453 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_454 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 20) h_t_455 h_t_454 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_456 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 28) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_456 htv_lt128 rfl) htv_lt128) h_t_456 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_457 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 18) h_t_458 h_t_457 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_459 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 26) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_459 htv_lt128 rfl) htv_lt128) h_t_459 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_460 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 22) h_t_461 h_t_460 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_462 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 30) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_462 htv_lt128 rfl) htv_lt128) h_t_462 htv_lt128 rfl rfl rfl) rfl)))))))
  have h_t_464 : exactVal envT M₀ t_464 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_57 htv_lt128 rfl) htv_lt128)
  have h_t_465 : exactVal envT M₀ t_465 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_464 h_t_57 htv_lt128 rfl rfl rfl)
  have h_t_466 : exactVal envT M₀ t_466 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_464 h_t_57 htv_lt128 rfl rfl rfl)
  have h_t_467 : exactVal envT M₀ t_467 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_466 htv_lt128 rfl) htv_lt128)
  have h_t_468 : exactVal envT M₀ t_468 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_467 h_t_466 htv_lt128 rfl rfl rfl)
  have h_t_469 : exactVal envT M₀ t_469 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_464 h_t_57 htv_lt128 rfl rfl rfl)
  have h_t_470 : exactVal envT M₀ t_470 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_469 htv_lt128 rfl) htv_lt128)
  have h_t_471 : exactVal envT M₀ t_471 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_470 h_t_469 htv_lt128 rfl rfl rfl)
  have h_t_472 : exactVal envT M₀ t_472 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_470 h_t_469 htv_lt128 rfl rfl rfl)
  have h_t_473 : exactVal envT M₀ t_473 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_472 htv_lt128 rfl) htv_lt128)
  have h_t_474 : exactVal envT M₀ t_474 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_473 h_t_472 htv_lt128 rfl rfl rfl)
  have h_t_475 : exactVal envT M₀ t_475 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_464 h_t_57 htv_lt128 rfl rfl rfl)
  have h_t_476 : exactVal envT M₀ t_476 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_475 htv_lt128 rfl) htv_lt128)
  have h_t_477 : exactVal envT M₀ t_477 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_476 h_t_475 htv_lt128 rfl rfl rfl)
  have h_t_478 : exactVal envT M₀ t_478 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_476 h_t_475 htv_lt128 rfl rfl rfl)
  have h_t_479 : exactVal envT M₀ t_479 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_478 htv_lt128 rfl) htv_lt128)
  have h_t_480 : exactVal envT M₀ t_480 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_479 h_t_478 htv_lt128 rfl rfl rfl)
  have h_t_481 : exactVal envT M₀ t_481 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_476 h_t_475 htv_lt128 rfl rfl rfl)
  have h_t_482 : exactVal envT M₀ t_482 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_481 htv_lt128 rfl) htv_lt128)
  have h_t_483 : exactVal envT M₀ t_483 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_482 h_t_481 htv_lt128 rfl rfl rfl)
  have h_t_484 : exactVal envT M₀ t_484 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_482 h_t_481 htv_lt128 rfl rfl rfl)
  have h_t_485 : exactVal envT M₀ t_485 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_484 htv_lt128 rfl) htv_lt128)
  have h_t_486 : exactVal envT M₀ t_486 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_485 h_t_484 htv_lt128 rfl rfl rfl)
  have h_t_487 : ∃ v, exactVal envT M₀ t_487 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_58) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 1) h_t_464 h_t_57 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_465 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 9) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_465 htv_lt128 rfl) htv_lt128) h_t_465 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_466 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 5) h_t_467 h_t_466 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_468 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 13) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_468 htv_lt128 rfl) htv_lt128) h_t_468 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_469 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 3) h_t_470 h_t_469 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_471 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 11) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_471 htv_lt128 rfl) htv_lt128) h_t_471 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_472 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 7) h_t_473 h_t_472 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_474 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 15) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_474 htv_lt128 rfl) htv_lt128) h_t_474 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_475 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 0) h_t_476 h_t_475 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_477 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 8) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_477 htv_lt128 rfl) htv_lt128) h_t_477 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_478 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 4) h_t_479 h_t_478 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_480 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 12) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_480 htv_lt128 rfl) htv_lt128) h_t_480 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_481 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 2) h_t_482 h_t_481 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_483 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 10) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_483 htv_lt128 rfl) htv_lt128) h_t_483 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_484 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 6) h_t_485 h_t_484 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_486 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 14) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_486 htv_lt128 rfl) htv_lt128) h_t_486 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_54 h_t_56 h_t_101 h_t_451 h_t_452 h_t_453 h_t_454 h_t_455 h_t_456 h_t_457 h_t_458 h_t_459 h_t_460 h_t_461 h_t_462 h_t_57 h_t_464 h_t_465 h_t_466 h_t_467 h_t_468 h_t_469 h_t_470 h_t_471 h_t_472 h_t_473 h_t_474 h_t_475 h_t_476 h_t_477 h_t_478 h_t_479 h_t_480 h_t_481 h_t_482 h_t_483 h_t_484 h_t_485 h_t_486
  have h_t_488 : exactVal envT M₀ t_488 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_61 h_t_59 htv_lt128 rfl rfl rfl)
  have h_t_489 : exactVal envT M₀ t_489 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_61 h_t_59 htv_lt128 rfl rfl rfl)
  have h_t_490 : exactVal envT M₀ t_490 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_489 htv_lt128 rfl) htv_lt128)
  have h_t_491 : exactVal envT M₀ t_491 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_490 h_t_489 htv_lt128 rfl rfl rfl)
  have h_t_492 : exactVal envT M₀ t_492 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_61 h_t_59 htv_lt128 rfl rfl rfl)
  have h_t_493 : exactVal envT M₀ t_493 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_492 htv_lt128 rfl) htv_lt128)
  have h_t_494 : exactVal envT M₀ t_494 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_493 h_t_492 htv_lt128 rfl rfl rfl)
  have h_t_495 : exactVal envT M₀ t_495 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_493 h_t_492 htv_lt128 rfl rfl rfl)
  have h_t_496 : exactVal envT M₀ t_496 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_495 htv_lt128 rfl) htv_lt128)
  have h_t_497 : exactVal envT M₀ t_497 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_496 h_t_495 htv_lt128 rfl rfl rfl)
  have h_t_498 : exactVal envT M₀ t_498 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_61 h_t_59 htv_lt128 rfl rfl rfl)
  have h_t_499 : exactVal envT M₀ t_499 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_498 htv_lt128 rfl) htv_lt128)
  have h_t_500 : exactVal envT M₀ t_500 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_499 h_t_498 htv_lt128 rfl rfl rfl)
  have h_t_501 : exactVal envT M₀ t_501 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_499 h_t_498 htv_lt128 rfl rfl rfl)
  have h_t_502 : exactVal envT M₀ t_502 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_501 htv_lt128 rfl) htv_lt128)
  have h_t_503 : exactVal envT M₀ t_503 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_502 h_t_501 htv_lt128 rfl rfl rfl)
  have h_t_504 : exactVal envT M₀ t_504 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_499 h_t_498 htv_lt128 rfl rfl rfl)
  have h_t_505 : exactVal envT M₀ t_505 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_504 htv_lt128 rfl) htv_lt128)
  have h_t_506 : exactVal envT M₀ t_506 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_505 h_t_504 htv_lt128 rfl rfl rfl)
  have h_t_507 : exactVal envT M₀ t_507 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_505 h_t_504 htv_lt128 rfl rfl rfl)
  have h_t_508 : exactVal envT M₀ t_508 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_507 htv_lt128 rfl) htv_lt128)
  have h_t_509 : exactVal envT M₀ t_509 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_508 h_t_507 htv_lt128 rfl rfl rfl)
  have h_t_510 : ∃ v, exactVal envT M₀ t_510 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot h_t_64 (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_488 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 17) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_488 htv_lt128 rfl) htv_lt128) h_t_488 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_489 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 29) h_t_490 h_t_489 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_491 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 21) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_491 htv_lt128 rfl) htv_lt128) h_t_491 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_492 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 27) h_t_493 h_t_492 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_494 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 19) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_494 htv_lt128 rfl) htv_lt128) h_t_494 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_495 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 31) h_t_496 h_t_495 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_497 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 23) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_497 htv_lt128 rfl) htv_lt128) h_t_497 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_498 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 24) h_t_499 h_t_498 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_500 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 16) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_500 htv_lt128 rfl) htv_lt128) h_t_500 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_501 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 28) h_t_502 h_t_501 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_503 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 20) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_503 htv_lt128 rfl) htv_lt128) h_t_503 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_504 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 26) h_t_505 h_t_504 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_506 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 18) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_506 htv_lt128 rfl) htv_lt128) h_t_506 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_507 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 30) h_t_508 h_t_507 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_509 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 22) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_509 htv_lt128 rfl) htv_lt128) h_t_509 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_59 h_t_61 h_t_64 h_t_488 h_t_489 h_t_490 h_t_491 h_t_492 h_t_493 h_t_494 h_t_495 h_t_496 h_t_497 h_t_498 h_t_499 h_t_500 h_t_501 h_t_502 h_t_503 h_t_504 h_t_505 h_t_506 h_t_507 h_t_508 h_t_509
  have h_t_511 : exactVal envT M₀ t_511 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_62 htv_lt128 rfl) htv_lt128)
  have h_t_512 : exactVal envT M₀ t_512 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_511 h_t_62 htv_lt128 rfl rfl rfl)
  have h_t_513 : exactVal envT M₀ t_513 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_511 h_t_62 htv_lt128 rfl rfl rfl)
  have h_t_514 : exactVal envT M₀ t_514 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_513 htv_lt128 rfl) htv_lt128)
  have h_t_515 : exactVal envT M₀ t_515 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_514 h_t_513 htv_lt128 rfl rfl rfl)
  have h_t_516 : exactVal envT M₀ t_516 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_511 h_t_62 htv_lt128 rfl rfl rfl)
  have h_t_517 : exactVal envT M₀ t_517 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_516 htv_lt128 rfl) htv_lt128)
  have h_t_518 : exactVal envT M₀ t_518 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_517 h_t_516 htv_lt128 rfl rfl rfl)
  have h_t_519 : exactVal envT M₀ t_519 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_517 h_t_516 htv_lt128 rfl rfl rfl)
  have h_t_520 : exactVal envT M₀ t_520 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_519 htv_lt128 rfl) htv_lt128)
  have h_t_521 : exactVal envT M₀ t_521 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_520 h_t_519 htv_lt128 rfl rfl rfl)
  have h_t_522 : exactVal envT M₀ t_522 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_511 h_t_62 htv_lt128 rfl rfl rfl)
  have h_t_523 : exactVal envT M₀ t_523 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_522 htv_lt128 rfl) htv_lt128)
  have h_t_524 : exactVal envT M₀ t_524 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_523 h_t_522 htv_lt128 rfl rfl rfl)
  have h_t_525 : exactVal envT M₀ t_525 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_523 h_t_522 htv_lt128 rfl rfl rfl)
  have h_t_526 : exactVal envT M₀ t_526 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_525 htv_lt128 rfl) htv_lt128)
  have h_t_527 : exactVal envT M₀ t_527 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_526 h_t_525 htv_lt128 rfl rfl rfl)
  have h_t_528 : exactVal envT M₀ t_528 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_523 h_t_522 htv_lt128 rfl rfl rfl)
  have h_t_529 : exactVal envT M₀ t_529 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_528 htv_lt128 rfl) htv_lt128)
  have h_t_530 : exactVal envT M₀ t_530 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_529 h_t_528 htv_lt128 rfl rfl rfl)
  have h_t_531 : exactVal envT M₀ t_531 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_529 h_t_528 htv_lt128 rfl rfl rfl)
  have h_t_532 : exactVal envT M₀ t_532 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_531 htv_lt128 rfl) htv_lt128)
  have h_t_533 : exactVal envT M₀ t_533 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_532 h_t_531 htv_lt128 rfl rfl rfl)
  have h_t_534 : ∃ v, exactVal envT M₀ t_534 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_63) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 9) h_t_511 h_t_62 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_512 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 1) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_512 htv_lt128 rfl) htv_lt128) h_t_512 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_513 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 13) h_t_514 h_t_513 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_515 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 5) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_515 htv_lt128 rfl) htv_lt128) h_t_515 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_516 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 11) h_t_517 h_t_516 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_518 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 3) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_518 htv_lt128 rfl) htv_lt128) h_t_518 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_519 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 15) h_t_520 h_t_519 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_521 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 7) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_521 htv_lt128 rfl) htv_lt128) h_t_521 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_522 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 8) h_t_523 h_t_522 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_524 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 0) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_524 htv_lt128 rfl) htv_lt128) h_t_524 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_525 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 12) h_t_526 h_t_525 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_527 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 4) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_527 htv_lt128 rfl) htv_lt128) h_t_527 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_528 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 10) h_t_529 h_t_528 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_530 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 2) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_530 htv_lt128 rfl) htv_lt128) h_t_530 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_531 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 14) h_t_532 h_t_531 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_533 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 6) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_533 htv_lt128 rfl) htv_lt128) h_t_533 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_62 h_t_511 h_t_512 h_t_513 h_t_514 h_t_515 h_t_516 h_t_517 h_t_518 h_t_519 h_t_520 h_t_521 h_t_522 h_t_523 h_t_524 h_t_525 h_t_526 h_t_527 h_t_528 h_t_529 h_t_530 h_t_531 h_t_532 h_t_533
  have h_t_535 : exactVal envT M₀ t_535 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_67 h_t_65 htv_lt128 rfl rfl rfl)
  have h_t_536 : exactVal envT M₀ t_536 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_535 htv_lt128 rfl) htv_lt128)
  have h_t_537 : exactVal envT M₀ t_537 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_536 h_t_535 htv_lt128 rfl rfl rfl)
  have h_t_538 : exactVal envT M₀ t_538 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_67 h_t_65 htv_lt128 rfl rfl rfl)
  have h_t_539 : exactVal envT M₀ t_539 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_538 htv_lt128 rfl) htv_lt128)
  have h_t_540 : exactVal envT M₀ t_540 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_539 h_t_538 htv_lt128 rfl rfl rfl)
  have h_t_541 : exactVal envT M₀ t_541 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_539 h_t_538 htv_lt128 rfl rfl rfl)
  have h_t_542 : exactVal envT M₀ t_542 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_541 htv_lt128 rfl) htv_lt128)
  have h_t_543 : exactVal envT M₀ t_543 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_542 h_t_541 htv_lt128 rfl rfl rfl)
  have h_t_544 : exactVal envT M₀ t_544 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_67 h_t_65 htv_lt128 rfl rfl rfl)
  have h_t_545 : exactVal envT M₀ t_545 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_544 htv_lt128 rfl) htv_lt128)
  have h_t_546 : exactVal envT M₀ t_546 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_545 h_t_544 htv_lt128 rfl rfl rfl)
  have h_t_547 : exactVal envT M₀ t_547 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_545 h_t_544 htv_lt128 rfl rfl rfl)
  have h_t_548 : exactVal envT M₀ t_548 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_547 htv_lt128 rfl) htv_lt128)
  have h_t_549 : exactVal envT M₀ t_549 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_548 h_t_547 htv_lt128 rfl rfl rfl)
  have h_t_550 : exactVal envT M₀ t_550 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_545 h_t_544 htv_lt128 rfl rfl rfl)
  have h_t_551 : exactVal envT M₀ t_551 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_550 htv_lt128 rfl) htv_lt128)
  have h_t_552 : exactVal envT M₀ t_552 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_551 h_t_550 htv_lt128 rfl rfl rfl)
  have h_t_553 : exactVal envT M₀ t_553 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_551 h_t_550 htv_lt128 rfl rfl rfl)
  have h_t_554 : exactVal envT M₀ t_554 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_553 htv_lt128 rfl) htv_lt128)
  have h_t_555 : exactVal envT M₀ t_555 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_554 h_t_553 htv_lt128 rfl rfl rfl)
  have h_t_556 : ∃ v, exactVal envT M₀ t_556 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot h_t_76 (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_535 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 17) h_t_536 h_t_535 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_537 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 25) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_537 htv_lt128 rfl) htv_lt128) h_t_537 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_538 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 23) h_t_539 h_t_538 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_540 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 31) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_540 htv_lt128 rfl) htv_lt128) h_t_540 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_541 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 19) h_t_542 h_t_541 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_543 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 27) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_543 htv_lt128 rfl) htv_lt128) h_t_543 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_544 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 20) h_t_545 h_t_544 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_546 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 28) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_546 htv_lt128 rfl) htv_lt128) h_t_546 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_547 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 16) h_t_548 h_t_547 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_549 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 24) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_549 htv_lt128 rfl) htv_lt128) h_t_549 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_550 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 22) h_t_551 h_t_550 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_552 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 30) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_552 htv_lt128 rfl) htv_lt128) h_t_552 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_553 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 18) h_t_554 h_t_553 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_555 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 26) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_555 htv_lt128 rfl) htv_lt128) h_t_555 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_65 h_t_67 h_t_76 h_t_535 h_t_536 h_t_537 h_t_538 h_t_539 h_t_540 h_t_541 h_t_542 h_t_543 h_t_544 h_t_545 h_t_546 h_t_547 h_t_548 h_t_549 h_t_550 h_t_551 h_t_552 h_t_553 h_t_554 h_t_555
  have h_t_557 : exactVal envT M₀ t_557 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_68 htv_lt128 rfl) htv_lt128)
  have h_t_558 : exactVal envT M₀ t_558 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_557 h_t_68 htv_lt128 rfl rfl rfl)
  have h_t_559 : exactVal envT M₀ t_559 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_557 h_t_68 htv_lt128 rfl rfl rfl)
  have h_t_560 : exactVal envT M₀ t_560 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_559 htv_lt128 rfl) htv_lt128)
  have h_t_561 : exactVal envT M₀ t_561 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_560 h_t_559 htv_lt128 rfl rfl rfl)
  have h_t_562 : exactVal envT M₀ t_562 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_557 h_t_68 htv_lt128 rfl rfl rfl)
  have h_t_563 : exactVal envT M₀ t_563 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_562 htv_lt128 rfl) htv_lt128)
  have h_t_564 : exactVal envT M₀ t_564 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_563 h_t_562 htv_lt128 rfl rfl rfl)
  have h_t_565 : exactVal envT M₀ t_565 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_563 h_t_562 htv_lt128 rfl rfl rfl)
  have h_t_566 : exactVal envT M₀ t_566 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_565 htv_lt128 rfl) htv_lt128)
  have h_t_567 : exactVal envT M₀ t_567 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_566 h_t_565 htv_lt128 rfl rfl rfl)
  have h_t_568 : exactVal envT M₀ t_568 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_557 h_t_68 htv_lt128 rfl rfl rfl)
  have h_t_569 : exactVal envT M₀ t_569 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_568 htv_lt128 rfl) htv_lt128)
  have h_t_570 : exactVal envT M₀ t_570 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_569 h_t_568 htv_lt128 rfl rfl rfl)
  have h_t_571 : exactVal envT M₀ t_571 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_569 h_t_568 htv_lt128 rfl rfl rfl)
  have h_t_572 : exactVal envT M₀ t_572 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_571 htv_lt128 rfl) htv_lt128)
  have h_t_573 : exactVal envT M₀ t_573 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_572 h_t_571 htv_lt128 rfl rfl rfl)
  have h_t_574 : exactVal envT M₀ t_574 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_569 h_t_568 htv_lt128 rfl rfl rfl)
  have h_t_575 : exactVal envT M₀ t_575 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_574 htv_lt128 rfl) htv_lt128)
  have h_t_576 : exactVal envT M₀ t_576 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_575 h_t_574 htv_lt128 rfl rfl rfl)
  have h_t_577 : exactVal envT M₀ t_577 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_575 h_t_574 htv_lt128 rfl rfl rfl)
  have h_t_578 : exactVal envT M₀ t_578 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_577 htv_lt128 rfl) htv_lt128)
  have h_t_579 : exactVal envT M₀ t_579 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_578 h_t_577 htv_lt128 rfl rfl rfl)
  have h_t_580 : ∃ v, exactVal envT M₀ t_580 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_69) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 5) h_t_557 h_t_68 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_558 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 13) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_558 htv_lt128 rfl) htv_lt128) h_t_558 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_559 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 1) h_t_560 h_t_559 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_561 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 9) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_561 htv_lt128 rfl) htv_lt128) h_t_561 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_562 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 7) h_t_563 h_t_562 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_564 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 15) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_564 htv_lt128 rfl) htv_lt128) h_t_564 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_565 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 3) h_t_566 h_t_565 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_567 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 11) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_567 htv_lt128 rfl) htv_lt128) h_t_567 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_568 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 4) h_t_569 h_t_568 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_570 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 12) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_570 htv_lt128 rfl) htv_lt128) h_t_570 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_571 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 0) h_t_572 h_t_571 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_573 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 8) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_573 htv_lt128 rfl) htv_lt128) h_t_573 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_574 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 6) h_t_575 h_t_574 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_576 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 14) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_576 htv_lt128 rfl) htv_lt128) h_t_576 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_577 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 2) h_t_578 h_t_577 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_579 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 10) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_579 htv_lt128 rfl) htv_lt128) h_t_579 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_68 h_t_557 h_t_558 h_t_559 h_t_560 h_t_561 h_t_562 h_t_563 h_t_564 h_t_565 h_t_566 h_t_567 h_t_568 h_t_569 h_t_570 h_t_571 h_t_572 h_t_573 h_t_574 h_t_575 h_t_576 h_t_577 h_t_578 h_t_579
  have h_t_581 : exactVal envT M₀ t_581 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_72 h_t_70 htv_lt128 rfl rfl rfl)
  have h_t_582 : exactVal envT M₀ t_582 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_72 h_t_70 htv_lt128 rfl rfl rfl)
  have h_t_583 : exactVal envT M₀ t_583 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_582 htv_lt128 rfl) htv_lt128)
  have h_t_584 : exactVal envT M₀ t_584 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_583 h_t_582 htv_lt128 rfl rfl rfl)
  have h_t_585 : exactVal envT M₀ t_585 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_72 h_t_70 htv_lt128 rfl rfl rfl)
  have h_t_586 : exactVal envT M₀ t_586 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_585 htv_lt128 rfl) htv_lt128)
  have h_t_587 : exactVal envT M₀ t_587 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_586 h_t_585 htv_lt128 rfl rfl rfl)
  have h_t_588 : exactVal envT M₀ t_588 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_586 h_t_585 htv_lt128 rfl rfl rfl)
  have h_t_589 : exactVal envT M₀ t_589 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_588 htv_lt128 rfl) htv_lt128)
  have h_t_590 : exactVal envT M₀ t_590 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_589 h_t_588 htv_lt128 rfl rfl rfl)
  have h_t_591 : exactVal envT M₀ t_591 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_72 h_t_70 htv_lt128 rfl rfl rfl)
  have h_t_592 : exactVal envT M₀ t_592 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_591 htv_lt128 rfl) htv_lt128)
  have h_t_593 : exactVal envT M₀ t_593 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_592 h_t_591 htv_lt128 rfl rfl rfl)
  have h_t_594 : exactVal envT M₀ t_594 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_592 h_t_591 htv_lt128 rfl rfl rfl)
  have h_t_595 : exactVal envT M₀ t_595 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_594 htv_lt128 rfl) htv_lt128)
  have h_t_596 : exactVal envT M₀ t_596 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_595 h_t_594 htv_lt128 rfl rfl rfl)
  have h_t_597 : exactVal envT M₀ t_597 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_592 h_t_591 htv_lt128 rfl rfl rfl)
  have h_t_598 : exactVal envT M₀ t_598 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_597 htv_lt128 rfl) htv_lt128)
  have h_t_599 : exactVal envT M₀ t_599 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_598 h_t_597 htv_lt128 rfl rfl rfl)
  have h_t_600 : exactVal envT M₀ t_600 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_598 h_t_597 htv_lt128 rfl rfl rfl)
  have h_t_601 : exactVal envT M₀ t_601 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_600 htv_lt128 rfl) htv_lt128)
  have h_t_602 : exactVal envT M₀ t_602 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_601 h_t_600 htv_lt128 rfl rfl rfl)
  have h_t_603 : ∃ v, exactVal envT M₀ t_603 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot h_t_75 (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_581 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 21) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_581 htv_lt128 rfl) htv_lt128) h_t_581 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_582 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 25) h_t_583 h_t_582 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_584 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 17) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_584 htv_lt128 rfl) htv_lt128) h_t_584 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_585 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 31) h_t_586 h_t_585 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_587 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 23) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_587 htv_lt128 rfl) htv_lt128) h_t_587 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_588 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 27) h_t_589 h_t_588 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_590 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 19) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_590 htv_lt128 rfl) htv_lt128) h_t_590 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_591 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 28) h_t_592 h_t_591 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_593 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 20) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_593 htv_lt128 rfl) htv_lt128) h_t_593 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_594 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 24) h_t_595 h_t_594 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_596 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 16) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_596 htv_lt128 rfl) htv_lt128) h_t_596 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_597 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 30) h_t_598 h_t_597 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_599 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 22) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_599 htv_lt128 rfl) htv_lt128) h_t_599 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_600 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 26) h_t_601 h_t_600 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_602 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 18) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_602 htv_lt128 rfl) htv_lt128) h_t_602 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_70 h_t_72 h_t_75 h_t_581 h_t_582 h_t_583 h_t_584 h_t_585 h_t_586 h_t_587 h_t_588 h_t_589 h_t_590 h_t_591 h_t_592 h_t_593 h_t_594 h_t_595 h_t_596 h_t_597 h_t_598 h_t_599 h_t_600 h_t_601 h_t_602
  have h_t_604 : exactVal envT M₀ t_604 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_73 htv_lt128 rfl) htv_lt128)
  have h_t_605 : exactVal envT M₀ t_605 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_604 h_t_73 htv_lt128 rfl rfl rfl)
  have h_t_606 : exactVal envT M₀ t_606 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_604 h_t_73 htv_lt128 rfl rfl rfl)
  have h_t_607 : exactVal envT M₀ t_607 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_606 htv_lt128 rfl) htv_lt128)
  have h_t_608 : exactVal envT M₀ t_608 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_607 h_t_606 htv_lt128 rfl rfl rfl)
  have h_t_609 : exactVal envT M₀ t_609 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_604 h_t_73 htv_lt128 rfl rfl rfl)
  have h_t_610 : exactVal envT M₀ t_610 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_609 htv_lt128 rfl) htv_lt128)
  have h_t_611 : exactVal envT M₀ t_611 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_610 h_t_609 htv_lt128 rfl rfl rfl)
  have h_t_612 : exactVal envT M₀ t_612 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_610 h_t_609 htv_lt128 rfl rfl rfl)
  have h_t_613 : exactVal envT M₀ t_613 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_612 htv_lt128 rfl) htv_lt128)
  have h_t_614 : exactVal envT M₀ t_614 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_613 h_t_612 htv_lt128 rfl rfl rfl)
  have h_t_615 : exactVal envT M₀ t_615 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_604 h_t_73 htv_lt128 rfl rfl rfl)
  have h_t_616 : exactVal envT M₀ t_616 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_615 htv_lt128 rfl) htv_lt128)
  have h_t_617 : exactVal envT M₀ t_617 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_616 h_t_615 htv_lt128 rfl rfl rfl)
  have h_t_618 : exactVal envT M₀ t_618 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_616 h_t_615 htv_lt128 rfl rfl rfl)
  have h_t_619 : exactVal envT M₀ t_619 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_618 htv_lt128 rfl) htv_lt128)
  have h_t_620 : exactVal envT M₀ t_620 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_619 h_t_618 htv_lt128 rfl rfl rfl)
  have h_t_621 : exactVal envT M₀ t_621 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_616 h_t_615 htv_lt128 rfl rfl rfl)
  have h_t_622 : exactVal envT M₀ t_622 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_621 htv_lt128 rfl) htv_lt128)
  have h_t_623 : exactVal envT M₀ t_623 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_622 h_t_621 htv_lt128 rfl rfl rfl)
  have h_t_624 : exactVal envT M₀ t_624 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_622 h_t_621 htv_lt128 rfl rfl rfl)
  have h_t_625 : exactVal envT M₀ t_625 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_624 htv_lt128 rfl) htv_lt128)
  have h_t_626 : exactVal envT M₀ t_626 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_625 h_t_624 htv_lt128 rfl rfl rfl)
  have h_t_627 : ∃ v, exactVal envT M₀ t_627 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_74) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 13) h_t_604 h_t_73 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_605 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 5) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_605 htv_lt128 rfl) htv_lt128) h_t_605 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_606 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 9) h_t_607 h_t_606 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_608 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 1) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_608 htv_lt128 rfl) htv_lt128) h_t_608 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_609 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 15) h_t_610 h_t_609 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_611 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 7) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_611 htv_lt128 rfl) htv_lt128) h_t_611 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_612 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 11) h_t_613 h_t_612 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_614 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 3) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_614 htv_lt128 rfl) htv_lt128) h_t_614 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_615 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 12) h_t_616 h_t_615 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_617 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 4) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_617 htv_lt128 rfl) htv_lt128) h_t_617 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_618 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 8) h_t_619 h_t_618 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_620 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 0) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_620 htv_lt128 rfl) htv_lt128) h_t_620 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_621 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 14) h_t_622 h_t_621 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_623 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 6) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_623 htv_lt128 rfl) htv_lt128) h_t_623 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_624 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 10) h_t_625 h_t_624 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_626 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 2) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_626 htv_lt128 rfl) htv_lt128) h_t_626 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_73 h_t_604 h_t_605 h_t_606 h_t_607 h_t_608 h_t_609 h_t_610 h_t_611 h_t_612 h_t_613 h_t_614 h_t_615 h_t_616 h_t_617 h_t_618 h_t_619 h_t_620 h_t_621 h_t_622 h_t_623 h_t_624 h_t_625 h_t_626
  have h_t_628 : exactVal envT M₀ t_628 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_79 h_t_77 htv_lt128 rfl rfl rfl)
  have h_t_629 : exactVal envT M₀ t_629 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_628 htv_lt128 rfl) htv_lt128)
  have h_t_630 : exactVal envT M₀ t_630 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_629 h_t_628 htv_lt128 rfl rfl rfl)
  have h_t_631 : exactVal envT M₀ t_631 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_629 h_t_628 htv_lt128 rfl rfl rfl)
  have h_t_632 : exactVal envT M₀ t_632 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_631 htv_lt128 rfl) htv_lt128)
  have h_t_633 : exactVal envT M₀ t_633 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_632 h_t_631 htv_lt128 rfl rfl rfl)
  have h_t_634 : exactVal envT M₀ t_634 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_79 h_t_77 htv_lt128 rfl rfl rfl)
  have h_t_635 : exactVal envT M₀ t_635 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_634 htv_lt128 rfl) htv_lt128)
  have h_t_636 : exactVal envT M₀ t_636 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_635 h_t_634 htv_lt128 rfl rfl rfl)
  have h_t_637 : exactVal envT M₀ t_637 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_635 h_t_634 htv_lt128 rfl rfl rfl)
  have h_t_638 : exactVal envT M₀ t_638 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_637 htv_lt128 rfl) htv_lt128)
  have h_t_639 : exactVal envT M₀ t_639 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_638 h_t_637 htv_lt128 rfl rfl rfl)
  have h_t_640 : exactVal envT M₀ t_640 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_635 h_t_634 htv_lt128 rfl rfl rfl)
  have h_t_641 : exactVal envT M₀ t_641 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_640 htv_lt128 rfl) htv_lt128)
  have h_t_642 : exactVal envT M₀ t_642 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_641 h_t_640 htv_lt128 rfl rfl rfl)
  have h_t_643 : exactVal envT M₀ t_643 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_641 h_t_640 htv_lt128 rfl rfl rfl)
  have h_t_644 : exactVal envT M₀ t_644 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_643 htv_lt128 rfl) htv_lt128)
  have h_t_645 : exactVal envT M₀ t_645 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_644 h_t_643 htv_lt128 rfl rfl rfl)
  have h_t_646 : ∃ v, exactVal envT M₀ t_646 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot h_t_100 (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_628 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 17) h_t_629 h_t_628 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_630 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 25) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_630 htv_lt128 rfl) htv_lt128) h_t_630 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_631 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 21) h_t_632 h_t_631 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_633 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 29) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_633 htv_lt128 rfl) htv_lt128) h_t_633 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_634 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 18) h_t_635 h_t_634 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_636 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 26) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_636 htv_lt128 rfl) htv_lt128) h_t_636 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_637 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 22) h_t_638 h_t_637 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_639 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 30) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_639 htv_lt128 rfl) htv_lt128) h_t_639 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_640 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 16) h_t_641 h_t_640 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_642 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 24) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_642 htv_lt128 rfl) htv_lt128) h_t_642 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_643 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 20) h_t_644 h_t_643 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_645 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 28) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_645 htv_lt128 rfl) htv_lt128) h_t_645 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_77 h_t_79 h_t_100 h_t_628 h_t_629 h_t_630 h_t_631 h_t_632 h_t_633 h_t_634 h_t_635 h_t_636 h_t_637 h_t_638 h_t_639 h_t_640 h_t_641 h_t_642 h_t_643 h_t_644 h_t_645
  have h_t_647 : exactVal envT M₀ t_647 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_80 htv_lt128 rfl) htv_lt128)
  have h_t_648 : exactVal envT M₀ t_648 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_647 h_t_80 htv_lt128 rfl rfl rfl)
  have h_t_649 : exactVal envT M₀ t_649 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_647 h_t_80 htv_lt128 rfl rfl rfl)
  have h_t_650 : exactVal envT M₀ t_650 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_649 htv_lt128 rfl) htv_lt128)
  have h_t_651 : exactVal envT M₀ t_651 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_650 h_t_649 htv_lt128 rfl rfl rfl)
  have h_t_652 : exactVal envT M₀ t_652 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_647 h_t_80 htv_lt128 rfl rfl rfl)
  have h_t_653 : exactVal envT M₀ t_653 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_652 htv_lt128 rfl) htv_lt128)
  have h_t_654 : exactVal envT M₀ t_654 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_653 h_t_652 htv_lt128 rfl rfl rfl)
  have h_t_655 : exactVal envT M₀ t_655 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_653 h_t_652 htv_lt128 rfl rfl rfl)
  have h_t_656 : exactVal envT M₀ t_656 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_655 htv_lt128 rfl) htv_lt128)
  have h_t_657 : exactVal envT M₀ t_657 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_656 h_t_655 htv_lt128 rfl rfl rfl)
  have h_t_658 : exactVal envT M₀ t_658 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_647 h_t_80 htv_lt128 rfl rfl rfl)
  have h_t_659 : exactVal envT M₀ t_659 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_658 htv_lt128 rfl) htv_lt128)
  have h_t_660 : exactVal envT M₀ t_660 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_659 h_t_658 htv_lt128 rfl rfl rfl)
  have h_t_661 : exactVal envT M₀ t_661 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_659 h_t_658 htv_lt128 rfl rfl rfl)
  have h_t_662 : exactVal envT M₀ t_662 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_661 htv_lt128 rfl) htv_lt128)
  have h_t_663 : exactVal envT M₀ t_663 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_662 h_t_661 htv_lt128 rfl rfl rfl)
  have h_t_664 : exactVal envT M₀ t_664 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_659 h_t_658 htv_lt128 rfl rfl rfl)
  have h_t_665 : exactVal envT M₀ t_665 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_664 htv_lt128 rfl) htv_lt128)
  have h_t_666 : exactVal envT M₀ t_666 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_665 h_t_664 htv_lt128 rfl rfl rfl)
  have h_t_667 : exactVal envT M₀ t_667 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_665 h_t_664 htv_lt128 rfl rfl rfl)
  have h_t_668 : exactVal envT M₀ t_668 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_667 htv_lt128 rfl) htv_lt128)
  have h_t_669 : exactVal envT M₀ t_669 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_668 h_t_667 htv_lt128 rfl rfl rfl)
  have h_t_670 : ∃ v, exactVal envT M₀ t_670 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_81) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 3) h_t_647 h_t_80 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_648 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 11) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_648 htv_lt128 rfl) htv_lt128) h_t_648 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_649 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 7) h_t_650 h_t_649 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_651 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 15) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_651 htv_lt128 rfl) htv_lt128) h_t_651 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_652 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 1) h_t_653 h_t_652 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_654 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 9) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_654 htv_lt128 rfl) htv_lt128) h_t_654 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_655 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 5) h_t_656 h_t_655 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_657 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 13) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_657 htv_lt128 rfl) htv_lt128) h_t_657 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_658 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 2) h_t_659 h_t_658 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_660 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 10) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_660 htv_lt128 rfl) htv_lt128) h_t_660 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_661 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 6) h_t_662 h_t_661 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_663 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 14) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_663 htv_lt128 rfl) htv_lt128) h_t_663 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_664 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 0) h_t_665 h_t_664 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_666 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 8) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_666 htv_lt128 rfl) htv_lt128) h_t_666 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_667 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 4) h_t_668 h_t_667 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_669 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 12) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_669 htv_lt128 rfl) htv_lt128) h_t_669 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_80 h_t_647 h_t_648 h_t_649 h_t_650 h_t_651 h_t_652 h_t_653 h_t_654 h_t_655 h_t_656 h_t_657 h_t_658 h_t_659 h_t_660 h_t_661 h_t_662 h_t_663 h_t_664 h_t_665 h_t_666 h_t_667 h_t_668 h_t_669
  have h_t_671 : exactVal envT M₀ t_671 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_84 h_t_82 htv_lt128 rfl rfl rfl)
  have h_t_672 : exactVal envT M₀ t_672 = some (.int ((tv ^^^ 15 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 15) h_t_84 h_t_82 htv_lt128 rfl rfl rfl)
  have h_t_673 : exactVal envT M₀ t_673 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_672 htv_lt128 rfl) htv_lt128)
  have h_t_674 : exactVal envT M₀ t_674 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_673 h_t_672 htv_lt128 rfl rfl rfl)
  have h_t_675 : exactVal envT M₀ t_675 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_84 h_t_82 htv_lt128 rfl rfl rfl)
  have h_t_676 : exactVal envT M₀ t_676 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_675 htv_lt128 rfl) htv_lt128)
  have h_t_677 : exactVal envT M₀ t_677 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_676 h_t_675 htv_lt128 rfl rfl rfl)
  have h_t_678 : exactVal envT M₀ t_678 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_676 h_t_675 htv_lt128 rfl rfl rfl)
  have h_t_679 : exactVal envT M₀ t_679 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_678 htv_lt128 rfl) htv_lt128)
  have h_t_680 : exactVal envT M₀ t_680 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_679 h_t_678 htv_lt128 rfl rfl rfl)
  have h_t_681 : exactVal envT M₀ t_681 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_84 h_t_82 htv_lt128 rfl rfl rfl)
  have h_t_682 : exactVal envT M₀ t_682 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_681 htv_lt128 rfl) htv_lt128)
  have h_t_683 : exactVal envT M₀ t_683 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_682 h_t_681 htv_lt128 rfl rfl rfl)
  have h_t_684 : exactVal envT M₀ t_684 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_682 h_t_681 htv_lt128 rfl rfl rfl)
  have h_t_685 : exactVal envT M₀ t_685 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_684 htv_lt128 rfl) htv_lt128)
  have h_t_686 : exactVal envT M₀ t_686 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_685 h_t_684 htv_lt128 rfl rfl rfl)
  have h_t_687 : exactVal envT M₀ t_687 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_682 h_t_681 htv_lt128 rfl rfl rfl)
  have h_t_688 : exactVal envT M₀ t_688 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_687 htv_lt128 rfl) htv_lt128)
  have h_t_689 : exactVal envT M₀ t_689 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_688 h_t_687 htv_lt128 rfl rfl rfl)
  have h_t_690 : exactVal envT M₀ t_690 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_688 h_t_687 htv_lt128 rfl rfl rfl)
  have h_t_691 : exactVal envT M₀ t_691 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_690 htv_lt128 rfl) htv_lt128)
  have h_t_692 : exactVal envT M₀ t_692 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_691 h_t_690 htv_lt128 rfl rfl rfl)
  have h_t_693 : ∃ v, exactVal envT M₀ t_693 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot h_t_87 (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_671 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 19) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_671 htv_lt128 rfl) htv_lt128) h_t_671 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_672 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 31) h_t_673 h_t_672 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_674 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 23) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_674 htv_lt128 rfl) htv_lt128) h_t_674 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_675 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 25) h_t_676 h_t_675 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_677 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 17) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_677 htv_lt128 rfl) htv_lt128) h_t_677 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_678 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 29) h_t_679 h_t_678 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_680 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 21) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_680 htv_lt128 rfl) htv_lt128) h_t_680 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_681 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 26) h_t_682 h_t_681 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_683 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 18) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_683 htv_lt128 rfl) htv_lt128) h_t_683 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_684 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 30) h_t_685 h_t_684 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_686 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 22) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_686 htv_lt128 rfl) htv_lt128) h_t_686 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_687 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 24) h_t_688 h_t_687 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_689 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 16) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_689 htv_lt128 rfl) htv_lt128) h_t_689 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_690 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 28) h_t_691 h_t_690 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_692 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 20) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_692 htv_lt128 rfl) htv_lt128) h_t_692 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_82 h_t_84 h_t_87 h_t_671 h_t_672 h_t_673 h_t_674 h_t_675 h_t_676 h_t_677 h_t_678 h_t_679 h_t_680 h_t_681 h_t_682 h_t_683 h_t_684 h_t_685 h_t_686 h_t_687 h_t_688 h_t_689 h_t_690 h_t_691 h_t_692
  have h_t_694 : exactVal envT M₀ t_694 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_85 htv_lt128 rfl) htv_lt128)
  have h_t_695 : exactVal envT M₀ t_695 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_694 h_t_85 htv_lt128 rfl rfl rfl)
  have h_t_696 : exactVal envT M₀ t_696 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_694 h_t_85 htv_lt128 rfl rfl rfl)
  have h_t_697 : exactVal envT M₀ t_697 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_696 htv_lt128 rfl) htv_lt128)
  have h_t_698 : exactVal envT M₀ t_698 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_697 h_t_696 htv_lt128 rfl rfl rfl)
  have h_t_699 : exactVal envT M₀ t_699 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_694 h_t_85 htv_lt128 rfl rfl rfl)
  have h_t_700 : exactVal envT M₀ t_700 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_699 htv_lt128 rfl) htv_lt128)
  have h_t_701 : exactVal envT M₀ t_701 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_700 h_t_699 htv_lt128 rfl rfl rfl)
  have h_t_702 : exactVal envT M₀ t_702 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_700 h_t_699 htv_lt128 rfl rfl rfl)
  have h_t_703 : exactVal envT M₀ t_703 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_702 htv_lt128 rfl) htv_lt128)
  have h_t_704 : exactVal envT M₀ t_704 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_703 h_t_702 htv_lt128 rfl rfl rfl)
  have h_t_705 : exactVal envT M₀ t_705 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_694 h_t_85 htv_lt128 rfl rfl rfl)
  have h_t_706 : exactVal envT M₀ t_706 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_705 htv_lt128 rfl) htv_lt128)
  have h_t_707 : exactVal envT M₀ t_707 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_706 h_t_705 htv_lt128 rfl rfl rfl)
  have h_t_708 : exactVal envT M₀ t_708 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_706 h_t_705 htv_lt128 rfl rfl rfl)
  have h_t_709 : exactVal envT M₀ t_709 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_708 htv_lt128 rfl) htv_lt128)
  have h_t_710 : exactVal envT M₀ t_710 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_709 h_t_708 htv_lt128 rfl rfl rfl)
  have h_t_711 : exactVal envT M₀ t_711 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_706 h_t_705 htv_lt128 rfl rfl rfl)
  have h_t_712 : exactVal envT M₀ t_712 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_711 htv_lt128 rfl) htv_lt128)
  have h_t_713 : exactVal envT M₀ t_713 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_712 h_t_711 htv_lt128 rfl rfl rfl)
  have h_t_714 : exactVal envT M₀ t_714 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_712 h_t_711 htv_lt128 rfl rfl rfl)
  have h_t_715 : exactVal envT M₀ t_715 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_714 htv_lt128 rfl) htv_lt128)
  have h_t_716 : exactVal envT M₀ t_716 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_715 h_t_714 htv_lt128 rfl rfl rfl)
  have h_t_717 : ∃ v, exactVal envT M₀ t_717 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_86) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 11) h_t_694 h_t_85 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_695 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 3) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_695 htv_lt128 rfl) htv_lt128) h_t_695 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_696 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 15) h_t_697 h_t_696 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_698 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 7) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_698 htv_lt128 rfl) htv_lt128) h_t_698 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_699 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 9) h_t_700 h_t_699 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_701 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 1) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_701 htv_lt128 rfl) htv_lt128) h_t_701 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_702 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 13) h_t_703 h_t_702 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_704 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 5) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_704 htv_lt128 rfl) htv_lt128) h_t_704 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_705 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 10) h_t_706 h_t_705 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_707 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 2) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_707 htv_lt128 rfl) htv_lt128) h_t_707 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_708 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 14) h_t_709 h_t_708 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_710 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 6) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_710 htv_lt128 rfl) htv_lt128) h_t_710 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_711 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 8) h_t_712 h_t_711 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_713 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 0) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_713 htv_lt128 rfl) htv_lt128) h_t_713 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_714 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 12) h_t_715 h_t_714 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_716 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 4) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_716 htv_lt128 rfl) htv_lt128) h_t_716 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_85 h_t_694 h_t_695 h_t_696 h_t_697 h_t_698 h_t_699 h_t_700 h_t_701 h_t_702 h_t_703 h_t_704 h_t_705 h_t_706 h_t_707 h_t_708 h_t_709 h_t_710 h_t_711 h_t_712 h_t_713 h_t_714 h_t_715 h_t_716
  have h_t_718 : exactVal envT M₀ t_718 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_90 h_t_88 htv_lt128 rfl rfl rfl)
  have h_t_719 : exactVal envT M₀ t_719 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_718 htv_lt128 rfl) htv_lt128)
  have h_t_720 : exactVal envT M₀ t_720 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_719 h_t_718 htv_lt128 rfl rfl rfl)
  have h_t_721 : exactVal envT M₀ t_721 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_90 h_t_88 htv_lt128 rfl rfl rfl)
  have h_t_722 : exactVal envT M₀ t_722 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_721 htv_lt128 rfl) htv_lt128)
  have h_t_723 : exactVal envT M₀ t_723 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_722 h_t_721 htv_lt128 rfl rfl rfl)
  have h_t_724 : exactVal envT M₀ t_724 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_722 h_t_721 htv_lt128 rfl rfl rfl)
  have h_t_725 : exactVal envT M₀ t_725 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_724 htv_lt128 rfl) htv_lt128)
  have h_t_726 : exactVal envT M₀ t_726 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_725 h_t_724 htv_lt128 rfl rfl rfl)
  have h_t_727 : exactVal envT M₀ t_727 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_90 h_t_88 htv_lt128 rfl rfl rfl)
  have h_t_728 : exactVal envT M₀ t_728 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_727 htv_lt128 rfl) htv_lt128)
  have h_t_729 : exactVal envT M₀ t_729 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_728 h_t_727 htv_lt128 rfl rfl rfl)
  have h_t_730 : exactVal envT M₀ t_730 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_728 h_t_727 htv_lt128 rfl rfl rfl)
  have h_t_731 : exactVal envT M₀ t_731 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_730 htv_lt128 rfl) htv_lt128)
  have h_t_732 : exactVal envT M₀ t_732 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_731 h_t_730 htv_lt128 rfl rfl rfl)
  have h_t_733 : exactVal envT M₀ t_733 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_728 h_t_727 htv_lt128 rfl rfl rfl)
  have h_t_734 : exactVal envT M₀ t_734 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_733 htv_lt128 rfl) htv_lt128)
  have h_t_735 : exactVal envT M₀ t_735 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_734 h_t_733 htv_lt128 rfl rfl rfl)
  have h_t_736 : exactVal envT M₀ t_736 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_734 h_t_733 htv_lt128 rfl rfl rfl)
  have h_t_737 : exactVal envT M₀ t_737 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_736 htv_lt128 rfl) htv_lt128)
  have h_t_738 : exactVal envT M₀ t_738 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_737 h_t_736 htv_lt128 rfl rfl rfl)
  have h_t_739 : ∃ v, exactVal envT M₀ t_739 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot h_t_99 (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_718 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 19) h_t_719 h_t_718 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_720 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 27) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_720 htv_lt128 rfl) htv_lt128) h_t_720 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_721 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 21) h_t_722 h_t_721 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_723 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 29) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_723 htv_lt128 rfl) htv_lt128) h_t_723 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_724 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 17) h_t_725 h_t_724 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_726 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 25) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_726 htv_lt128 rfl) htv_lt128) h_t_726 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_727 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 22) h_t_728 h_t_727 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_729 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 30) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_729 htv_lt128 rfl) htv_lt128) h_t_729 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_730 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 18) h_t_731 h_t_730 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_732 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 26) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_732 htv_lt128 rfl) htv_lt128) h_t_732 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_733 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 20) h_t_734 h_t_733 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_735 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 28) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_735 htv_lt128 rfl) htv_lt128) h_t_735 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_736 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 16) h_t_737 h_t_736 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_738 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 24) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_738 htv_lt128 rfl) htv_lt128) h_t_738 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_88 h_t_90 h_t_99 h_t_718 h_t_719 h_t_720 h_t_721 h_t_722 h_t_723 h_t_724 h_t_725 h_t_726 h_t_727 h_t_728 h_t_729 h_t_730 h_t_731 h_t_732 h_t_733 h_t_734 h_t_735 h_t_736 h_t_737 h_t_738
  have h_t_740 : exactVal envT M₀ t_740 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_91 htv_lt128 rfl) htv_lt128)
  have h_t_741 : exactVal envT M₀ t_741 = some (.int ((tv ^^^ 31 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 31) h_t_740 h_t_91 htv_lt128 rfl rfl rfl)
  have h_t_742 : exactVal envT M₀ t_742 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_740 h_t_91 htv_lt128 rfl rfl rfl)
  have h_t_743 : exactVal envT M₀ t_743 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_742 htv_lt128 rfl) htv_lt128)
  have h_t_744 : exactVal envT M₀ t_744 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_743 h_t_742 htv_lt128 rfl rfl rfl)
  have h_t_745 : exactVal envT M₀ t_745 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_740 h_t_91 htv_lt128 rfl rfl rfl)
  have h_t_746 : exactVal envT M₀ t_746 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_745 htv_lt128 rfl) htv_lt128)
  have h_t_747 : exactVal envT M₀ t_747 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_746 h_t_745 htv_lt128 rfl rfl rfl)
  have h_t_748 : exactVal envT M₀ t_748 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_746 h_t_745 htv_lt128 rfl rfl rfl)
  have h_t_749 : exactVal envT M₀ t_749 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_748 htv_lt128 rfl) htv_lt128)
  have h_t_750 : exactVal envT M₀ t_750 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_749 h_t_748 htv_lt128 rfl rfl rfl)
  have h_t_751 : exactVal envT M₀ t_751 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_740 h_t_91 htv_lt128 rfl rfl rfl)
  have h_t_752 : exactVal envT M₀ t_752 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_751 htv_lt128 rfl) htv_lt128)
  have h_t_753 : exactVal envT M₀ t_753 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_752 h_t_751 htv_lt128 rfl rfl rfl)
  have h_t_754 : exactVal envT M₀ t_754 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_752 h_t_751 htv_lt128 rfl rfl rfl)
  have h_t_755 : exactVal envT M₀ t_755 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_754 htv_lt128 rfl) htv_lt128)
  have h_t_756 : exactVal envT M₀ t_756 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_755 h_t_754 htv_lt128 rfl rfl rfl)
  have h_t_757 : exactVal envT M₀ t_757 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_752 h_t_751 htv_lt128 rfl rfl rfl)
  have h_t_758 : exactVal envT M₀ t_758 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_757 htv_lt128 rfl) htv_lt128)
  have h_t_759 : exactVal envT M₀ t_759 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_758 h_t_757 htv_lt128 rfl rfl rfl)
  have h_t_760 : exactVal envT M₀ t_760 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_758 h_t_757 htv_lt128 rfl rfl rfl)
  have h_t_761 : exactVal envT M₀ t_761 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_760 htv_lt128 rfl) htv_lt128)
  have h_t_762 : exactVal envT M₀ t_762 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_761 h_t_760 htv_lt128 rfl rfl rfl)
  have h_t_763 : ∃ v, exactVal envT M₀ t_763 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_92) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 7) h_t_740 h_t_91 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_741 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 15) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_741 htv_lt128 rfl) htv_lt128) h_t_741 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_742 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 3) h_t_743 h_t_742 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_744 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 11) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_744 htv_lt128 rfl) htv_lt128) h_t_744 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_745 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 5) h_t_746 h_t_745 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_747 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 13) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_747 htv_lt128 rfl) htv_lt128) h_t_747 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_748 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 1) h_t_749 h_t_748 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_750 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 9) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_750 htv_lt128 rfl) htv_lt128) h_t_750 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_751 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 6) h_t_752 h_t_751 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_753 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 14) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_753 htv_lt128 rfl) htv_lt128) h_t_753 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_754 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 2) h_t_755 h_t_754 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_756 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 10) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_756 htv_lt128 rfl) htv_lt128) h_t_756 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_757 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 4) h_t_758 h_t_757 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_759 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 12) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_759 htv_lt128 rfl) htv_lt128) h_t_759 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_760 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 0) h_t_761 h_t_760 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_762 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 8) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_762 htv_lt128 rfl) htv_lt128) h_t_762 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_91 h_t_740 h_t_741 h_t_742 h_t_743 h_t_744 h_t_745 h_t_746 h_t_747 h_t_748 h_t_749 h_t_750 h_t_751 h_t_752 h_t_753 h_t_754 h_t_755 h_t_756 h_t_757 h_t_758 h_t_759 h_t_760 h_t_761 h_t_762
  have h_t_764 : exactVal envT M₀ t_764 = some (.int ((tv ^^^ 7 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 7) h_t_95 h_t_93 htv_lt128 rfl rfl rfl)
  have h_t_765 : exactVal envT M₀ t_765 = some (.int ((tv ^^^ 11 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 11) h_t_95 h_t_93 htv_lt128 rfl rfl rfl)
  have h_t_766 : exactVal envT M₀ t_766 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_765 htv_lt128 rfl) htv_lt128)
  have h_t_767 : exactVal envT M₀ t_767 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 3) h_t_766 h_t_765 htv_lt128 rfl rfl rfl)
  have h_t_768 : exactVal envT M₀ t_768 = some (.int ((tv ^^^ 13 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 13) h_t_95 h_t_93 htv_lt128 rfl rfl rfl)
  have h_t_769 : exactVal envT M₀ t_769 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_768 htv_lt128 rfl) htv_lt128)
  have h_t_770 : exactVal envT M₀ t_770 = some (.int ((tv ^^^ 5 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 5) h_t_769 h_t_768 htv_lt128 rfl rfl rfl)
  have h_t_771 : exactVal envT M₀ t_771 = some (.int ((tv ^^^ 9 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 9) h_t_769 h_t_768 htv_lt128 rfl rfl rfl)
  have h_t_772 : exactVal envT M₀ t_772 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_771 htv_lt128 rfl) htv_lt128)
  have h_t_773 : exactVal envT M₀ t_773 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 1) h_t_772 h_t_771 htv_lt128 rfl rfl rfl)
  have h_t_774 : exactVal envT M₀ t_774 = some (.int ((tv ^^^ 14 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 14) h_t_95 h_t_93 htv_lt128 rfl rfl rfl)
  have h_t_775 : exactVal envT M₀ t_775 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_774 htv_lt128 rfl) htv_lt128)
  have h_t_776 : exactVal envT M₀ t_776 = some (.int ((tv ^^^ 6 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 6) h_t_775 h_t_774 htv_lt128 rfl rfl rfl)
  have h_t_777 : exactVal envT M₀ t_777 = some (.int ((tv ^^^ 10 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 10) h_t_775 h_t_774 htv_lt128 rfl rfl rfl)
  have h_t_778 : exactVal envT M₀ t_778 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_777 htv_lt128 rfl) htv_lt128)
  have h_t_779 : exactVal envT M₀ t_779 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 2) h_t_778 h_t_777 htv_lt128 rfl rfl rfl)
  have h_t_780 : exactVal envT M₀ t_780 = some (.int ((tv ^^^ 12 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 12) h_t_775 h_t_774 htv_lt128 rfl rfl rfl)
  have h_t_781 : exactVal envT M₀ t_781 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_780 htv_lt128 rfl) htv_lt128)
  have h_t_782 : exactVal envT M₀ t_782 = some (.int ((tv ^^^ 4 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 4) h_t_781 h_t_780 htv_lt128 rfl rfl rfl)
  have h_t_783 : exactVal envT M₀ t_783 = some (.int ((tv ^^^ 8 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 8) h_t_781 h_t_780 htv_lt128 rfl rfl rfl)
  have h_t_784 : exactVal envT M₀ t_784 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_783 htv_lt128 rfl) htv_lt128)
  have h_t_785 : exactVal envT M₀ t_785 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 0) h_t_784 h_t_783 htv_lt128 rfl rfl rfl)
  have h_t_786 : ∃ v, exactVal envT M₀ t_786 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot h_t_98 (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_764 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 23) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_764 htv_lt128 rfl) htv_lt128) h_t_764 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_765 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 27) h_t_766 h_t_765 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_767 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 19) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_767 htv_lt128 rfl) htv_lt128) h_t_767 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_768 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 29) h_t_769 h_t_768 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_770 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 21) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_770 htv_lt128 rfl) htv_lt128) h_t_770 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_771 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 25) h_t_772 h_t_771 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_773 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 17) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_773 htv_lt128 rfl) htv_lt128) h_t_773 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_774 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 30) h_t_775 h_t_774 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_776 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 22) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_776 htv_lt128 rfl) htv_lt128) h_t_776 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_777 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 26) h_t_778 h_t_777 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_779 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 18) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_779 htv_lt128 rfl) htv_lt128) h_t_779 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_780 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 28) h_t_781 h_t_780 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_782 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 20) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_782 htv_lt128 rfl) htv_lt128) h_t_782 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_783 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 24) h_t_784 h_t_783 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_785 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 16) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_785 htv_lt128 rfl) htv_lt128) h_t_785 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_93 h_t_95 h_t_98 h_t_764 h_t_765 h_t_766 h_t_767 h_t_768 h_t_769 h_t_770 h_t_771 h_t_772 h_t_773 h_t_774 h_t_775 h_t_776 h_t_777 h_t_778 h_t_779 h_t_780 h_t_781 h_t_782 h_t_783 h_t_784 h_t_785
  have h_t_787 : exactVal envT M₀ t_787 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_96 htv_lt128 rfl) htv_lt128)
  have h_t_788 : exactVal envT M₀ t_788 = some (.int ((tv ^^^ 23 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 23) h_t_787 h_t_96 htv_lt128 rfl rfl rfl)
  have h_t_789 : exactVal envT M₀ t_789 = some (.int ((tv ^^^ 27 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 27) h_t_787 h_t_96 htv_lt128 rfl rfl rfl)
  have h_t_790 : exactVal envT M₀ t_790 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_789 htv_lt128 rfl) htv_lt128)
  have h_t_791 : exactVal envT M₀ t_791 = some (.int ((tv ^^^ 19 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 19) h_t_790 h_t_789 htv_lt128 rfl rfl rfl)
  have h_t_792 : exactVal envT M₀ t_792 = some (.int ((tv ^^^ 29 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 29) h_t_787 h_t_96 htv_lt128 rfl rfl rfl)
  have h_t_793 : exactVal envT M₀ t_793 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_792 htv_lt128 rfl) htv_lt128)
  have h_t_794 : exactVal envT M₀ t_794 = some (.int ((tv ^^^ 21 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 21) h_t_793 h_t_792 htv_lt128 rfl rfl rfl)
  have h_t_795 : exactVal envT M₀ t_795 = some (.int ((tv ^^^ 25 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 25) h_t_793 h_t_792 htv_lt128 rfl rfl rfl)
  have h_t_796 : exactVal envT M₀ t_796 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_795 htv_lt128 rfl) htv_lt128)
  have h_t_797 : exactVal envT M₀ t_797 = some (.int ((tv ^^^ 17 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 17) h_t_796 h_t_795 htv_lt128 rfl rfl rfl)
  have h_t_798 : exactVal envT M₀ t_798 = some (.int ((tv ^^^ 30 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 30) h_t_787 h_t_96 htv_lt128 rfl rfl rfl)
  have h_t_799 : exactVal envT M₀ t_799 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_798 htv_lt128 rfl) htv_lt128)
  have h_t_800 : exactVal envT M₀ t_800 = some (.int ((tv ^^^ 22 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 22) h_t_799 h_t_798 htv_lt128 rfl rfl rfl)
  have h_t_801 : exactVal envT M₀ t_801 = some (.int ((tv ^^^ 26 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 26) h_t_799 h_t_798 htv_lt128 rfl rfl rfl)
  have h_t_802 : exactVal envT M₀ t_802 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_801 htv_lt128 rfl) htv_lt128)
  have h_t_803 : exactVal envT M₀ t_803 = some (.int ((tv ^^^ 18 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 18) h_t_802 h_t_801 htv_lt128 rfl rfl rfl)
  have h_t_804 : exactVal envT M₀ t_804 = some (.int ((tv ^^^ 28 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 28) h_t_799 h_t_798 htv_lt128 rfl rfl rfl)
  have h_t_805 : exactVal envT M₀ t_805 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_804 htv_lt128 rfl) htv_lt128)
  have h_t_806 : exactVal envT M₀ t_806 = some (.int ((tv ^^^ 20 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 20) h_t_805 h_t_804 htv_lt128 rfl rfl rfl)
  have h_t_807 : exactVal envT M₀ t_807 = some (.int ((tv ^^^ 24 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 24) h_t_805 h_t_804 htv_lt128 rfl rfl rfl)
  have h_t_808 : exactVal envT M₀ t_808 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_807 htv_lt128 rfl) htv_lt128)
  have h_t_809 : exactVal envT M₀ t_809 = some (.int ((tv ^^^ 16 : Nat) : ℤ)) := (exactVal_shfl_step_shl (m' := 16) h_t_808 h_t_807 htv_lt128 rfl rfl rfl)
  have h_t_810 : ∃ v, exactVal envT M₀ t_810 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_97) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 15) h_t_787 h_t_96 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_788 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 7) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_788 htv_lt128 rfl) htv_lt128) h_t_788 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_789 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 11) h_t_790 h_t_789 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_791 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 3) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_791 htv_lt128 rfl) htv_lt128) h_t_791 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_792 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 13) h_t_793 h_t_792 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_794 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 5) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_794 htv_lt128 rfl) htv_lt128) h_t_794 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_795 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 9) h_t_796 h_t_795 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_797 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 1) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_797 htv_lt128 rfl) htv_lt128) h_t_797 htv_lt128 rfl rfl rfl) rfl)))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_798 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 14) h_t_799 h_t_798 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_800 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 6) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_800 htv_lt128 rfl) htv_lt128) h_t_800 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_801 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 10) h_t_802 h_t_801 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_803 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 2) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_803 htv_lt128 rfl) htv_lt128) h_t_803 htv_lt128 rfl rfl rfl) rfl))))) (exactVal_max_bot (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_804 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 12) h_t_805 h_t_804 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_806 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 4) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_806 htv_lt128 rfl) htv_lt128) h_t_806 htv_lt128 rfl rfl rfl) rfl)))) (exactVal_max_bot (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_807 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 8) h_t_808 h_t_807 htv_lt128 rfl rfl rfl) rfl))) (exactVal_max_bot (hleaf_bot (hleaf_bare h_t_809 rfl)) (hleaf_bot (hleaf_bare (exactVal_shfl_step_shl (m' := 0) (exactVal_shl5_div32 (exactVal_shr5_xor h_t_809 htv_lt128 rfl) htv_lt128) h_t_809 htv_lt128 rfl rfl rfl) rfl)))))))
  clear h_t_96 h_t_787 h_t_788 h_t_789 h_t_790 h_t_791 h_t_792 h_t_793 h_t_794 h_t_795 h_t_796 h_t_797 h_t_798 h_t_799 h_t_800 h_t_801 h_t_802 h_t_803 h_t_804 h_t_805 h_t_806 h_t_807 h_t_808 h_t_809
  have h_t_811 : exactVal envT M₀ t_811 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) := (exactVal_add_zero (exactVal_add_zero (exactVal_add_zero (exactVal_add_zero (exactVal_add_zero (exactVal_exp_bot (hleaf_bot h_t_7) h_t_103) (exactVal_exp_bot (hleaf_bot h_t_11) (exactVal_msafe_bot h_t_127))) (exactVal_add_zero (exactVal_exp_bot (hleaf_bot h_t_13) (exactVal_msafe_bot h_t_150)) (exactVal_exp_bot (hleaf_bot h_t_16) (exactVal_msafe_bot h_t_174)))) (exactVal_add_zero (exactVal_add_zero (exactVal_exp_bot (hleaf_bot h_t_19) (exactVal_msafe_bot h_t_196)) (exactVal_exp_bot (hleaf_bot h_t_22) (exactVal_msafe_bot h_t_220))) (exactVal_add_zero (exactVal_exp_bot (hleaf_bot h_t_24) (exactVal_msafe_bot h_t_243)) (exactVal_exp_bot (hleaf_bot h_t_27) (exactVal_msafe_bot h_t_267))))) (exactVal_add_zero (exactVal_add_zero (exactVal_add_zero (exactVal_exp_bot (hleaf_bot h_t_31) (exactVal_msafe_bot h_t_286)) (exactVal_exp_bot (hleaf_bot h_t_34) (exactVal_msafe_bot h_t_310))) (exactVal_add_zero (exactVal_exp_bot (hleaf_bot h_t_36) (exactVal_msafe_bot h_t_333)) (exactVal_exp_bot (hleaf_bot h_t_39) (exactVal_msafe_bot h_t_357)))) (exactVal_add_zero (exactVal_add_zero (exactVal_exp_bot (hleaf_bot h_t_42) (exactVal_msafe_bot h_t_379)) (exactVal_exp_bot (hleaf_bot h_t_45) (exactVal_msafe_bot h_t_403))) (exactVal_add_zero (exactVal_exp_bot (hleaf_bot h_t_47) (exactVal_msafe_bot h_t_426)) (exactVal_exp_bot (hleaf_bot h_t_50) (exactVal_msafe_bot h_t_450)))))) (exactVal_add_zero (exactVal_add_zero (exactVal_add_zero (exactVal_add_zero (exactVal_exp_bot (hleaf_bot h_t_55) (exactVal_msafe_bot h_t_463)) (exactVal_exp_bot (hleaf_bot h_t_58) (exactVal_msafe_bot h_t_487))) (exactVal_add_zero (exactVal_exp_bot (hleaf_bot h_t_60) (exactVal_msafe_bot h_t_510)) (exactVal_exp_bot (hleaf_bot h_t_63) (exactVal_msafe_bot h_t_534)))) (exactVal_add_zero (exactVal_add_zero (exactVal_exp_bot (hleaf_bot h_t_66) (exactVal_msafe_bot h_t_556)) (exactVal_exp_bot (hleaf_bot h_t_69) (exactVal_msafe_bot h_t_580))) (exactVal_add_zero (exactVal_exp_bot (hleaf_bot h_t_71) (exactVal_msafe_bot h_t_603)) (exactVal_exp_bot (hleaf_bot h_t_74) (exactVal_msafe_bot h_t_627))))) (exactVal_add_zero (exactVal_add_zero (exactVal_add_zero (exactVal_exp_bot (hleaf_bot h_t_78) (exactVal_msafe_bot h_t_646)) (exactVal_exp_bot (hleaf_bot h_t_81) (exactVal_msafe_bot h_t_670))) (exactVal_add_zero (exactVal_exp_bot (hleaf_bot h_t_83) (exactVal_msafe_bot h_t_693)) (exactVal_exp_bot (hleaf_bot h_t_86) (exactVal_msafe_bot h_t_717)))) (exactVal_add_zero (exactVal_add_zero (exactVal_exp_bot (hleaf_bot h_t_89) (exactVal_msafe_bot h_t_739)) (exactVal_exp_bot (hleaf_bot h_t_92) (exactVal_msafe_bot h_t_763))) (exactVal_add_zero (exactVal_exp_bot (hleaf_bot h_t_94) (exactVal_msafe_bot h_t_786)) (exactVal_exp_bot (hleaf_bot h_t_97) (exactVal_msafe_bot h_t_810)))))))
  clear h_t_11 h_t_13 h_t_16 h_t_19 h_t_22 h_t_24 h_t_27 h_t_31 h_t_34 h_t_36 h_t_39 h_t_42 h_t_45 h_t_47 h_t_50 h_t_55 h_t_58 h_t_60 h_t_63 h_t_66 h_t_69 h_t_71 h_t_74 h_t_78 h_t_81 h_t_83 h_t_86 h_t_89 h_t_92 h_t_94 h_t_97 h_t_127 h_t_150 h_t_174 h_t_196 h_t_220 h_t_243 h_t_267 h_t_286 h_t_310 h_t_333 h_t_357 h_t_379 h_t_403 h_t_426 h_t_450 h_t_463 h_t_487 h_t_510 h_t_534 h_t_556 h_t_580 h_t_603 h_t_627 h_t_646 h_t_670 h_t_693 h_t_717 h_t_739 h_t_763 h_t_786 h_t_810
  have hcmp := exactVal_fsetp_f32 .eq true h_t_811 (exactVal_const _ _ 0) rfl FP.ofVal_fp32_int_zero
  simp only [Cmp.eval, decide_eq_true_eq, ↓reduceIte] at hcmp
  have hlse : exactVal envT M₀ (.app3 .selp (.app2 (.fsetp .eq true .f32 false) t_811 (.const 0)) (.const 2139095040)
      (.app3 (.ffma fMod .f32) (.app1 (.fun1 .lg2 exMod .f32) t_811) (.const 1060205080) t_103)) =
      some (.int 2139095040) := by
    rw [exactVal_selp_true hcmp, exactVal_const]
  obtain ⟨vl0, hvl0, hfpl0⟩ := hleaf_bot h_t_7
  dsimp only [rd_2]
  have hsub := exactVal_fbin_sub_f32_ext (m := fMod) rfl hvl0 hlse hfpl0 FP.ofVal_fp32_posinf FP.sub_bot_top
  have hex := exactVal_exp_f32_mulR_bot (m := exMod) (m' := fMod) hsub rfl
  have hfb := hall_bot ⟨tv % 32, hsp⟩
  simpa [softmaxWeight, r, hfb, fp32Log2e] using hex

private theorem eval_rd2_scale
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t tv : Nat} {kv : ℤ}
    (cf : CoreFacts L M₀ sz i) (hcx : cid.x < L.nctaid.x) (_hcy : cid.y < L.nctaid.y) (_hcz : cid.z < L.nctaid.z)
    (htv_act : tv < 128) (hsp : tv % 32 < sz.Nsplit)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : asNumerics.ExactDefsRun env M₀) :
    have hr : 4 * cid.x + tv / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    exactVal (envAt env 0 (tv : ℤ) kv) M₀ rd_2.body =
      some (.num .fp32 ((softmaxWeight i cf.hB cf.hH ⟨4 * cid.x + tv / 32, hr⟩ ⟨tv % 32, hsp⟩ : ℝ) : ExtReal ℝ)) := by
  by_cases hne : (Finset.univ.filter (fun j : Fin sz.Nsplit =>
      i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩
        ⟨4 * cid.x + tv / 32, by have := cf.hgx; have := cf.hLq_mod4; omega⟩ ≠ ⊥)).Nonempty
  · exact eval_rd2_scale_fin cf hcx htv_act hsp hbase hruns hne
  · exact eval_rd2_scale_bot cf hcx htv_act hsp hbase hruns hne

private theorem eval_w0_init_leaf_core
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    {env : Var → Option (Val ℝ)} {cid : Dim3} {r0 s0 : Nat}
    {hitT spT rwT sp64T rwBT t4cx4 initShT : SymTerm} {addrOrd : Fin 3}
    (cf : CoreFacts L M₀ sz i) (hcx : cid.x < L.nctaid.x) (hr0 : r0 < 4) (hs0 : s0 < 32)
    (ht3 : exactVal env M₀ t_3 = some (.int (sz.Lq : ℤ)))
    (ht5 : exactVal env M₀ t_5 = some (.int ((sz.Lq - 4 * cid.x : Nat) : ℤ)))
    (h4cx4 : exactVal env M₀ t4cx4 = some (.int ((4 * (4 * cid.x) : Nat) : ℤ)))
    (h444 : exactVal env M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)))
    (h168 : exactVal env M₀ (.var (.param 168 .w64)) = some (.int (paramInt L 168 .w64)))
    (hhit : exactVal env M₀ hitT = some (.int 1))
    (hsp : exactVal env M₀ spT = some (.int (s0 : ℤ)))
    (hrw : exactVal env M₀ rwT = some (.int (r0 : ℤ)))
    (hsp64 : exactVal env M₀ sp64T = some (.int (s0 : ℤ)))
    (hrwB : exactVal env M₀ rwBT = some (.int ((4 * r0 : Nat) : ℤ))) :
    have hr : 4 * cid.x + r0 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    let splitB := SymTerm.app2 (.shl { basic := .s, width := .w64 }) (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 }) t_3 sp64T) (.const 2)
    let addrT := match addrOrd with
      | ⟨0, _⟩ =>
        SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
          (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
            (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 }) splitB t4cx4) rwBT) (.var (.param 168 .w64))
      | ⟨1, _⟩ =>
        SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
          (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
            (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 }) splitB rwBT) t4cx4) (.var (.param 168 .w64))
      | ⟨2, _⟩ =>
        SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
          (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
            (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 }) rwBT splitB) t4cx4) (.var (.param 168 .w64))
    ∃ v, exactVal env M₀ (.app3 .selp hitT (.app3 .selp (.app2 (.setp .ge { basic := .s, width := .w32 }) spT (.var (.param 444 .w32)))
      (.const 4286578688) (.app3 .selp (.app2 (.setp .le { basic := .s, width := .w64 }) t_5 rwT) (.const 4286578688)
        (.app1 (.initCell .w32) addrT))) initShT) = some v ∧
      FP.ofVal .fp32 v = some (toExt (rowLse i cf.hB cf.hH ⟨4 * cid.x + r0, hr⟩ s0)) := by
  intro hr splitB addrT
  rw [exactVal_selp_true hhit]
  have hge := exactVal_setp_s32 (c := .ge) hsp h444 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
  by_cases hsp_lt : s0 < sz.Nsplit
  · have hge0 : exactVal env M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) spT (.var (.param 444 .w32))) = some (.int 0) := by
      simp only [Cmp.eval, decide_eq_true_eq, ge_iff_le] at hge; rw [if_neg (by omega)] at hge; exact hge
    rw [exactVal_selp_false hge0 (by decide)]
    have hle := exactVal_setp_s64 (c := .le) ht5 hrw (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega)
    have hle0 : exactVal env M₀ (.app2 (.setp .le { basic := .s, width := .w64 }) t_5 rwT) = some (.int 0) := by
      simp only [Cmp.eval, decide_eq_true_eq] at hle; rw [if_neg (by omega)] at hle; exact hle
    rw [exactVal_selp_false hle0 (by decide)]
    have hmul : exactVal env M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) t_3 sp64T) =
        some (.int ((s0 * sz.Lq : Nat) : ℤ)) := by
      refine exactVal_ibin_s64 ht3 hsp64 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega) ?_
      simp only [IBin.eval, Option.map_some, Option.some.injEq]
      have hm : (sz.Lq : ℤ) * (s0 : ℤ) = ((s0 * sz.Lq : Nat) : ℤ) := by push_cast; ring
      have hlt : ((s0 * sz.Lq : Nat) : ℤ) < 2 ^ 64 := by have := cf.hLq_128; nlinarith
      rw [hm, Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt]
    have hsb : exactVal env M₀ splitB = some (.int ((4 * (s0 * sz.Lq) : Nat) : ℤ)) := by
      have h := exactVal_shl_w64 (bas := .s) (k := 2) hmul (Nat.cast_nonneg _) (by decide) (by decide) (by have := cf.hLq_128; simp; nlinarith)
      simpa only [show ((s0 * sz.Lq : Nat) : ℤ) * 2 ^ (2 : ℤ).toNat = ((4 * (s0 * sz.Lq) : Nat) : ℤ) by push_cast; ring] using h
    have hld := cf.hlse_load ⟨s0, hsp_lt⟩ ⟨4 * cid.x + r0, hr⟩
    dsimp only at hld
    have haddr : exactVal env M₀ addrT = some (.int (paramInt L 168 .w64 + ((s0 * sz.Lq + (4 * cid.x + r0) : Nat) : ℤ) * 4)) := by
      dsimp only [addrT]
      match addrOrd with
      | ⟨0, _⟩ =>
        have ha1 := exactVal_add_w64_mod (bas := .s) hsb h4cx4 (by omega) (by have := cf.hLq_128; push_cast; nlinarith)
        have ha2 := exactVal_add_w64_mod (bas := .s) ha1 hrwB (by omega) (by have := cf.hLq_128; push_cast; nlinarith)
        have ha3 := exactVal_add_w64_mod (bas := .s) ha2 h168 (by have := hld.1; push_cast at this ⊢; linarith) (by have := hld.2.1; push_cast at this ⊢; linarith)
        have heq : ((4 * (s0 * sz.Lq) : Nat) : ℤ) + ((4 * (4 * cid.x) : Nat) : ℤ) + ((4 * r0 : Nat) : ℤ) + paramInt L 168 .w64 =
            paramInt L 168 .w64 + ((s0 * sz.Lq + (4 * cid.x + r0) : Nat) : ℤ) * 4 := by push_cast; ring
        rwa [heq] at ha3
      | ⟨1, _⟩ =>
        have ha1 := exactVal_add_w64_mod (bas := .s) hsb hrwB (by omega) (by have := cf.hLq_128; push_cast; nlinarith)
        have ha2 := exactVal_add_w64_mod (bas := .s) ha1 h4cx4 (by omega) (by have := cf.hLq_128; push_cast; nlinarith)
        have ha3 := exactVal_add_w64_mod (bas := .s) ha2 h168 (by have := hld.1; push_cast at this ⊢; linarith) (by have := hld.2.1; push_cast at this ⊢; linarith)
        have heq : ((4 * (s0 * sz.Lq) : Nat) : ℤ) + ((4 * r0 : Nat) : ℤ) + ((4 * (4 * cid.x) : Nat) : ℤ) + paramInt L 168 .w64 =
            paramInt L 168 .w64 + ((s0 * sz.Lq + (4 * cid.x + r0) : Nat) : ℤ) * 4 := by push_cast; ring
        rwa [heq] at ha3
      | ⟨2, _⟩ =>
        have ha1 := exactVal_add_w64_mod (bas := .s) hrwB hsb (by omega) (by have := cf.hLq_128; push_cast; nlinarith)
        have ha2 := exactVal_add_w64_mod (bas := .s) ha1 h4cx4 (by omega) (by have := cf.hLq_128; push_cast; nlinarith)
        have ha3 := exactVal_add_w64_mod (bas := .s) ha2 h168 (by have := hld.1; push_cast at this ⊢; linarith) (by have := hld.2.1; push_cast at this ⊢; linarith)
        have heq : ((4 * r0 : Nat) : ℤ) + ((4 * (s0 * sz.Lq) : Nat) : ℤ) + ((4 * (4 * cid.x) : Nat) : ℤ) + paramInt L 168 .w64 =
            paramInt L 168 .w64 + ((s0 * sz.Lq + (4 * cid.x + r0) : Nat) : ℤ) * 4 := by push_cast; ring
        rwa [heq] at ha3
    rw [exactVal_initCell haddr hld.1, hld.2.2]
    exact ⟨_, rfl, by simp [FP.ofVal, rowLse, hsp_lt]⟩
  · have hge1 : exactVal env M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) spT (.var (.param 444 .w32))) = some (.int 1) := by
      simp only [Cmp.eval, decide_eq_true_eq, ge_iff_le] at hge; rw [if_pos (by omega)] at hge; exact hge
    rw [exactVal_selp_true hge1, exactVal_const]
    exact ⟨.int 4286578688, rfl, by rw [FP.ofVal_fp32_neginf]; simp [rowLse, hsp_lt]⟩

set_option maxHeartbeats 8000000 in
private theorem eval_w0_lse
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t : Nat}
    (cf : CoreFacts L M₀ sz i) (hcx : cid.x < L.nctaid.x)
    (ht_lt : t < 128) (ht_mod : t % 32 = 0)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hne : (Finset.univ.filter (fun j : Fin sz.Nsplit =>
      i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩
        ⟨4 * cid.x + t / 32, by have := cf.hgx; have := cf.hLq_mod4; omega⟩ ≠ ⊥)).Nonempty) :
    have hr : 4 * cid.x + t / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    let r : Fin sz.Lq := ⟨4 * cid.x + t / 32, hr⟩
    let keep : Finset (Fin sz.Nsplit) := Finset.univ.filter (fun j => i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r ≠ ⊥)
    exactVal env M₀ t_1290 =
      some (.num .fp32 ((Real.log (∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r))) : ℝ) : ExtReal ℝ)) := by
  intro hr r keep
  set r0 : Nat := t / 32
  have hr0 : r0 < 4 := by omega
  have ht_eq : t = 32 * r0 := by omega
  have hcta := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := env) cf hcx (fun v hv _ hnt hni _ => by
    rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
  have h4cx4 : exactVal env M₀ t_894 = some (.int ((4 * (4 * cid.x) : Nat) : ℤ)) := by
    have h := exactVal_shl_w64 (bas := .s) (k := 2) hcta.2.2.2.1 (Nat.cast_nonneg _) (by decide) (by decide) (by have := cf.hLq_128; simp; omega)
    dsimp only [t_894]
    simpa only [show ((4 * cid.x : Nat) : ℤ) * 2 ^ (2 : ℤ).toNat = ((4 * (4 * cid.x) : Nat) : ℤ) by push_cast; ring] using h
  have h444 : exactVal env M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)) := by
    rw [exactVal_var, hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_444]
  have h168 : exactVal env M₀ (.var (.param 168 .w64)) = some (.int (paramInt L 168 .w64)) := by
    rw [exactVal_var, hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_168]
  have htid_env : env .tid = some (.int t) := by
    rw [hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
  let vt (q : Nat) (v : Var) : Option ℤ := if v == .tid then some ((32 * q : Nat) : ℤ) else none
  have hvt : ∀ v z, vt r0 v = some z → env v = some (.int z) := by
    intro v z hv'; dsimp only [vt] at hv'; split_ifs at hv' with h; cases hv'; rw [beq_iff_eq.mp h, ← ht_eq]; exact htid_env
  let fRow (k : Nat) : WithBot ℝ := rowLse i cf.hB cf.hH r k
  let fExt (k : Nat) : ExtReal ℝ := toExt (fRow k)
  obtain ⟨m, hm_le, ⟨s0_m, hs0_m_lt, hs0_m_eq⟩⟩ := exists_row_max i cf.hB cf.hH r cf.hNsplit.2 hne
  have hf_le : ∀ k, Nat.blt k 32 = true → fExt k ≤ (m : ExtReal ℝ) := fun k hk => hm_le k (Nat.blt_eq.mp hk)
  have hf_att : ∃ k < 32, fExt k = (m : ExtReal ℝ) := ⟨s0_m, hs0_m_lt, hs0_m_eq⟩
  let gExp (k : Nat) : ℝ := if fRow k = ⊥ then 0 else Real.exp (WithBot.unbotD 0 (fRow k) - m)
  have hw0_leaf_0 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_891) (t_893)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_890) (SymTerm.var (Var.tid))) (t_891)) (t_893))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_892) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_890) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_890) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_890) (SymTerm.const 3)) (SymTerm.const 2))) (t_894)) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_889))) = some v ∧ FP.ofVal .fp32 v = some (fExt 0) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_891) (t_893)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_890) (SymTerm.var (Var.tid))) (t_891)) (t_893))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_892) == some 0) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_890) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_890) (SymTerm.const 2)) (SymTerm.const 31)) == some 0) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_890) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨1, by decide⟩) cf hcx hr0 (by decide : 0 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_1 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_903) (t_905)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_902) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 16) (t_896)) (t_906)) (t_907))) (t_903)) (t_905))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_904) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_902) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_902) (SymTerm.const 3)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_902) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2))) (t_894)) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_901))) = some v ∧ FP.ofVal .fp32 v = some (fExt 16) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_903) (t_905)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_902) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 16) (t_896)) (t_906)) (t_907))) (t_903)) (t_905))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_904) == some 16) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_902) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_902) (SymTerm.const 2)) (SymTerm.const 31)) == some 16) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_902) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨2, by decide⟩) cf hcx hr0 (by decide : 16 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_2 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_917) (t_919)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_916) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 8) (t_910)) (t_920)) (t_921))) (t_917)) (t_919))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_918) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_916) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_916) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_916) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_915))) = some v ∧ FP.ofVal .fp32 v = some (fExt 8) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_917) (t_919)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_916) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 8) (t_910)) (t_920)) (t_921))) (t_917)) (t_919))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_918) == some 8) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_916) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_916) (SymTerm.const 2)) (SymTerm.const 31)) == some 8) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_916) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 8 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_3 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_927) (t_929)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_926) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 24) (t_910)) (t_906)) (t_930))) (t_927)) (t_929))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_928) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_926) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_926) (SymTerm.const 3)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_926) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2))) (t_894)) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_925))) = some v ∧ FP.ofVal .fp32 v = some (fExt 24) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_927) (t_929)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_926) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 24) (t_910)) (t_906)) (t_930))) (t_927)) (t_929))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_928) == some 24) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_926) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_926) (SymTerm.const 2)) (SymTerm.const 31)) == some 24) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_926) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨2, by decide⟩) cf hcx hr0 (by decide : 24 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_4 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_941) (t_943)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_940) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 4) (t_934)) (t_944)) (t_945))) (t_941)) (t_943))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_942) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_940) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_940) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_940) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_939))) = some v ∧ FP.ofVal .fp32 v = some (fExt 4) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_941) (t_943)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_940) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 4) (t_934)) (t_944)) (t_945))) (t_941)) (t_943))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_942) == some 4) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_940) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_940) (SymTerm.const 2)) (SymTerm.const 31)) == some 4) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_940) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 4 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_5 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_949) (t_951)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_948) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 20) (t_934)) (t_921)) (t_906)) (t_945)) (t_907))) (t_949)) (t_951))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_950) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_948) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_948) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_948) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_947))) = some v ∧ FP.ofVal .fp32 v = some (fExt 20) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_949) (t_951)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_948) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 20) (t_934)) (t_921)) (t_906)) (t_945)) (t_907))) (t_949)) (t_951))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_950) == some 20) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_948) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_948) (SymTerm.const 2)) (SymTerm.const 31)) == some 20) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_948) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 20 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_6 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_958) (t_960)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_957) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 12) (t_934)) (t_920)) (t_961))) (t_958)) (t_960))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_959) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_957) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_957) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_957) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_956))) = some v ∧ FP.ofVal .fp32 v = some (fExt 12) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_958) (t_960)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_957) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 12) (t_934)) (t_920)) (t_961))) (t_958)) (t_960))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_959) == some 12) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_957) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_957) (SymTerm.const 2)) (SymTerm.const 31)) == some 12) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_957) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 12 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_7 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_967) (t_969)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_966) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 28) (t_934)) (t_906)) (t_970))) (t_967)) (t_969))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_968) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_966) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_966) (SymTerm.const 3)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_966) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2))) (t_894)) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_965))) = some v ∧ FP.ofVal .fp32 v = some (fExt 28) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_967) (t_969)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_966) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 28) (t_934)) (t_906)) (t_970))) (t_967)) (t_969))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_968) == some 28) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_966) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_966) (SymTerm.const 2)) (SymTerm.const 31)) == some 28) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_966) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨2, by decide⟩) cf hcx hr0 (by decide : 28 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_8 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_982) (t_984)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_981) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 2) (t_975)) (t_985)) (t_986))) (t_982)) (t_984))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_983) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_981) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_981) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_981) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_980))) = some v ∧ FP.ofVal .fp32 v = some (fExt 2) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_982) (t_984)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_981) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 2) (t_975)) (t_985)) (t_986))) (t_982)) (t_984))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_983) == some 2) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_981) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_981) (SymTerm.const 2)) (SymTerm.const 31)) == some 2) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_981) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 2 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_9 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_990) (t_992)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_989) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 18) (t_975)) (t_961)) (t_906)) (t_986)) (t_907))) (t_990)) (t_992))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_991) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_989) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_989) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_989) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_988))) = some v ∧ FP.ofVal .fp32 v = some (fExt 18) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_990) (t_992)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_989) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 18) (t_975)) (t_961)) (t_906)) (t_986)) (t_907))) (t_990)) (t_992))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_991) == some 18) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_989) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_989) (SymTerm.const 2)) (SymTerm.const 31)) == some 18) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_989) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 18 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_10 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_998) (t_1000)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_997) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 10) (t_975)) (t_945)) (t_920)) (t_986)) (t_921))) (t_998)) (t_1000))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_999) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_997) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_997) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_997) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_996))) = some v ∧ FP.ofVal .fp32 v = some (fExt 10) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_998) (t_1000)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_997) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 10) (t_975)) (t_945)) (t_920)) (t_986)) (t_921))) (t_998)) (t_1000))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_999) == some 10) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_997) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_997) (SymTerm.const 2)) (SymTerm.const 31)) == some 10) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_997) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 10 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_11 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1004) (t_1006)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1003) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 26) (t_975)) (t_945)) (t_906)) (t_986)) (t_930))) (t_1004)) (t_1006))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1005) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1003) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1003) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1003) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1002))) = some v ∧ FP.ofVal .fp32 v = some (fExt 26) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1004) (t_1006)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1003) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 26) (t_975)) (t_945)) (t_906)) (t_986)) (t_930))) (t_1004)) (t_1006))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1005) == some 26) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1003) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1003) (SymTerm.const 2)) (SymTerm.const 31)) == some 26) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1003) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 26 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_12 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1014) (t_1016)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1013) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 6) (t_975)) (t_944)) (t_1017))) (t_1014)) (t_1016))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1015) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1013) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1013) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1013) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1012))) = some v ∧ FP.ofVal .fp32 v = some (fExt 6) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1014) (t_1016)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1013) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 6) (t_975)) (t_944)) (t_1017))) (t_1014)) (t_1016))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1015) == some 6) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1013) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1013) (SymTerm.const 2)) (SymTerm.const 31)) == some 6) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1013) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 6 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_13 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1021) (t_1023)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1020) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 22) (t_975)) (t_921)) (t_906)) (t_1017)) (t_907))) (t_1021)) (t_1023))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1022) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1020) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1020) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1020) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1019))) = some v ∧ FP.ofVal .fp32 v = some (fExt 22) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1021) (t_1023)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1020) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 22) (t_975)) (t_921)) (t_906)) (t_1017)) (t_907))) (t_1021)) (t_1023))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1022) == some 22) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1020) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1020) (SymTerm.const 2)) (SymTerm.const 31)) == some 22) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1020) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 22 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_14 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1030) (t_1032)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1029) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 14) (t_975)) (t_920)) (t_1033))) (t_1030)) (t_1032))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1031) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1029) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1029) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1029) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1028))) = some v ∧ FP.ofVal .fp32 v = some (fExt 14) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1030) (t_1032)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1029) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 14) (t_975)) (t_920)) (t_1033))) (t_1030)) (t_1032))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1031) == some 14) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1029) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1029) (SymTerm.const 2)) (SymTerm.const 31)) == some 14) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1029) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 14 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_15 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1039) (t_1041)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1038) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 30) (t_975)) (t_906)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t_1035) (SymTerm.const 2)))) (t_1039)) (t_1041))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1040) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1038) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1038) (SymTerm.const 3)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1038) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2))) (t_894)) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1037))) = some v ∧ FP.ofVal .fp32 v = some (fExt 30) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1039) (t_1041)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1038) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 30) (t_975)) (t_906)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (t_1035) (SymTerm.const 2)))) (t_1039)) (t_1041))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1040) == some 30) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1038) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1038) (SymTerm.const 2)) (SymTerm.const 31)) == some 30) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1038) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨2, by decide⟩) cf hcx hr0 (by decide : 30 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_16 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1049) (t_1051)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1048) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 1) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_977) (SymTerm.const 63)) (SymTerm.const 2))) (t_975))) (t_1049)) (t_1051))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1050) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1048) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1048) (SymTerm.const 3)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1048) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2))) (t_894)) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1047))) = some v ∧ FP.ofVal .fp32 v = some (fExt 1) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1049) (t_1051)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1048) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 1) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_977) (SymTerm.const 63)) (SymTerm.const 2))) (t_975))) (t_1049)) (t_1051))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1050) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1048) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1048) (SymTerm.const 2)) (SymTerm.const 31)) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1048) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨2, by decide⟩) cf hcx hr0 (by decide : 1 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_17 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1055) (t_1057)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1054) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 17) (t_1033)) (t_906)) (t_975)) (t_907))) (t_1055)) (t_1057))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1056) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1054) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1054) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1054) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1053))) = some v ∧ FP.ofVal .fp32 v = some (fExt 17) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1055) (t_1057)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1054) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 17) (t_1033)) (t_906)) (t_975)) (t_907))) (t_1055)) (t_1057))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1056) == some 17) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1054) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1054) (SymTerm.const 2)) (SymTerm.const 31)) == some 17) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1054) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 17 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_18 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1062) (t_1064)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1061) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 9) (t_1017)) (t_920)) (t_975)) (t_921))) (t_1062)) (t_1064))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1063) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1061) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1061) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1061) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1060))) = some v ∧ FP.ofVal .fp32 v = some (fExt 9) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1062) (t_1064)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1061) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 9) (t_1017)) (t_920)) (t_975)) (t_921))) (t_1062)) (t_1064))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1063) == some 9) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1061) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1061) (SymTerm.const 2)) (SymTerm.const 31)) == some 9) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1061) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 9 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_19 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1068) (t_1070)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1067) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 25) (t_1017)) (t_906)) (t_975)) (t_930))) (t_1068)) (t_1070))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1069) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1067) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1067) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1067) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1066))) = some v ∧ FP.ofVal .fp32 v = some (fExt 25) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1068) (t_1070)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1067) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 25) (t_1017)) (t_906)) (t_975)) (t_930))) (t_1068)) (t_1070))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1069) == some 25) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1067) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1067) (SymTerm.const 2)) (SymTerm.const 31)) == some 25) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1067) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 25 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_20 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1076) (t_1078)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1075) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 5) (t_986)) (t_944)) (t_975)) (t_945))) (t_1076)) (t_1078))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1077) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1075) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1075) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1075) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1074))) = some v ∧ FP.ofVal .fp32 v = some (fExt 5) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1076) (t_1078)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1075) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 5) (t_986)) (t_944)) (t_975)) (t_945))) (t_1076)) (t_1078))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1077) == some 5) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1075) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1075) (SymTerm.const 2)) (SymTerm.const 31)) == some 5) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1075) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 5 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_21 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1082) (t_1084)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1081) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 21) (t_986)) (t_921)) (t_906)) (t_975)) (t_945)) (t_907))) (t_1082)) (t_1084))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1083) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1081) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1081) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1081) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1080))) = some v ∧ FP.ofVal .fp32 v = some (fExt 21) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1082) (t_1084)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1081) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 21) (t_986)) (t_921)) (t_906)) (t_975)) (t_945)) (t_907))) (t_1082)) (t_1084))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1083) == some 21) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1081) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1081) (SymTerm.const 2)) (SymTerm.const 31)) == some 21) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1081) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 21 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_22 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1089) (t_1091)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1088) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 13) (t_986)) (t_920)) (t_975)) (t_961))) (t_1089)) (t_1091))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1090) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1088) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1088) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1088) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1087))) = some v ∧ FP.ofVal .fp32 v = some (fExt 13) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1089) (t_1091)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1088) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 13) (t_986)) (t_920)) (t_975)) (t_961))) (t_1089)) (t_1091))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1090) == some 13) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1088) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1088) (SymTerm.const 2)) (SymTerm.const 31)) == some 13) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1088) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 13 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_23 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1095) (t_1097)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1094) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 29) (t_986)) (t_906)) (t_975)) (t_970))) (t_1095)) (t_1097))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1096) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1094) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1094) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1094) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1093))) = some v ∧ FP.ofVal .fp32 v = some (fExt 29) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1095) (t_1097)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1094) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 29) (t_986)) (t_906)) (t_975)) (t_970))) (t_1095)) (t_1097))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1096) == some 29) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1094) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1094) (SymTerm.const 2)) (SymTerm.const 31)) == some 29) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1094) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 29 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_24 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1104) (t_1106)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1103) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 3) (t_985)) (t_934))) (t_1104)) (t_1106))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1105) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1103) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1103) (SymTerm.const 3)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1103) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2))) (t_894)) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1102))) = some v ∧ FP.ofVal .fp32 v = some (fExt 3) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1104) (t_1106)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1103) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 3) (t_985)) (t_934))) (t_1104)) (t_1106))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1105) == some 3) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1103) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1103) (SymTerm.const 2)) (SymTerm.const 31)) == some 3) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1103) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨2, by decide⟩) cf hcx hr0 (by decide : 3 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_25 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1110) (t_1112)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1109) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 19) (t_961)) (t_906)) (t_934)) (t_907))) (t_1110)) (t_1112))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1111) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1109) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1109) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1109) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1108))) = some v ∧ FP.ofVal .fp32 v = some (fExt 19) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1110) (t_1112)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1109) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 19) (t_961)) (t_906)) (t_934)) (t_907))) (t_1110)) (t_1112))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1111) == some 19) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1109) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1109) (SymTerm.const 2)) (SymTerm.const 31)) == some 19) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1109) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 19 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_26 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1117) (t_1119)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1116) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 11) (t_945)) (t_920)) (t_934)) (t_921))) (t_1117)) (t_1119))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1118) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1116) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1116) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1116) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1115))) = some v ∧ FP.ofVal .fp32 v = some (fExt 11) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1117) (t_1119)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1116) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 11) (t_945)) (t_920)) (t_934)) (t_921))) (t_1117)) (t_1119))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1118) == some 11) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1116) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1116) (SymTerm.const 2)) (SymTerm.const 31)) == some 11) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1116) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 11 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_27 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1123) (t_1125)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1122) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 27) (t_945)) (t_906)) (t_934)) (t_930))) (t_1123)) (t_1125))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1124) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1122) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1122) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1122) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1121))) = some v ∧ FP.ofVal .fp32 v = some (fExt 27) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1123) (t_1125)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1122) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 27) (t_945)) (t_906)) (t_934)) (t_930))) (t_1123)) (t_1125))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1124) == some 27) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1122) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1122) (SymTerm.const 2)) (SymTerm.const 31)) == some 27) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1122) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 27 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_28 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1131) (t_1133)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1130) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 7) (t_944)) (t_910))) (t_1131)) (t_1133))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1132) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1130) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1130) (SymTerm.const 3)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1130) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2))) (t_894)) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1129))) = some v ∧ FP.ofVal .fp32 v = some (fExt 7) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1131) (t_1133)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1130) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 7) (t_944)) (t_910))) (t_1131)) (t_1133))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1132) == some 7) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1130) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1130) (SymTerm.const 2)) (SymTerm.const 31)) == some 7) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1130) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨2, by decide⟩) cf hcx hr0 (by decide : 7 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_29 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1137) (t_1139)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1136) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 23) (t_921)) (t_906)) (t_910)) (t_907))) (t_1137)) (t_1139))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1138) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1136) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1136) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1136) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1135))) = some v ∧ FP.ofVal .fp32 v = some (fExt 23) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1137) (t_1139)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1136) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 23) (t_921)) (t_906)) (t_910)) (t_907))) (t_1137)) (t_1139))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1138) == some 23) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1136) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1136) (SymTerm.const 2)) (SymTerm.const 31)) == some 23) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1136) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 23 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_30 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1144) (t_1146)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1143) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 15) (t_920)) (t_896))) (t_1144)) (t_1146))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1145) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1143) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1143) (SymTerm.const 3)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1143) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2))) (t_894)) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1142))) = some v ∧ FP.ofVal .fp32 v = some (fExt 15) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1144) (t_1146)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1143) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 15) (t_920)) (t_896))) (t_1144)) (t_1146))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1145) == some 15) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1143) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1143) (SymTerm.const 2)) (SymTerm.const 31)) == some 15) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1143) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨2, by decide⟩) cf hcx hr0 (by decide : 15 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have hw0_leaf_31 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1150) (t_1152)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1149) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 31) (t_906)) (t_885))) (t_1150)) (t_1152))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_1151) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1149) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1149) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_894)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1149) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_1148))) = some v ∧ FP.ofVal .fp32 v = some (fExt 31) := by
    have hc : ((List.range 4).all fun q => (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_1150) (t_1152)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_1149) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.const 31) (t_906)) (t_885))) (t_1150)) (t_1152))) == some 1) && (evalPureIntOver (vt q) (fun _ => none) (t_1151) == some 31) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1149) (SymTerm.const 3))) == some (q : ℤ)) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_1149) (SymTerm.const 2)) (SymTerm.const 31)) == some 31) && (evalPureIntOver (vt q) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_1149) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * q : Nat) : ℤ))) = true := by decide
    have hc := List.all_eq_true.mp hc r0 (List.mem_range.mpr hr0); simp only [Bool.and_eq_true] at hc
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 31 < 32) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.1))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2))
  have h_t_895 : ∃ v, exactVal env M₀ t_895 = some v ∧ FP.ofVal .fp32 v = some (fExt 0) := hw0_leaf_0
  have h_t_908 : ∃ v, exactVal env M₀ t_908 = some v ∧ FP.ofVal .fp32 v = some (fExt 16) := hw0_leaf_1
  have h_t_909 : MaxOk env M₀ fExt (m : ExtReal ℝ) 65537 t_909 := (maxOk_max (bc := 65537) (maxOk_leaf h_t_895 (hf_le 0 rfl)) (maxOk_leaf h_t_908 (hf_le 16 rfl)) rfl)
  have h_t_922 : ∃ v, exactVal env M₀ t_922 = some v ∧ FP.ofVal .fp32 v = some (fExt 8) := hw0_leaf_2
  have h_t_931 : ∃ v, exactVal env M₀ t_931 = some v ∧ FP.ofVal .fp32 v = some (fExt 24) := hw0_leaf_3
  have h_t_932 : MaxOk env M₀ fExt (m : ExtReal ℝ) 16777472 t_932 := (maxOk_max (bc := 16777472) (maxOk_leaf h_t_922 (hf_le 8 rfl)) (maxOk_leaf h_t_931 (hf_le 24 rfl)) rfl)
  have h_t_933 : MaxOk env M₀ fExt (m : ExtReal ℝ) 16843009 t_933 := (maxOk_max (bc := 16843009) h_t_909 h_t_932 rfl)
  have h_t_946 : ∃ v, exactVal env M₀ t_946 = some v ∧ FP.ofVal .fp32 v = some (fExt 4) := hw0_leaf_4
  have h_t_952 : ∃ v, exactVal env M₀ t_952 = some v ∧ FP.ofVal .fp32 v = some (fExt 20) := hw0_leaf_5
  have h_t_953 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1048592 t_953 := (maxOk_max (bc := 1048592) (maxOk_leaf h_t_946 (hf_le 4 rfl)) (maxOk_leaf h_t_952 (hf_le 20 rfl)) rfl)
  have h_t_962 : ∃ v, exactVal env M₀ t_962 = some v ∧ FP.ofVal .fp32 v = some (fExt 12) := hw0_leaf_6
  have h_t_971 : ∃ v, exactVal env M₀ t_971 = some v ∧ FP.ofVal .fp32 v = some (fExt 28) := hw0_leaf_7
  have h_t_972 : MaxOk env M₀ fExt (m : ExtReal ℝ) 268439552 t_972 := (maxOk_max (bc := 268439552) (maxOk_leaf h_t_962 (hf_le 12 rfl)) (maxOk_leaf h_t_971 (hf_le 28 rfl)) rfl)
  have h_t_973 : MaxOk env M₀ fExt (m : ExtReal ℝ) 269488144 t_973 := (maxOk_max (bc := 269488144) h_t_953 h_t_972 rfl)
  have h_t_974 : MaxOk env M₀ fExt (m : ExtReal ℝ) 286331153 t_974 := (maxOk_max (bc := 286331153) h_t_933 h_t_973 rfl)
  have h_t_987 : ∃ v, exactVal env M₀ t_987 = some v ∧ FP.ofVal .fp32 v = some (fExt 2) := hw0_leaf_8
  have h_t_993 : ∃ v, exactVal env M₀ t_993 = some v ∧ FP.ofVal .fp32 v = some (fExt 18) := hw0_leaf_9
  have h_t_994 : MaxOk env M₀ fExt (m : ExtReal ℝ) 262148 t_994 := (maxOk_max (bc := 262148) (maxOk_leaf h_t_987 (hf_le 2 rfl)) (maxOk_leaf h_t_993 (hf_le 18 rfl)) rfl)
  have h_t_1001 : ∃ v, exactVal env M₀ t_1001 = some v ∧ FP.ofVal .fp32 v = some (fExt 10) := hw0_leaf_10
  have h_t_1007 : ∃ v, exactVal env M₀ t_1007 = some v ∧ FP.ofVal .fp32 v = some (fExt 26) := hw0_leaf_11
  have h_t_1008 : MaxOk env M₀ fExt (m : ExtReal ℝ) 67109888 t_1008 := (maxOk_max (bc := 67109888) (maxOk_leaf h_t_1001 (hf_le 10 rfl)) (maxOk_leaf h_t_1007 (hf_le 26 rfl)) rfl)
  have h_t_1009 : MaxOk env M₀ fExt (m : ExtReal ℝ) 67372036 t_1009 := (maxOk_max (bc := 67372036) h_t_994 h_t_1008 rfl)
  have h_t_1018 : ∃ v, exactVal env M₀ t_1018 = some v ∧ FP.ofVal .fp32 v = some (fExt 6) := hw0_leaf_12
  have h_t_1024 : ∃ v, exactVal env M₀ t_1024 = some v ∧ FP.ofVal .fp32 v = some (fExt 22) := hw0_leaf_13
  have h_t_1025 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4194368 t_1025 := (maxOk_max (bc := 4194368) (maxOk_leaf h_t_1018 (hf_le 6 rfl)) (maxOk_leaf h_t_1024 (hf_le 22 rfl)) rfl)
  have h_t_1034 : ∃ v, exactVal env M₀ t_1034 = some v ∧ FP.ofVal .fp32 v = some (fExt 14) := hw0_leaf_14
  have h_t_1042 : ∃ v, exactVal env M₀ t_1042 = some v ∧ FP.ofVal .fp32 v = some (fExt 30) := hw0_leaf_15
  have h_t_1043 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1073758208 t_1043 := (maxOk_max (bc := 1073758208) (maxOk_leaf h_t_1034 (hf_le 14 rfl)) (maxOk_leaf h_t_1042 (hf_le 30 rfl)) rfl)
  have h_t_1044 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1077952576 t_1044 := (maxOk_max (bc := 1077952576) h_t_1025 h_t_1043 rfl)
  have h_t_1045 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1145324612 t_1045 := (maxOk_max (bc := 1145324612) h_t_1009 h_t_1044 rfl)
  have h_t_1046 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1431655765 t_1046 := (maxOk_max (bc := 1431655765) h_t_974 h_t_1045 rfl)
  have h_t_1052 : ∃ v, exactVal env M₀ t_1052 = some v ∧ FP.ofVal .fp32 v = some (fExt 1) := hw0_leaf_16
  have h_t_1058 : ∃ v, exactVal env M₀ t_1058 = some v ∧ FP.ofVal .fp32 v = some (fExt 17) := hw0_leaf_17
  have h_t_1059 : MaxOk env M₀ fExt (m : ExtReal ℝ) 131074 t_1059 := (maxOk_max (bc := 131074) (maxOk_leaf h_t_1052 (hf_le 1 rfl)) (maxOk_leaf h_t_1058 (hf_le 17 rfl)) rfl)
  have h_t_1065 : ∃ v, exactVal env M₀ t_1065 = some v ∧ FP.ofVal .fp32 v = some (fExt 9) := hw0_leaf_18
  have h_t_1071 : ∃ v, exactVal env M₀ t_1071 = some v ∧ FP.ofVal .fp32 v = some (fExt 25) := hw0_leaf_19
  have h_t_1072 : MaxOk env M₀ fExt (m : ExtReal ℝ) 33554944 t_1072 := (maxOk_max (bc := 33554944) (maxOk_leaf h_t_1065 (hf_le 9 rfl)) (maxOk_leaf h_t_1071 (hf_le 25 rfl)) rfl)
  have h_t_1073 : MaxOk env M₀ fExt (m : ExtReal ℝ) 33686018 t_1073 := (maxOk_max (bc := 33686018) h_t_1059 h_t_1072 rfl)
  have h_t_1079 : ∃ v, exactVal env M₀ t_1079 = some v ∧ FP.ofVal .fp32 v = some (fExt 5) := hw0_leaf_20
  have h_t_1085 : ∃ v, exactVal env M₀ t_1085 = some v ∧ FP.ofVal .fp32 v = some (fExt 21) := hw0_leaf_21
  have h_t_1086 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2097184 t_1086 := (maxOk_max (bc := 2097184) (maxOk_leaf h_t_1079 (hf_le 5 rfl)) (maxOk_leaf h_t_1085 (hf_le 21 rfl)) rfl)
  have h_t_1092 : ∃ v, exactVal env M₀ t_1092 = some v ∧ FP.ofVal .fp32 v = some (fExt 13) := hw0_leaf_22
  have h_t_1098 : ∃ v, exactVal env M₀ t_1098 = some v ∧ FP.ofVal .fp32 v = some (fExt 29) := hw0_leaf_23
  have h_t_1099 : MaxOk env M₀ fExt (m : ExtReal ℝ) 536879104 t_1099 := (maxOk_max (bc := 536879104) (maxOk_leaf h_t_1092 (hf_le 13 rfl)) (maxOk_leaf h_t_1098 (hf_le 29 rfl)) rfl)
  have h_t_1100 : MaxOk env M₀ fExt (m : ExtReal ℝ) 538976288 t_1100 := (maxOk_max (bc := 538976288) h_t_1086 h_t_1099 rfl)
  have h_t_1101 : MaxOk env M₀ fExt (m : ExtReal ℝ) 572662306 t_1101 := (maxOk_max (bc := 572662306) h_t_1073 h_t_1100 rfl)
  have h_t_1107 : ∃ v, exactVal env M₀ t_1107 = some v ∧ FP.ofVal .fp32 v = some (fExt 3) := hw0_leaf_24
  have h_t_1113 : ∃ v, exactVal env M₀ t_1113 = some v ∧ FP.ofVal .fp32 v = some (fExt 19) := hw0_leaf_25
  have h_t_1114 : MaxOk env M₀ fExt (m : ExtReal ℝ) 524296 t_1114 := (maxOk_max (bc := 524296) (maxOk_leaf h_t_1107 (hf_le 3 rfl)) (maxOk_leaf h_t_1113 (hf_le 19 rfl)) rfl)
  have h_t_1120 : ∃ v, exactVal env M₀ t_1120 = some v ∧ FP.ofVal .fp32 v = some (fExt 11) := hw0_leaf_26
  have h_t_1126 : ∃ v, exactVal env M₀ t_1126 = some v ∧ FP.ofVal .fp32 v = some (fExt 27) := hw0_leaf_27
  have h_t_1127 : MaxOk env M₀ fExt (m : ExtReal ℝ) 134219776 t_1127 := (maxOk_max (bc := 134219776) (maxOk_leaf h_t_1120 (hf_le 11 rfl)) (maxOk_leaf h_t_1126 (hf_le 27 rfl)) rfl)
  have h_t_1128 : MaxOk env M₀ fExt (m : ExtReal ℝ) 134744072 t_1128 := (maxOk_max (bc := 134744072) h_t_1114 h_t_1127 rfl)
  have h_t_1134 : ∃ v, exactVal env M₀ t_1134 = some v ∧ FP.ofVal .fp32 v = some (fExt 7) := hw0_leaf_28
  have h_t_1140 : ∃ v, exactVal env M₀ t_1140 = some v ∧ FP.ofVal .fp32 v = some (fExt 23) := hw0_leaf_29
  have h_t_1141 : MaxOk env M₀ fExt (m : ExtReal ℝ) 8388736 t_1141 := (maxOk_max (bc := 8388736) (maxOk_leaf h_t_1134 (hf_le 7 rfl)) (maxOk_leaf h_t_1140 (hf_le 23 rfl)) rfl)
  have h_t_1147 : ∃ v, exactVal env M₀ t_1147 = some v ∧ FP.ofVal .fp32 v = some (fExt 15) := hw0_leaf_30
  have h_t_1153 : ∃ v, exactVal env M₀ t_1153 = some v ∧ FP.ofVal .fp32 v = some (fExt 31) := hw0_leaf_31
  have h_t_1154 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2147516416 t_1154 := (maxOk_max (bc := 2147516416) (maxOk_leaf h_t_1147 (hf_le 15 rfl)) (maxOk_leaf h_t_1153 (hf_le 31 rfl)) rfl)
  have h_t_1155 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2155905152 t_1155 := (maxOk_max (bc := 2155905152) h_t_1141 h_t_1154 rfl)
  have h_t_1156 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2290649224 t_1156 := (maxOk_max (bc := 2290649224) h_t_1128 h_t_1155 rfl)
  have h_t_1157 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2863311530 t_1157 := (maxOk_max (bc := 2863311530) h_t_1101 h_t_1156 rfl)
  have h_t_1158 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1158 := (maxOk_max (bc := 4294967295) h_t_1046 h_t_1157 rfl)
  have h_t_1159 : ∃ v, exactVal env M₀ t_1159 = some v ∧ FP.ofVal .fp32 v = some (m : ExtReal ℝ) := (maxOk_msafe_fin (M := 32) h_t_1158 hf_att rfl)
  have h_t_1160 : MaxOk env M₀ fExt (m : ExtReal ℝ) 65537 t_1160 := (maxOk_max (bc := 65537) (maxOk_leaf h_t_908 (hf_le 16 rfl)) (maxOk_leaf h_t_895 (hf_le 0 rfl)) rfl)
  have h_t_1161 : MaxOk env M₀ fExt (m : ExtReal ℝ) 16777472 t_1161 := (maxOk_max (bc := 16777472) (maxOk_leaf h_t_931 (hf_le 24 rfl)) (maxOk_leaf h_t_922 (hf_le 8 rfl)) rfl)
  have h_t_1162 : MaxOk env M₀ fExt (m : ExtReal ℝ) 16843009 t_1162 := (maxOk_max (bc := 16843009) h_t_1160 h_t_1161 rfl)
  have h_t_1163 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1048592 t_1163 := (maxOk_max (bc := 1048592) (maxOk_leaf h_t_952 (hf_le 20 rfl)) (maxOk_leaf h_t_946 (hf_le 4 rfl)) rfl)
  have h_t_1164 : MaxOk env M₀ fExt (m : ExtReal ℝ) 268439552 t_1164 := (maxOk_max (bc := 268439552) (maxOk_leaf h_t_971 (hf_le 28 rfl)) (maxOk_leaf h_t_962 (hf_le 12 rfl)) rfl)
  have h_t_1165 : MaxOk env M₀ fExt (m : ExtReal ℝ) 269488144 t_1165 := (maxOk_max (bc := 269488144) h_t_1163 h_t_1164 rfl)
  have h_t_1166 : MaxOk env M₀ fExt (m : ExtReal ℝ) 286331153 t_1166 := (maxOk_max (bc := 286331153) h_t_1162 h_t_1165 rfl)
  have h_t_1167 : MaxOk env M₀ fExt (m : ExtReal ℝ) 262148 t_1167 := (maxOk_max (bc := 262148) (maxOk_leaf h_t_993 (hf_le 18 rfl)) (maxOk_leaf h_t_987 (hf_le 2 rfl)) rfl)
  have h_t_1168 : MaxOk env M₀ fExt (m : ExtReal ℝ) 67109888 t_1168 := (maxOk_max (bc := 67109888) (maxOk_leaf h_t_1007 (hf_le 26 rfl)) (maxOk_leaf h_t_1001 (hf_le 10 rfl)) rfl)
  have h_t_1169 : MaxOk env M₀ fExt (m : ExtReal ℝ) 67372036 t_1169 := (maxOk_max (bc := 67372036) h_t_1167 h_t_1168 rfl)
  have h_t_1170 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4194368 t_1170 := (maxOk_max (bc := 4194368) (maxOk_leaf h_t_1024 (hf_le 22 rfl)) (maxOk_leaf h_t_1018 (hf_le 6 rfl)) rfl)
  have h_t_1171 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1073758208 t_1171 := (maxOk_max (bc := 1073758208) (maxOk_leaf h_t_1042 (hf_le 30 rfl)) (maxOk_leaf h_t_1034 (hf_le 14 rfl)) rfl)
  have h_t_1172 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1077952576 t_1172 := (maxOk_max (bc := 1077952576) h_t_1170 h_t_1171 rfl)
  have h_t_1173 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1145324612 t_1173 := (maxOk_max (bc := 1145324612) h_t_1169 h_t_1172 rfl)
  have h_t_1174 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1431655765 t_1174 := (maxOk_max (bc := 1431655765) h_t_1166 h_t_1173 rfl)
  have h_t_1175 : MaxOk env M₀ fExt (m : ExtReal ℝ) 131074 t_1175 := (maxOk_max (bc := 131074) (maxOk_leaf h_t_1058 (hf_le 17 rfl)) (maxOk_leaf h_t_1052 (hf_le 1 rfl)) rfl)
  have h_t_1176 : MaxOk env M₀ fExt (m : ExtReal ℝ) 33554944 t_1176 := (maxOk_max (bc := 33554944) (maxOk_leaf h_t_1071 (hf_le 25 rfl)) (maxOk_leaf h_t_1065 (hf_le 9 rfl)) rfl)
  have h_t_1177 : MaxOk env M₀ fExt (m : ExtReal ℝ) 33686018 t_1177 := (maxOk_max (bc := 33686018) h_t_1175 h_t_1176 rfl)
  have h_t_1178 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2097184 t_1178 := (maxOk_max (bc := 2097184) (maxOk_leaf h_t_1085 (hf_le 21 rfl)) (maxOk_leaf h_t_1079 (hf_le 5 rfl)) rfl)
  have h_t_1179 : MaxOk env M₀ fExt (m : ExtReal ℝ) 536879104 t_1179 := (maxOk_max (bc := 536879104) (maxOk_leaf h_t_1098 (hf_le 29 rfl)) (maxOk_leaf h_t_1092 (hf_le 13 rfl)) rfl)
  have h_t_1180 : MaxOk env M₀ fExt (m : ExtReal ℝ) 538976288 t_1180 := (maxOk_max (bc := 538976288) h_t_1178 h_t_1179 rfl)
  have h_t_1181 : MaxOk env M₀ fExt (m : ExtReal ℝ) 572662306 t_1181 := (maxOk_max (bc := 572662306) h_t_1177 h_t_1180 rfl)
  have h_t_1182 : MaxOk env M₀ fExt (m : ExtReal ℝ) 524296 t_1182 := (maxOk_max (bc := 524296) (maxOk_leaf h_t_1113 (hf_le 19 rfl)) (maxOk_leaf h_t_1107 (hf_le 3 rfl)) rfl)
  have h_t_1183 : MaxOk env M₀ fExt (m : ExtReal ℝ) 134219776 t_1183 := (maxOk_max (bc := 134219776) (maxOk_leaf h_t_1126 (hf_le 27 rfl)) (maxOk_leaf h_t_1120 (hf_le 11 rfl)) rfl)
  have h_t_1184 : MaxOk env M₀ fExt (m : ExtReal ℝ) 134744072 t_1184 := (maxOk_max (bc := 134744072) h_t_1182 h_t_1183 rfl)
  have h_t_1185 : MaxOk env M₀ fExt (m : ExtReal ℝ) 8388736 t_1185 := (maxOk_max (bc := 8388736) (maxOk_leaf h_t_1140 (hf_le 23 rfl)) (maxOk_leaf h_t_1134 (hf_le 7 rfl)) rfl)
  have h_t_1186 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2147516416 t_1186 := (maxOk_max (bc := 2147516416) (maxOk_leaf h_t_1153 (hf_le 31 rfl)) (maxOk_leaf h_t_1147 (hf_le 15 rfl)) rfl)
  have h_t_1187 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2155905152 t_1187 := (maxOk_max (bc := 2155905152) h_t_1185 h_t_1186 rfl)
  have h_t_1188 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2290649224 t_1188 := (maxOk_max (bc := 2290649224) h_t_1184 h_t_1187 rfl)
  have h_t_1189 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2863311530 t_1189 := (maxOk_max (bc := 2863311530) h_t_1181 h_t_1188 rfl)
  have h_t_1190 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1190 := (maxOk_max (bc := 4294967295) h_t_1174 h_t_1189 rfl)
  have h_t_1191 : MaxOk env M₀ fExt (m : ExtReal ℝ) 16843009 t_1191 := (maxOk_max (bc := 16843009) h_t_932 h_t_909 rfl)
  have h_t_1192 : MaxOk env M₀ fExt (m : ExtReal ℝ) 269488144 t_1192 := (maxOk_max (bc := 269488144) h_t_972 h_t_953 rfl)
  have h_t_1193 : MaxOk env M₀ fExt (m : ExtReal ℝ) 286331153 t_1193 := (maxOk_max (bc := 286331153) h_t_1191 h_t_1192 rfl)
  have h_t_1194 : MaxOk env M₀ fExt (m : ExtReal ℝ) 67372036 t_1194 := (maxOk_max (bc := 67372036) h_t_1008 h_t_994 rfl)
  have h_t_1195 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1077952576 t_1195 := (maxOk_max (bc := 1077952576) h_t_1043 h_t_1025 rfl)
  have h_t_1196 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1145324612 t_1196 := (maxOk_max (bc := 1145324612) h_t_1194 h_t_1195 rfl)
  have h_t_1197 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1431655765 t_1197 := (maxOk_max (bc := 1431655765) h_t_1193 h_t_1196 rfl)
  have h_t_1198 : MaxOk env M₀ fExt (m : ExtReal ℝ) 33686018 t_1198 := (maxOk_max (bc := 33686018) h_t_1072 h_t_1059 rfl)
  have h_t_1199 : MaxOk env M₀ fExt (m : ExtReal ℝ) 538976288 t_1199 := (maxOk_max (bc := 538976288) h_t_1099 h_t_1086 rfl)
  have h_t_1200 : MaxOk env M₀ fExt (m : ExtReal ℝ) 572662306 t_1200 := (maxOk_max (bc := 572662306) h_t_1198 h_t_1199 rfl)
  have h_t_1201 : MaxOk env M₀ fExt (m : ExtReal ℝ) 134744072 t_1201 := (maxOk_max (bc := 134744072) h_t_1127 h_t_1114 rfl)
  have h_t_1202 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2155905152 t_1202 := (maxOk_max (bc := 2155905152) h_t_1154 h_t_1141 rfl)
  clear h_t_1158 h_t_909 h_t_932 h_t_953 h_t_972 h_t_994 h_t_1008 h_t_1025 h_t_1043 h_t_1059 h_t_1072 h_t_1086 h_t_1099 h_t_1114 h_t_1127 h_t_1141 h_t_1154
  have h_t_1203 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2290649224 t_1203 := (maxOk_max (bc := 2290649224) h_t_1201 h_t_1202 rfl)
  have h_t_1204 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2863311530 t_1204 := (maxOk_max (bc := 2863311530) h_t_1200 h_t_1203 rfl)
  have h_t_1205 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1205 := (maxOk_max (bc := 4294967295) h_t_1197 h_t_1204 rfl)
  have h_t_1206 : MaxOk env M₀ fExt (m : ExtReal ℝ) 16843009 t_1206 := (maxOk_max (bc := 16843009) h_t_1161 h_t_1160 rfl)
  have h_t_1207 : MaxOk env M₀ fExt (m : ExtReal ℝ) 269488144 t_1207 := (maxOk_max (bc := 269488144) h_t_1164 h_t_1163 rfl)
  have h_t_1208 : MaxOk env M₀ fExt (m : ExtReal ℝ) 286331153 t_1208 := (maxOk_max (bc := 286331153) h_t_1206 h_t_1207 rfl)
  have h_t_1209 : MaxOk env M₀ fExt (m : ExtReal ℝ) 67372036 t_1209 := (maxOk_max (bc := 67372036) h_t_1168 h_t_1167 rfl)
  have h_t_1210 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1077952576 t_1210 := (maxOk_max (bc := 1077952576) h_t_1171 h_t_1170 rfl)
  have h_t_1211 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1145324612 t_1211 := (maxOk_max (bc := 1145324612) h_t_1209 h_t_1210 rfl)
  have h_t_1212 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1431655765 t_1212 := (maxOk_max (bc := 1431655765) h_t_1208 h_t_1211 rfl)
  have h_t_1213 : MaxOk env M₀ fExt (m : ExtReal ℝ) 33686018 t_1213 := (maxOk_max (bc := 33686018) h_t_1176 h_t_1175 rfl)
  have h_t_1214 : MaxOk env M₀ fExt (m : ExtReal ℝ) 538976288 t_1214 := (maxOk_max (bc := 538976288) h_t_1179 h_t_1178 rfl)
  have h_t_1215 : MaxOk env M₀ fExt (m : ExtReal ℝ) 572662306 t_1215 := (maxOk_max (bc := 572662306) h_t_1213 h_t_1214 rfl)
  have h_t_1216 : MaxOk env M₀ fExt (m : ExtReal ℝ) 134744072 t_1216 := (maxOk_max (bc := 134744072) h_t_1183 h_t_1182 rfl)
  have h_t_1217 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2155905152 t_1217 := (maxOk_max (bc := 2155905152) h_t_1186 h_t_1185 rfl)
  clear h_t_1160 h_t_1161 h_t_1163 h_t_1164 h_t_1167 h_t_1168 h_t_1170 h_t_1171 h_t_1175 h_t_1176 h_t_1178 h_t_1179 h_t_1182 h_t_1183 h_t_1185 h_t_1186
  have h_t_1218 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2290649224 t_1218 := (maxOk_max (bc := 2290649224) h_t_1216 h_t_1217 rfl)
  have h_t_1219 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2863311530 t_1219 := (maxOk_max (bc := 2863311530) h_t_1215 h_t_1218 rfl)
  have h_t_1220 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1220 := (maxOk_max (bc := 4294967295) h_t_1212 h_t_1219 rfl)
  have h_t_1221 : MaxOk env M₀ fExt (m : ExtReal ℝ) 286331153 t_1221 := (maxOk_max (bc := 286331153) h_t_973 h_t_933 rfl)
  have h_t_1222 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1145324612 t_1222 := (maxOk_max (bc := 1145324612) h_t_1044 h_t_1009 rfl)
  have h_t_1223 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1431655765 t_1223 := (maxOk_max (bc := 1431655765) h_t_1221 h_t_1222 rfl)
  have h_t_1224 : MaxOk env M₀ fExt (m : ExtReal ℝ) 572662306 t_1224 := (maxOk_max (bc := 572662306) h_t_1100 h_t_1073 rfl)
  have h_t_1225 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2290649224 t_1225 := (maxOk_max (bc := 2290649224) h_t_1155 h_t_1128 rfl)
  have h_t_1226 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2863311530 t_1226 := (maxOk_max (bc := 2863311530) h_t_1224 h_t_1225 rfl)
  have h_t_1227 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1227 := (maxOk_max (bc := 4294967295) h_t_1223 h_t_1226 rfl)
  have h_t_1228 : MaxOk env M₀ fExt (m : ExtReal ℝ) 286331153 t_1228 := (maxOk_max (bc := 286331153) h_t_1165 h_t_1162 rfl)
  have h_t_1229 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1145324612 t_1229 := (maxOk_max (bc := 1145324612) h_t_1172 h_t_1169 rfl)
  have h_t_1230 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1431655765 t_1230 := (maxOk_max (bc := 1431655765) h_t_1228 h_t_1229 rfl)
  have h_t_1231 : MaxOk env M₀ fExt (m : ExtReal ℝ) 572662306 t_1231 := (maxOk_max (bc := 572662306) h_t_1180 h_t_1177 rfl)
  have h_t_1232 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2290649224 t_1232 := (maxOk_max (bc := 2290649224) h_t_1187 h_t_1184 rfl)
  clear h_t_933 h_t_973 h_t_1009 h_t_1044 h_t_1073 h_t_1100 h_t_1128 h_t_1155 h_t_1162 h_t_1165 h_t_1169 h_t_1172 h_t_1177 h_t_1180 h_t_1184 h_t_1187
  have h_t_1233 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2863311530 t_1233 := (maxOk_max (bc := 2863311530) h_t_1231 h_t_1232 rfl)
  have h_t_1234 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1234 := (maxOk_max (bc := 4294967295) h_t_1230 h_t_1233 rfl)
  have h_t_1235 : MaxOk env M₀ fExt (m : ExtReal ℝ) 286331153 t_1235 := (maxOk_max (bc := 286331153) h_t_1192 h_t_1191 rfl)
  have h_t_1236 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1145324612 t_1236 := (maxOk_max (bc := 1145324612) h_t_1195 h_t_1194 rfl)
  have h_t_1237 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1431655765 t_1237 := (maxOk_max (bc := 1431655765) h_t_1235 h_t_1236 rfl)
  have h_t_1238 : MaxOk env M₀ fExt (m : ExtReal ℝ) 572662306 t_1238 := (maxOk_max (bc := 572662306) h_t_1199 h_t_1198 rfl)
  have h_t_1239 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2290649224 t_1239 := (maxOk_max (bc := 2290649224) h_t_1202 h_t_1201 rfl)
  have h_t_1240 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2863311530 t_1240 := (maxOk_max (bc := 2863311530) h_t_1238 h_t_1239 rfl)
  have h_t_1241 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1241 := (maxOk_max (bc := 4294967295) h_t_1237 h_t_1240 rfl)
  have h_t_1242 : MaxOk env M₀ fExt (m : ExtReal ℝ) 286331153 t_1242 := (maxOk_max (bc := 286331153) h_t_1207 h_t_1206 rfl)
  have h_t_1243 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1145324612 t_1243 := (maxOk_max (bc := 1145324612) h_t_1210 h_t_1209 rfl)
  have h_t_1244 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1431655765 t_1244 := (maxOk_max (bc := 1431655765) h_t_1242 h_t_1243 rfl)
  have h_t_1245 : MaxOk env M₀ fExt (m : ExtReal ℝ) 572662306 t_1245 := (maxOk_max (bc := 572662306) h_t_1214 h_t_1213 rfl)
  have h_t_1246 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2290649224 t_1246 := (maxOk_max (bc := 2290649224) h_t_1217 h_t_1216 rfl)
  clear h_t_1191 h_t_1192 h_t_1194 h_t_1195 h_t_1198 h_t_1199 h_t_1201 h_t_1202 h_t_1206 h_t_1207 h_t_1209 h_t_1210 h_t_1213 h_t_1214 h_t_1216 h_t_1217
  have h_t_1247 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2863311530 t_1247 := (maxOk_max (bc := 2863311530) h_t_1245 h_t_1246 rfl)
  have h_t_1248 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1248 := (maxOk_max (bc := 4294967295) h_t_1244 h_t_1247 rfl)
  have h_t_1249 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1431655765 t_1249 := (maxOk_max (bc := 1431655765) h_t_1045 h_t_974 rfl)
  have h_t_1250 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2863311530 t_1250 := (maxOk_max (bc := 2863311530) h_t_1156 h_t_1101 rfl)
  have h_t_1251 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1251 := (maxOk_max (bc := 4294967295) h_t_1249 h_t_1250 rfl)
  have h_t_1252 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1431655765 t_1252 := (maxOk_max (bc := 1431655765) h_t_1173 h_t_1166 rfl)
  have h_t_1253 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2863311530 t_1253 := (maxOk_max (bc := 2863311530) h_t_1188 h_t_1181 rfl)
  have h_t_1254 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1254 := (maxOk_max (bc := 4294967295) h_t_1252 h_t_1253 rfl)
  have h_t_1255 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1431655765 t_1255 := (maxOk_max (bc := 1431655765) h_t_1196 h_t_1193 rfl)
  have h_t_1256 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2863311530 t_1256 := (maxOk_max (bc := 2863311530) h_t_1203 h_t_1200 rfl)
  have h_t_1257 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1257 := (maxOk_max (bc := 4294967295) h_t_1255 h_t_1256 rfl)
  have h_t_1258 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1431655765 t_1258 := (maxOk_max (bc := 1431655765) h_t_1211 h_t_1208 rfl)
  have h_t_1259 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2863311530 t_1259 := (maxOk_max (bc := 2863311530) h_t_1218 h_t_1215 rfl)
  clear h_t_974 h_t_1045 h_t_1101 h_t_1156 h_t_1166 h_t_1173 h_t_1181 h_t_1188 h_t_1193 h_t_1196 h_t_1200 h_t_1203 h_t_1208 h_t_1211 h_t_1215 h_t_1218
  have h_t_1260 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1260 := (maxOk_max (bc := 4294967295) h_t_1258 h_t_1259 rfl)
  have h_t_1261 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1431655765 t_1261 := (maxOk_max (bc := 1431655765) h_t_1222 h_t_1221 rfl)
  have h_t_1262 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2863311530 t_1262 := (maxOk_max (bc := 2863311530) h_t_1225 h_t_1224 rfl)
  have h_t_1263 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1263 := (maxOk_max (bc := 4294967295) h_t_1261 h_t_1262 rfl)
  have h_t_1264 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1431655765 t_1264 := (maxOk_max (bc := 1431655765) h_t_1229 h_t_1228 rfl)
  have h_t_1265 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2863311530 t_1265 := (maxOk_max (bc := 2863311530) h_t_1232 h_t_1231 rfl)
  have h_t_1266 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1266 := (maxOk_max (bc := 4294967295) h_t_1264 h_t_1265 rfl)
  have h_t_1267 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1431655765 t_1267 := (maxOk_max (bc := 1431655765) h_t_1236 h_t_1235 rfl)
  have h_t_1268 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2863311530 t_1268 := (maxOk_max (bc := 2863311530) h_t_1239 h_t_1238 rfl)
  have h_t_1269 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1269 := (maxOk_max (bc := 4294967295) h_t_1267 h_t_1268 rfl)
  have h_t_1270 : MaxOk env M₀ fExt (m : ExtReal ℝ) 1431655765 t_1270 := (maxOk_max (bc := 1431655765) h_t_1243 h_t_1242 rfl)
  have h_t_1271 : MaxOk env M₀ fExt (m : ExtReal ℝ) 2863311530 t_1271 := (maxOk_max (bc := 2863311530) h_t_1246 h_t_1245 rfl)
  clear h_t_1221 h_t_1222 h_t_1224 h_t_1225 h_t_1228 h_t_1229 h_t_1231 h_t_1232 h_t_1235 h_t_1236 h_t_1238 h_t_1239 h_t_1242 h_t_1243 h_t_1245 h_t_1246
  have h_t_1272 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1272 := (maxOk_max (bc := 4294967295) h_t_1270 h_t_1271 rfl)
  have h_t_1273 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1273 := (maxOk_max (bc := 4294967295) h_t_1157 h_t_1046 rfl)
  have h_t_1274 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1274 := (maxOk_max (bc := 4294967295) h_t_1189 h_t_1174 rfl)
  have h_t_1275 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1275 := (maxOk_max (bc := 4294967295) h_t_1204 h_t_1197 rfl)
  have h_t_1276 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1276 := (maxOk_max (bc := 4294967295) h_t_1219 h_t_1212 rfl)
  have h_t_1277 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1277 := (maxOk_max (bc := 4294967295) h_t_1226 h_t_1223 rfl)
  have h_t_1278 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1278 := (maxOk_max (bc := 4294967295) h_t_1233 h_t_1230 rfl)
  have h_t_1279 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1279 := (maxOk_max (bc := 4294967295) h_t_1240 h_t_1237 rfl)
  have h_t_1280 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1280 := (maxOk_max (bc := 4294967295) h_t_1247 h_t_1244 rfl)
  clear h_t_1046 h_t_1157 h_t_1174 h_t_1189 h_t_1197 h_t_1204 h_t_1212 h_t_1219 h_t_1223 h_t_1226 h_t_1230 h_t_1233 h_t_1237 h_t_1240 h_t_1244 h_t_1247
  have h_t_1281 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1281 := (maxOk_max (bc := 4294967295) h_t_1250 h_t_1249 rfl)
  have h_t_1282 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1282 := (maxOk_max (bc := 4294967295) h_t_1253 h_t_1252 rfl)
  have h_t_1283 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1283 := (maxOk_max (bc := 4294967295) h_t_1256 h_t_1255 rfl)
  have h_t_1284 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1284 := (maxOk_max (bc := 4294967295) h_t_1259 h_t_1258 rfl)
  have h_t_1285 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1285 := (maxOk_max (bc := 4294967295) h_t_1262 h_t_1261 rfl)
  have h_t_1286 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1286 := (maxOk_max (bc := 4294967295) h_t_1265 h_t_1264 rfl)
  have h_t_1287 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1287 := (maxOk_max (bc := 4294967295) h_t_1268 h_t_1267 rfl)
  have h_t_1288 : MaxOk env M₀ fExt (m : ExtReal ℝ) 4294967295 t_1288 := (maxOk_max (bc := 4294967295) h_t_1271 h_t_1270 rfl)
  clear h_t_1249 h_t_1250 h_t_1252 h_t_1253 h_t_1255 h_t_1256 h_t_1258 h_t_1259 h_t_1261 h_t_1262 h_t_1264 h_t_1265 h_t_1267 h_t_1268 h_t_1270 h_t_1271
  have h_t_1289 : SumOk env M₀ 32 gExp 4294967295 t_1289 := (sumOk_add (bc := 4294967295) (sumOk_add (bc := 1431655765) (sumOk_add (bc := 286331153) (sumOk_add (bc := 16843009) (sumOk_add (bc := 65537) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 0) rfl h_t_895 h_t_1159) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 16) rfl h_t_908 (maxOk_msafe_fin (M := 32) h_t_1190 hf_att rfl)) rfl rfl) (sumOk_add (bc := 16777472) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 8) rfl h_t_922 (maxOk_msafe_fin (M := 32) h_t_1205 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 24) rfl h_t_931 (maxOk_msafe_fin (M := 32) h_t_1220 hf_att rfl)) rfl rfl) rfl rfl) (sumOk_add (bc := 269488144) (sumOk_add (bc := 1048592) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 4) rfl h_t_946 (maxOk_msafe_fin (M := 32) h_t_1227 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 20) rfl h_t_952 (maxOk_msafe_fin (M := 32) h_t_1234 hf_att rfl)) rfl rfl) (sumOk_add (bc := 268439552) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 12) rfl h_t_962 (maxOk_msafe_fin (M := 32) h_t_1241 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 28) rfl h_t_971 (maxOk_msafe_fin (M := 32) h_t_1248 hf_att rfl)) rfl rfl) rfl rfl) rfl rfl) (sumOk_add (bc := 1145324612) (sumOk_add (bc := 67372036) (sumOk_add (bc := 262148) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 2) rfl h_t_987 (maxOk_msafe_fin (M := 32) h_t_1251 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 18) rfl h_t_993 (maxOk_msafe_fin (M := 32) h_t_1254 hf_att rfl)) rfl rfl) (sumOk_add (bc := 67109888) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 10) rfl h_t_1001 (maxOk_msafe_fin (M := 32) h_t_1257 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 26) rfl h_t_1007 (maxOk_msafe_fin (M := 32) h_t_1260 hf_att rfl)) rfl rfl) rfl rfl) (sumOk_add (bc := 1077952576) (sumOk_add (bc := 4194368) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 6) rfl h_t_1018 (maxOk_msafe_fin (M := 32) h_t_1263 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 22) rfl h_t_1024 (maxOk_msafe_fin (M := 32) h_t_1266 hf_att rfl)) rfl rfl) (sumOk_add (bc := 1073758208) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 14) rfl h_t_1034 (maxOk_msafe_fin (M := 32) h_t_1269 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 30) rfl h_t_1042 (maxOk_msafe_fin (M := 32) h_t_1272 hf_att rfl)) rfl rfl) rfl rfl) rfl rfl) rfl rfl) (sumOk_add (bc := 2863311530) (sumOk_add (bc := 572662306) (sumOk_add (bc := 33686018) (sumOk_add (bc := 131074) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 1) rfl h_t_1052 (maxOk_msafe_fin (M := 32) h_t_1273 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 17) rfl h_t_1058 (maxOk_msafe_fin (M := 32) h_t_1274 hf_att rfl)) rfl rfl) (sumOk_add (bc := 33554944) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 9) rfl h_t_1065 (maxOk_msafe_fin (M := 32) h_t_1275 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 25) rfl h_t_1071 (maxOk_msafe_fin (M := 32) h_t_1276 hf_att rfl)) rfl rfl) rfl rfl) (sumOk_add (bc := 538976288) (sumOk_add (bc := 2097184) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 5) rfl h_t_1079 (maxOk_msafe_fin (M := 32) h_t_1277 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 21) rfl h_t_1085 (maxOk_msafe_fin (M := 32) h_t_1278 hf_att rfl)) rfl rfl) (sumOk_add (bc := 536879104) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 13) rfl h_t_1092 (maxOk_msafe_fin (M := 32) h_t_1279 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 29) rfl h_t_1098 (maxOk_msafe_fin (M := 32) h_t_1280 hf_att rfl)) rfl rfl) rfl rfl) rfl rfl) (sumOk_add (bc := 2290649224) (sumOk_add (bc := 134744072) (sumOk_add (bc := 524296) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 3) rfl h_t_1107 (maxOk_msafe_fin (M := 32) h_t_1281 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 19) rfl h_t_1113 (maxOk_msafe_fin (M := 32) h_t_1282 hf_att rfl)) rfl rfl) (sumOk_add (bc := 134219776) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 11) rfl h_t_1120 (maxOk_msafe_fin (M := 32) h_t_1283 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 27) rfl h_t_1126 (maxOk_msafe_fin (M := 32) h_t_1284 hf_att rfl)) rfl rfl) rfl rfl) (sumOk_add (bc := 2155905152) (sumOk_add (bc := 8388736) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 7) rfl h_t_1134 (maxOk_msafe_fin (M := 32) h_t_1285 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 23) rfl h_t_1140 (maxOk_msafe_fin (M := 32) h_t_1286 hf_att rfl)) rfl rfl) (sumOk_add (bc := 2147516416) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 15) rfl h_t_1147 (maxOk_msafe_fin (M := 32) h_t_1287 hf_att rfl)) (sumOk_leaf_fin (f := fRow) (M := 32) (k := 31) rfl h_t_1153 (maxOk_msafe_fin (M := 32) h_t_1288 hf_att rfl)) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl)
  clear h_t_895 h_t_908 h_t_922 h_t_931 h_t_946 h_t_952 h_t_962 h_t_971 h_t_987 h_t_993 h_t_1001 h_t_1007 h_t_1018 h_t_1024 h_t_1034 h_t_1042 h_t_1052 h_t_1058 h_t_1065 h_t_1071 h_t_1079 h_t_1085 h_t_1092 h_t_1098 h_t_1107 h_t_1113 h_t_1120 h_t_1126 h_t_1134 h_t_1140 h_t_1147 h_t_1153 h_t_1190 h_t_1205 h_t_1220 h_t_1227 h_t_1234 h_t_1241 h_t_1248 h_t_1251 h_t_1254 h_t_1257 h_t_1260 h_t_1263 h_t_1266 h_t_1269 h_t_1272 h_t_1273 h_t_1274 h_t_1275 h_t_1276 h_t_1277 h_t_1278 h_t_1279 h_t_1280 h_t_1281 h_t_1282 h_t_1283 h_t_1284 h_t_1285 h_t_1286 h_t_1287 h_t_1288
  have hsum_raw := sumOk_range h_t_1289 rfl
  rw [sum_range_M_eq_keep i cf.hB cf.hH r cf.hNsplit.2 m] at hsum_raw
  obtain ⟨hS_pos, hlog_eq, _⟩ := logsumexp_shifted_eq (fun j => i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r) keep rfl hne m
  have hcmp := exactVal_fsetp_f32 .eq true hsum_raw (exactVal_const _ _ 0) rfl FP.ofVal_fp32_int_zero
  have hne0 : (((∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r) - m) : ℝ) : ExtReal ℝ)) ≠ ((0 : ℝ) : ExtReal ℝ) := by
    intro h; have := WithBot.coe_eq_coe.mp (WithTop.coe_eq_coe.mp h); linarith
  simp only [Cmp.eval, decide_eq_true_eq] at hcmp
  rw [if_neg hne0] at hcmp
  obtain ⟨vms, hvms, hfpms⟩ := h_t_1159
  dsimp only [t_1290]
  rw [exactVal_selp_false hcmp (by decide)]
  have hffma := exactVal_ffma_lg2_ln2_f32 (m := fMod) (m' := exMod) rfl hS_pos hsum_raw rfl hvms hfpms
  simpa [Spec.log, fp32Ln2, hlog_eq] using hffma

/-! ## 6. Exact `sLSE` Scale Reads for Main (`fd_0`) & Remainder (`rd_4`) Loops -/

set_option maxHeartbeats 8000000 in
private theorem eval_sc_rem
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t k : Nat}
    (cf : CoreFacts L M₀ sz i) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (ht : t < 128) (hk : k < sz.Nsplit % 4)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : asNumerics.ExactDefsRun env M₀) :
    have hr : 4 * cid.x + t / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    have hs_lt : 4 * (sz.Nsplit / 4) + k < sz.Nsplit := by omega
    exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ t_865 =
      some (.num .fp32 ((softmaxWeight i cf.hB cf.hH ⟨4 * cid.x + t / 32, hr⟩ ⟨4 * (sz.Nsplit / 4) + k, hs_lt⟩ : ℝ) : ExtReal ℝ)) := by
  intro hr hs_lt
  set envK := envAt env 0 (t : ℤ) (k : ℤ)
  set s_idx : Nat := 4 * (sz.Nsplit / 4) + k
  have hrd := exactVal_readOf (N := asNumerics) (d := rd_4) (tTerm := .var .tid) (kTerm := .var (.iter 0))
    (tv := (t : ℤ)) (kv := (k : ℤ)) hruns ((EnvGlobalAgree.refl env).envAt 0 t k)
    (List.mem_of_getElem? (i := 4) rfl)
    (by rw [exactVal_var]; simp [envK, envAt]) (by rw [exactVal_var]; simp [envK, envAt])
  dsimp only [rd_4] at hrd
  change exactVal envK M₀ (.app2 (.readOf 0 430 0) (.var .tid) (.var (.iter 0))) = _
  rw [hrd]
  have hcta := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envK) cf hcx (fun v hv hs hnt hni _ => by
    simp only [envK, envAt, hnt, hni 0, ↓reduceIte]
    rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
  have hchk_w4 : ((List.range 128).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t_813 == some ((4 * (t0 / 32) : Nat) : ℤ)) = true := by decide
  have hw4 := exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀)
    (fun v z hv => by split_ifs at hv with h; cases hv; rw [beq_iff_eq.mp h]; simp [envK, envAt])
    (fun _ _ h => by cases h) (beq_iff_eq.mp (List.all_eq_true.mp hchk_w4 t (List.mem_range.mpr ht)))
  have hbase_sp : exactVal envK M₀ (.app3 .selp t_819 (.const 0)
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) t_820 (.const 4))) =
      some (.int ((4 * (sz.Nsplit / 4) : Nat) : ℤ)) := by
    by_cases hlt4 : sz.Nsplit < 4
    · have h1 : exactVal envK M₀ t_819 = some (.int 1) := by simpa [hlt4] using hcta.2.2.2.2.2.2.2.1
      rw [exactVal_selp_true h1, exactVal_const]
      congr 2; omega
    · have h0 : exactVal envK M₀ t_819 = some (.int 0) := by simpa [hlt4] using hcta.2.2.2.2.2.2.2.1
      rw [exactVal_selp_false h0 (by decide)]
      have htm := hcta.2.2.2.2.2.2.2.2.1 (by omega)
      refine exactVal_ibin_s32 htm (exactVal_const envK M₀ 4) (Nat.cast_nonneg _) (by have := cf.hNsplit; omega) (by decide) (by decide) ?_
      simp only [IBin.eval, Option.map_some, Option.some.injEq]
      have hm : ((sz.Nsplit / 4 : Nat) : ℤ) * 4 = ((4 * (sz.Nsplit / 4) : Nat) : ℤ) := by push_cast; ring
      rw [hm, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)]
  have hmad := exactVal_madLo_s32 hbase_sp (exactVal_const envK M₀ 20) hw4
    (Nat.cast_nonneg _) (by have := cf.hNsplit; omega) (by decide) (by decide) (Nat.cast_nonneg _) (by omega) (by have := cf.hNsplit; omega)
  have hadd0 : exactVal envK M₀ (.app2 (.ibin .add { basic := .s, width := .w32 }) (.const 0) _) =
      some (.int (((4 * (sz.Nsplit / 4) : Nat) : ℤ) * 20 + ((4 * (t / 32) : Nat) : ℤ))) :=
    exactVal_ibin_s32 (exactVal_const envK M₀ 0) hmad (by decide) (by decide) (by omega) (by have := cf.hNsplit; omega) (by
      simp only [IBin.eval, zero_add, Option.map_some, Option.some.injEq]
      exact Int.emod_eq_of_lt (by omega) (by have := cf.hNsplit; omega))
  have hiter_k : exactVal envK M₀ (.var (.iter 0)) = some (.int (k : ℤ)) := by rw [exactVal_var]; simp [envK, envAt]
  have hk20 : exactVal envK M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 0)) (.const 20)) =
      some (.int ((20 * k : Nat) : ℤ)) :=
    exactVal_ibin_s32 hiter_k (exactVal_const envK M₀ 20) (Nat.cast_nonneg _) (by omega) (by decide) (by decide) (by
      simp only [IBin.eval, Option.map_some, Option.some.injEq]
      rw [show (k : ℤ) * 20 = ((20 * k : Nat) : ℤ) by push_cast; ring, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)])
  have haddr : exactVal envK M₀ t_821 = some (.int ((4 * (t / 32) + 20 * s_idx : Nat) : ℤ)) := by
    refine exactVal_ibin_s32 hadd0 hk20 (by omega) (by have := cf.hNsplit; omega) (Nat.cast_nonneg _) (by omega) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    have ha : ((4 * (sz.Nsplit / 4) : Nat) : ℤ) * 20 + ((4 * (t / 32) : Nat) : ℤ) + ((20 * k : Nat) : ℤ) =
        ((4 * (t / 32) + 20 * s_idx : Nat) : ℤ) := by dsimp [s_idx]; push_cast; ring
    rw [ha, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)]
  let ovAddr (w0 s0 : Nat) (x : SymTerm) : Option ℤ :=
    if symEq x t_821 then some ((4 * w0 + 20 * s0 : Nat) : ℤ) else none
  have hovA : ∀ x z, ovAddr (t / 32) s_idx x = some z → exactVal envK M₀ x = some (.int z) := by
    intro x z hx; dsimp only [ovAddr] at hx; split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact haddr
  have hchk_sr : ((List.range 4).all fun w0 => (List.range 32).all fun s0 =>
      (match evalPureIntOver (fun _ => none) (ovAddr w0 s0) t_825 with | some u => decide (0 ≤ u ∧ u < 2 ^ 31) | none => false) &&
      (evalPureIntOver (fun _ => none) (ovAddr w0 s0) t_826 == some (if s0 / 32 = 0 then 1 else 0)) &&
      (match evalPureIntOver (fun _ => none) (ovAddr w0 s0) t_829 with | some u => decide (0 ≤ u ∧ u < 2 ^ 31 ∧ (s0 / 32 = 0 → u = ((32 * w0 + s0 % 32 : Nat) : ℤ))) | none => false) &&
      (match evalPureIntOver (fun _ => none) (ovAddr w0 s0) (t_830) with | some v => decide (0 ≤ v ∧ v < 2 ^ 31 ∧ (s0 / 32 = 0 → v = (s0 : ℤ))) | none => false) &&
      (match evalPureIntOver (fun _ => none) (ovAddr w0 s0) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_829) (SymTerm.const 127)), evalPureIntOver (fun _ => none) (ovAddr w0 s0) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_829) (SymTerm.const 128)), evalPureIntOver (fun _ => none) (ovAddr w0 s0) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_830) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_829) (SymTerm.const 5)) (SymTerm.const 2))) (t_821)) with | some g, some l, some r => decide ((g = 0 ∨ g = 1) ∧ (l = 0 ∨ l = 1) ∧ (r = 0 ∨ r = 1) ∧ (s0 / 32 = 0 → g = 0 ∧ l = 1 ∧ r = 1) ∧ (s0 / 32 ≠ 0 → g = 1 ∨ l = 0 ∨ r = 0)) | _, _, _ => false)) = true := by decide
  have hsr_ok := List.all_eq_true.mp (List.all_eq_true.mp hchk_sr (t / 32) (List.mem_range.mpr (by omega))) s_idx (List.mem_range.mpr (by have := cf.hNsplit; omega))
  simp only [Bool.and_eq_true] at hsr_ok
  have htid_ex : exactVal envK M₀ (.var .tid) = some (.int (t : ℤ)) := by rw [exactVal_var]; simp [envK, envAt]
  have h444_ex : exactVal envK M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)) := by
    rw [exactVal_var]; simp only [envK, envAt, reduceCtorEq, ↓reduceIte]
    rw [hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_444]
  have htid_b : ∃ z, exactVal envK M₀ (.var .tid) = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ 63 := ⟨t, htid_ex, Nat.cast_nonneg _, by omega⟩
  have hlu_0 : ∃ z, exactVal envK M₀ t_825 = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ 63 := by
    have h0 := hsr_ok.1.1.1.1; cases hv : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) t_825 with | none => simp [hv] at h0 | some z =>
      simp only [hv, decide_eq_true_eq] at h0; exact ⟨z, exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hv, h0.1, by omega⟩
  have hlhit_0 : exactVal envK M₀ t_826 = some (.int (if s_idx / 32 = 0 then 1 else 0)) :=
    exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA (beq_iff_eq.mp hsr_ok.1.1.1.2)
  have hsu_0 : ∃ z, exactVal envK M₀ t_829 = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ 63 ∧ (s_idx / 32 = 0 → z = ((32 * (t / 32) + s_idx % 32 : Nat) : ℤ)) := by
    have h0 := hsr_ok.1.1.2; cases hv : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) t_829 with | none => simp [hv] at h0 | some z =>
      simp only [hv, decide_eq_true_eq] at h0; exact ⟨z, exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hv, h0.1, by omega, h0.2.2⟩
  have hsu_0_b : ∃ z, exactVal envK M₀ t_829 = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ 63 := let ⟨z, h1, h2, h3, _⟩ := hsu_0; ⟨z, h1, h2, h3⟩
  have hshit_0 : exactVal envK M₀ t_831 = some (.int (if s_idx / 32 = 0 then 1 else 0)) := by
    have hsp0 := hsr_ok.1.2; have hglr0 := hsr_ok.2
    cases hvs : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) (t_830) with | none => simp [hvs] at hsp0 | some vs =>
    simp only [hvs, decide_eq_true_eq] at hsp0
    have hsp_ev := exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hvs
    have hcmp := exactVal_setp_s32 (c := .ge) hsp_ev h444_ex hsp0.1 hsp0.2.1 (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
    cases hvg : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_829) (SymTerm.const 127)) with | none => simp [hvg] at hglr0 | some vg =>
    cases hvl : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_829) (SymTerm.const 128)) with | none => simp [hvg, hvl] at hglr0 | some vl =>
    cases hvr : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_830) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_829) (SymTerm.const 5)) (SymTerm.const 2))) (t_821)) with | none => simp [hvg, hvl, hvr] at hglr0 | some vr =>
    simp only [hvg, hvl, hvr, decide_eq_true_eq] at hglr0
    have hge := exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hvg
    have hle := exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hvl
    have hre := exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hvr
    by_cases hp : s_idx / 32 = 0
    · simp only [hp, ↓reduceIte]
      obtain ⟨rfl, rfl, rfl⟩ := hglr0.2.2.2.1 hp
      have hvs_eq : vs = (s_idx : ℤ) := hsp0.2.2 hp; subst hvs_eq
      simp only [Cmp.eval, decide_eq_true_eq, ge_iff_le] at hcmp; rw [if_neg (by omega)] at hcmp
      exact exactVal_sc_hit_one hge hcmp hle hre
    · simp only [hp, ↓reduceIte]
      exact exactVal_sc_hit_zero hge ⟨_, hcmp, by split_ifs <;> simp⟩ hle hre hglr0.1 hglr0.2.1 hglr0.2.2.1 (hglr0.2.2.2.2 hp)
  have hp0_lt : s_idx / 32 < 1 := by have := cf.hNsplit; omega
  have hp0 : s_idx / 32 = 0 := by omega
  have hlhit_0' : exactVal envK M₀ t_826 = some (.int 1) := by simpa [hp0] using hlhit_0
  have hleq_0 : ∃ z, exactVal envK M₀ t_827 = some (.int z) ∧ (z = 0 ∨ z = 1) := exactVal_pbin_and_01 (exactVal_setp_s64_01 hlu_0 htid_b) ⟨1, hlhit_0', Or.inr rfl⟩
  have hlor_0 : exactVal envK M₀ t_828 = some (.int 1) := exactVal_pbin_or_1l hlhit_0' hleq_0
  have hshit_0' : exactVal envK M₀ t_831 = some (.int 1) := by simpa [hp0] using hshit_0
  have hseq_0 : ∃ z, exactVal envK M₀ t_832 = some (.int z) ∧ (z = 0 ∨ z = 1) := exactVal_pbin_and_01 (exactVal_setp_s64_01 hsu_0_b htid_b) ⟨1, hshit_0', Or.inr rfl⟩
  have hsor_0 : exactVal envK M₀ t_833 = some (.int 1) := exactVal_pbin_or_1l hshit_0' hseq_0
  have hsor2_0 : exactVal envK M₀ t_834 = some (.int 1) := exactVal_pbin_or_1r ⟨0, exactVal_pbin_and_0r hseq_0 (exactVal_pnot_one hshit_0'), Or.inl rfl⟩ hshit_0'
  have hbr_0 : exactVal envK M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_828) (SymTerm.app1 (Fn1.pnot) (t_833))) = some (.int 0) := (exactVal_pbin_and_0r ⟨1, hlor_0, Or.inr rfl⟩ (exactVal_pnot_one hsor_0))
  have hbr_1 : exactVal envK M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_833) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (t_828)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_827) (SymTerm.app1 (Fn1.pnot) (t_826))) (t_834)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_826) (t_834))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_825) (t_829))))) = some (.int 1) := (exactVal_pbin_and_11 hsor_0 (exactVal_pbin_or_1r ⟨0, (exactVal_pnot_one hlor_0), Or.inl rfl⟩ (exactVal_pbin_or_1l (exactVal_pbin_or_1r ⟨0, (exactVal_pbin_and_0l (exactVal_pbin_and_0r hleq_0 (exactVal_pnot_one hlhit_0')) ⟨1, hsor2_0, Or.inr rfl⟩), Or.inl rfl⟩ (exactVal_pbin_and_11 hlhit_0' hsor2_0)) (exactVal_setp_s64_01 hlu_0 hsu_0_b))))
  rw [exactVal_selp_false hbr_0 (by decide), exactVal_selp_true hbr_1]
  have hu_eq : exactVal envK M₀ t_829 = some (.int ((32 * (t / 32) + s_idx % 32 : Nat) : ℤ)) := by
    obtain ⟨z, hz, _, _, heq⟩ := hsu_0; rw [heq hp0] at hz; exact hz
  have hrd_sc := exactVal_readOf (N := asNumerics) (d := rd_2) (tTerm := t_829) (kTerm := .var (.iter 0))
    (tv := ((32 * (t / 32) + s_idx % 32 : Nat) : ℤ)) (kv := (k : ℤ)) hruns
    ((EnvGlobalAgree.refl env).envAt 0 t k)
    (List.mem_of_getElem? (i := 2) rfl) hu_eq (by rw [exactVal_var]; simp [envK, envAt])
  dsimp only [rd_2] at hrd_sc
  rw [hrd_sc]
  have htv_lt : 32 * (t / 32) + s_idx % 32 < 128 := by omega
  have hsc_ev := eval_rd2_scale (tv := 32 * (t / 32) + s_idx % 32) (kv := (k : ℤ)) cf hcx hcy hcz htv_lt (by omega) hbase hruns
  dsimp only [rd_2] at hsc_ev
  rw [hsc_ev]
  refine congrArg2 (fun (a : Fin sz.Lq) (b : Fin sz.Nsplit) => some (Val.num .fp32 ((softmaxWeight i cf.hB cf.hH a b : ℝ) : ExtReal ℝ))) (Fin.ext ?_) (Fin.ext ?_) <;> (dsimp only; omega)

set_option maxHeartbeats 8000000 in
private theorem eval_fd0_scale
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t k p_idx : Nat}
    (cf : CoreFacts L M₀ sz i) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (ht : t < 128) (hk : k < sz.Nsplit / 4) (hp_idx : p_idx < 4)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : asNumerics.ExactDefsRun env M₀) :
    have hr : 4 * cid.x + t / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    have hs_lt : 4 * k + p_idx < sz.Nsplit := by omega
    exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀
      (.app3 (.familyReadOf 0 384 0) (.var .tid) (.var (.iter 0)) (.app2 .idxCons (.const p_idx) (.const 0))) =
      some (.num .fp32 ((softmaxWeight i cf.hB cf.hH ⟨4 * cid.x + t / 32, hr⟩ ⟨4 * k + p_idx, hs_lt⟩ : ℝ) : ExtReal ℝ)) := by
  intro hr hs_lt
  set s_idx : Nat := 4 * k + p_idx
  have hfr := exactVal_familyReadOf (N := asNumerics) (d := fd_0) (tTerm := .var .tid) (kTerm := .var (.iter 0))
    (idxTerm := .app2 .idxCons (.const p_idx) (.const 0)) (tv := (t : ℤ)) (kv := (k : ℤ)) (is := [(p_idx : ℤ)])
    hruns ((EnvGlobalAgree.refl env).envAt 0 t k) (List.mem_of_getElem? (i := 0) rfl)
    (by rw [exactVal_var]; simp [envAt]) (by rw [exactVal_var]; simp [envAt])
    (indexInts_singleton_const _ _) rfl
  dsimp only [fd_0] at hfr
  rw [hfr]
  set envF := envAtIndices env 0 (t : ℤ) (k : ℤ) fd_0.indices [(p_idx : ℤ)]
  change exactVal envF M₀ _ = _
  have henvF_def : envF = fun v => if v == Var.partIndex 384 0 then some (.int (p_idx : ℤ)) else envAt env 0 (t : ℤ) (k : ℤ) v :=
    envAtIndices_singleton env 0 (t : ℤ) (k : ℤ) (Var.partIndex 384 0) (p_idx : ℤ)
  have hchk_w4 : ((List.range 128).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t_813 == some ((4 * (t0 / 32) : Nat) : ℤ)) = true := by decide
  have hw4 := exactVal_of_evalPureIntOver (env := envF) (M₀ := M₀)
    (fun v z hv => by split_ifs at hv with h; cases hv; rw [beq_iff_eq.mp h, henvF_def]; simp [envAt])
    (fun _ _ h => by cases h) (beq_iff_eq.mp (List.all_eq_true.mp hchk_w4 t (List.mem_range.mpr ht)))
  have hiter_f : exactVal envF M₀ (.var (.iter 0)) = some (.int (k : ℤ)) := by rw [exactVal_var, henvF_def]; simp [envAt]
  have hk80 : exactVal envF M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 0)) (.const 80)) =
      some (.int ((80 * k : Nat) : ℤ)) :=
    exactVal_ibin_s32 hiter_f (exactVal_const envF M₀ 80)
      (Nat.cast_nonneg _) (by have := cf.hNsplit; omega) (by decide) (by decide) (by
        simp only [IBin.eval, Option.map_some, Option.some.injEq]
        rw [show (k : ℤ) * 80 = ((80 * k : Nat) : ℤ) by push_cast; ring, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)])
  have hadd1 := exactVal_ibin_s32 (op := .add) hw4 hk80 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
    (r := ((4 * (t / 32) + 80 * k : Nat) : ℤ)) (by
      simp only [IBin.eval, Option.map_some, Option.some.injEq]
      rw [show ((4 * (t / 32) : Nat) : ℤ) + ((80 * k : Nat) : ℤ) = ((4 * (t / 32) + 80 * k : Nat) : ℤ) by push_cast; ring,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)])
  have hp_var : exactVal envF M₀ (.var (Var.partIndex 384 0)) = some (.int (p_idx : ℤ)) := by
    rw [exactVal_var, henvF_def]; simp
  have hp20 : exactVal envF M₀ (.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (.var (Var.partIndex 384 0)) (.const 20)) =
      some (.int ((20 * p_idx : Nat) : ℤ)) := by
    refine exactVal_app2_int rfl hp_var (exactVal_const envF M₀ 20) ?_
    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
    rw [show (p_idx : ℤ) * 20 = ((20 * p_idx : Nat) : ℤ) by push_cast; ring, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  have haddr : exactVal envF M₀ t_835 = some (.int ((4 * (t / 32) + 20 * s_idx : Nat) : ℤ)) := by
    refine exactVal_app2_int rfl hadd1 hp20 ?_
    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
    have ha : ((4 * (t / 32) + 80 * k : Nat) : ℤ) + ((20 * p_idx : Nat) : ℤ) = ((4 * (t / 32) + 20 * s_idx : Nat) : ℤ) := by
      dsimp [s_idx]; push_cast; ring
    rw [ha, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)]
  let ovAddr (w0 s0 : Nat) (x : SymTerm) : Option ℤ :=
    if symEq x t_835 then some ((4 * w0 + 20 * s0 : Nat) : ℤ) else none
  have hovA : ∀ x z, ovAddr (t / 32) s_idx x = some z → exactVal envF M₀ x = some (.int z) := by
    intro x z hx; dsimp only [ovAddr] at hx; split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact haddr
  have hchk_sr : ((List.range 4).all fun w0 => (List.range 32).all fun s0 =>
      (match evalPureIntOver (fun _ => none) (ovAddr w0 s0) t_839 with | some u => decide (0 ≤ u ∧ u < 2 ^ 31) | none => false) &&
      (evalPureIntOver (fun _ => none) (ovAddr w0 s0) t_840 == some (if s0 / 32 = 0 then 1 else 0)) &&
      (match evalPureIntOver (fun _ => none) (ovAddr w0 s0) t_843 with | some u => decide (0 ≤ u ∧ u < 2 ^ 31 ∧ (s0 / 32 = 0 → u = ((32 * w0 + s0 % 32 : Nat) : ℤ))) | none => false) &&
      (match evalPureIntOver (fun _ => none) (ovAddr w0 s0) (t_844) with | some v => decide (0 ≤ v ∧ v < 2 ^ 31 ∧ (s0 / 32 = 0 → v = (s0 : ℤ))) | none => false) &&
      (match evalPureIntOver (fun _ => none) (ovAddr w0 s0) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_843) (SymTerm.const 127)), evalPureIntOver (fun _ => none) (ovAddr w0 s0) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_843) (SymTerm.const 128)), evalPureIntOver (fun _ => none) (ovAddr w0 s0) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_844) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_843) (SymTerm.const 5)) (SymTerm.const 2))) (t_835)) with | some g, some l, some r => decide ((g = 0 ∨ g = 1) ∧ (l = 0 ∨ l = 1) ∧ (r = 0 ∨ r = 1) ∧ (s0 / 32 = 0 → g = 0 ∧ l = 1 ∧ r = 1) ∧ (s0 / 32 ≠ 0 → g = 1 ∨ l = 0 ∨ r = 0)) | _, _, _ => false)) = true := by decide
  have hsr_ok := List.all_eq_true.mp (List.all_eq_true.mp hchk_sr (t / 32) (List.mem_range.mpr (by omega))) s_idx (List.mem_range.mpr (by have := cf.hNsplit; omega))
  simp only [Bool.and_eq_true] at hsr_ok
  have htid_ex : exactVal envF M₀ (.var .tid) = some (.int (t : ℤ)) := by rw [exactVal_var, henvF_def]; simp [envAt]
  have h444_ex : exactVal envF M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)) := by
    rw [exactVal_var, henvF_def]; simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, envAt]
    rw [hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_444]
  have htid_b : ∃ z, exactVal envF M₀ (.var .tid) = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ 63 := ⟨t, htid_ex, Nat.cast_nonneg _, by omega⟩
  have hlu_0 : ∃ z, exactVal envF M₀ t_839 = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ 63 := by
    have h0 := hsr_ok.1.1.1.1; cases hv : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) t_839 with | none => simp [hv] at h0 | some z =>
      simp only [hv, decide_eq_true_eq] at h0; exact ⟨z, exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hv, h0.1, by omega⟩
  have hlhit_0 : exactVal envF M₀ t_840 = some (.int (if s_idx / 32 = 0 then 1 else 0)) :=
    exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA (beq_iff_eq.mp hsr_ok.1.1.1.2)
  have hsu_0 : ∃ z, exactVal envF M₀ t_843 = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ 63 ∧ (s_idx / 32 = 0 → z = ((32 * (t / 32) + s_idx % 32 : Nat) : ℤ)) := by
    have h0 := hsr_ok.1.1.2; cases hv : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) t_843 with | none => simp [hv] at h0 | some z =>
      simp only [hv, decide_eq_true_eq] at h0; exact ⟨z, exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hv, h0.1, by omega, h0.2.2⟩
  have hsu_0_b : ∃ z, exactVal envF M₀ t_843 = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ 63 := let ⟨z, h1, h2, h3, _⟩ := hsu_0; ⟨z, h1, h2, h3⟩
  have hshit_0 : exactVal envF M₀ t_845 = some (.int (if s_idx / 32 = 0 then 1 else 0)) := by
    have hsp0 := hsr_ok.1.2; have hglr0 := hsr_ok.2
    cases hvs : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) (t_844) with | none => simp [hvs] at hsp0 | some vs =>
    simp only [hvs, decide_eq_true_eq] at hsp0
    have hsp_ev := exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hvs
    have hcmp := exactVal_setp_s32 (c := .ge) hsp_ev h444_ex hsp0.1 hsp0.2.1 (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
    cases hvg : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_843) (SymTerm.const 127)) with | none => simp [hvg] at hglr0 | some vg =>
    cases hvl : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_843) (SymTerm.const 128)) with | none => simp [hvg, hvl] at hglr0 | some vl =>
    cases hvr : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_844) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_843) (SymTerm.const 5)) (SymTerm.const 2))) (t_835)) with | none => simp [hvg, hvl, hvr] at hglr0 | some vr =>
    simp only [hvg, hvl, hvr, decide_eq_true_eq] at hglr0
    have hge := exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hvg
    have hle := exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hvl
    have hre := exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hvr
    by_cases hp : s_idx / 32 = 0
    · simp only [hp, ↓reduceIte]
      obtain ⟨rfl, rfl, rfl⟩ := hglr0.2.2.2.1 hp
      have hvs_eq : vs = (s_idx : ℤ) := hsp0.2.2 hp; subst hvs_eq
      simp only [Cmp.eval, decide_eq_true_eq, ge_iff_le] at hcmp; rw [if_neg (by omega)] at hcmp
      exact exactVal_sc_hit_one hge hcmp hle hre
    · simp only [hp, ↓reduceIte]
      exact exactVal_sc_hit_zero hge ⟨_, hcmp, by split_ifs <;> simp⟩ hle hre hglr0.1 hglr0.2.1 hglr0.2.2.1 (hglr0.2.2.2.2 hp)
  have hp0_lt : s_idx / 32 < 1 := by have := cf.hNsplit; omega
  have hp0 : s_idx / 32 = 0 := by omega
  have hlhit_0' : exactVal envF M₀ t_840 = some (.int 1) := by simpa [hp0] using hlhit_0
  have hleq_0 : ∃ z, exactVal envF M₀ t_841 = some (.int z) ∧ (z = 0 ∨ z = 1) := exactVal_pbin_and_01 (exactVal_setp_s64_01 hlu_0 htid_b) ⟨1, hlhit_0', Or.inr rfl⟩
  have hlor_0 : exactVal envF M₀ t_842 = some (.int 1) := exactVal_pbin_or_1l hlhit_0' hleq_0
  have hshit_0' : exactVal envF M₀ t_845 = some (.int 1) := by simpa [hp0] using hshit_0
  have hseq_0 : ∃ z, exactVal envF M₀ t_846 = some (.int z) ∧ (z = 0 ∨ z = 1) := exactVal_pbin_and_01 (exactVal_setp_s64_01 hsu_0_b htid_b) ⟨1, hshit_0', Or.inr rfl⟩
  have hsor_0 : exactVal envF M₀ t_847 = some (.int 1) := exactVal_pbin_or_1l hshit_0' hseq_0
  have hsor2_0 : exactVal envF M₀ t_848 = some (.int 1) := exactVal_pbin_or_1r ⟨0, exactVal_pbin_and_0r hseq_0 (exactVal_pnot_one hshit_0'), Or.inl rfl⟩ hshit_0'
  have hbr_0 : exactVal envF M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_842) (SymTerm.app1 (Fn1.pnot) (t_847))) = some (.int 0) := (exactVal_pbin_and_0r ⟨1, hlor_0, Or.inr rfl⟩ (exactVal_pnot_one hsor_0))
  have hbr_1 : exactVal envF M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_847) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (t_842)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_841) (SymTerm.app1 (Fn1.pnot) (t_840))) (t_848)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_840) (t_848))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_839) (t_843))))) = some (.int 1) := (exactVal_pbin_and_11 hsor_0 (exactVal_pbin_or_1r ⟨0, (exactVal_pnot_one hlor_0), Or.inl rfl⟩ (exactVal_pbin_or_1l (exactVal_pbin_or_1r ⟨0, (exactVal_pbin_and_0l (exactVal_pbin_and_0r hleq_0 (exactVal_pnot_one hlhit_0')) ⟨1, hsor2_0, Or.inr rfl⟩), Or.inl rfl⟩ (exactVal_pbin_and_11 hlhit_0' hsor2_0)) (exactVal_setp_s64_01 hlu_0 hsu_0_b))))
  rw [exactVal_selp_false hbr_0 (by decide), exactVal_selp_true hbr_1]
  have hu_eq : exactVal envF M₀ t_843 = some (.int ((32 * (t / 32) + s_idx % 32 : Nat) : ℤ)) := by
    obtain ⟨z, hz, _, _, heq⟩ := hsu_0; rw [heq hp0] at hz; exact hz
  have hrd_sc := exactVal_readOf (N := asNumerics) (d := rd_2) (tTerm := t_843) (kTerm := .var (.iter 0))
    (tv := ((32 * (t / 32) + s_idx % 32 : Nat) : ℤ)) (kv := (k : ℤ)) hruns
    (show EnvGlobalAgree env envF from envGlobalAgree_envAtIndices_partIndex env 0 t k 384 0 (p_idx : ℤ))
    (List.mem_of_getElem? (i := 2) rfl) hu_eq (by rw [exactVal_var, henvF_def]; simp [envAt])
  dsimp only [rd_2] at hrd_sc
  rw [hrd_sc]
  have htv_lt : 32 * (t / 32) + s_idx % 32 < 128 := by omega
  have hsc_ev := eval_rd2_scale (tv := 32 * (t / 32) + s_idx % 32) (kv := (k : ℤ)) cf hcx hcy hcz htv_lt (by omega) hbase hruns
  dsimp only [rd_2] at hsc_ev
  rw [hsc_ev]
  refine congrArg2 (fun (a : Fin sz.Lq) (b : Fin sz.Nsplit) => some (Val.num .fp32 ((softmaxWeight i cf.hB cf.hH a b : ℝ) : ExtReal ℝ))) (Fin.ext ?_) (Fin.ext ?_) <;> (dsimp only; omega)

/-! ## 7. Exact `oaccum` Reads, 4× + Remainder FMA Folds, `o_final_values`, & `final_values` -/

private theorem eval_oaccum_base_and_oob
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t : Nat} {kv : ℤ}
    (cf : CoreFacts L M₀ sz i) (hcx : cid.x < L.nctaid.x) (ht : t < 128)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env) :
    exactVal (envAt env 0 (t : ℤ) kv) M₀ t_852 = some (.int 0) ∧
    exactVal (envAt env 0 (t : ℤ) kv) M₀ t_853 =
      some (.int (paramInt L 120 .w64 + (((4 * cid.x + t / 32) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) := by
  set envK := envAt env 0 (t : ℤ) kv
  have hcx4_lt : 4 * cid.x + 3 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
  have hcta := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envK) cf hcx (fun v hv hs hnt hni _ => by
    simp only [envK, envAt, hnt, hni 0, ↓reduceIte]
    rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
  have hchk : ((List.range 128).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t_8 == some ((t0 / 32 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_812) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 992))) (SymTerm.const 2)) == some ((4 * t0 : Nat) : ℤ)) = true := by decide
  have hc := List.all_eq_true.mp hchk t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true] at hc
  have hv : ∀ v z, (if v == .tid then some (t : ℤ) else none) = some z → envK v = some (.int z) := by
    intro v z hv'; split_ifs at hv' with h; cases hv'; rw [beq_iff_eq.mp h]; simp [envK, envAt]
  have htw := exactVal_of_evalPureIntOver (M₀ := M₀) hv (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1)
  have htid4 := exactVal_of_evalPureIntOver (M₀ := M₀) hv (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2)
  have hsub : exactVal envK M₀ (.app2 (.ibin .sub { basic := .s, width := .w32 }) t_850 t_851) =
      some (.int ((sz.Lq - 4 * cid.x : Nat) : ℤ)) := by
    refine exactVal_ibin_s32 hcta.2.2.2.2.2.1 hcta.2.2.2.2.2.2.1 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
      (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    have hs : (sz.Lq : ℤ) - ((4 * cid.x : Nat) : ℤ) = ((sz.Lq - 4 * cid.x : Nat) : ℤ) := by omega
    rw [hs, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)]
  have hoob : exactVal envK M₀ t_852 = some (.int 0) := by
    have h := exactVal_setp_s32 (c := .ge) htw hsub (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    simp only [Cmp.eval, decide_eq_true_eq, ge_iff_le] at h
    rw [if_neg (by omega)] at h
    exact h
  have h120 : exactVal envK M₀ (.var (.param 120 .w64)) = some (.int (paramInt L 120 .w64)) := by
    rw [exactVal_var]; simp only [envK, envAt, reduceCtorEq, ↓reduceIte]
    rw [hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_120]
  have h204 : exactVal envK M₀ (.var (.param 204 .w32)) = some (.int 128) := by
    rw [exactVal_var]; simp only [envK, envAt, reduceCtorEq, ↓reduceIte]
    rw [hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_204]
  have hmul32 : exactVal envK M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 204 .w32)) t_851) =
      some (.int ((128 * (4 * cid.x) : Nat) : ℤ)) := by
    refine exactVal_ibin_s32 h204 hcta.2.2.2.2.2.2.1 (by decide) (by decide) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    rw [show (128 : ℤ) * ((4 * cid.x : Nat) : ℤ) = ((128 * (4 * cid.x) : Nat) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)]
  have hmul64 := exactVal_cvt_w32_to_w64 (srcS := true) (dstS := true) hmul32 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
  have htid4_64 := exactVal_cvt_w32_to_w64 (srcS := false) (dstS := false) htid4 (Nat.cast_nonneg _) (by omega)
  have hsum := exactVal_add_w64_mod (bas := .s) hmul64 htid4_64 (by omega) (by have := cf.hLq_128; omega)
  have hsum_eq : ((128 * (4 * cid.x) : Nat) : ℤ) + ((4 * t : Nat) : ℤ) = (((4 * cid.x + t / 32) * 128 + 4 * (t % 32) : Nat) : ℤ) := by
    have ht_sp : t = 32 * (t / 32) + t % 32 := (Nat.div_add_mod t 32).symm
    have hnat : 128 * (4 * cid.x) + 4 * t = (4 * cid.x + t / 32) * 128 + 4 * (t % 32) := by omega
    exact_mod_cast hnat
  rw [hsum_eq] at hsum
  have hsh := exactVal_shl_w64 (bas := .b) (k := 2) hsum (Nat.cast_nonneg _) (by decide) (by decide) (by have := cf.hLq_128; simp; omega)
  have hsh_eq : ((((4 * cid.x + t / 32) * 128 + 4 * (t % 32) : Nat) : ℤ) * 2 ^ (2 : ℤ).toNat) =
      ((((4 * cid.x + t / 32) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4) := by norm_num
  rw [hsh_eq] at hsh
  have hld0 := cf.ho_load ⟨0, by have := cf.hNsplit; omega⟩ ⟨4 * cid.x + t / 32, by omega⟩ ⟨4 * (t % 32), by have := cf.hD; omega⟩
  dsimp only at hld0
  have hbase_oa := exactVal_add_w64_mod (bas := .s) h120 hsh (by simpa using hld0.1) (by have := hld0.2.1; simp at this; omega)
  exact ⟨hoob, hbase_oa⟩

private theorem eval_oaccum_at_off
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    {env : Var → Option (Val ℝ)} {cid : Dim3} {t s_idx colOff : Nat}
    {addrT : SymTerm}
    (cf : CoreFacts L M₀ sz i) (hcx : cid.x < L.nctaid.x) (ht : t < 128)
    (hs : s_idx < sz.Nsplit) (hcol : colOff < 4)
    (hoob : exactVal env M₀ t_852 = some (.int 0))
    (haddr : exactVal env M₀ addrT =
      some (.int (paramInt L 120 .w64 + (((s_idx * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4))) :
    have hr : 4 * cid.x + t / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    have hc : 4 * (t % 32) + colOff < sz.D := by have := cf.hD; omega
    let cellAddr := if colOff = 0 then addrT else .app2 (.ibin .add { basic := .b, width := .w64 }) addrT (.const ((4 * colOff : Nat) : ℤ))
    exactVal env M₀ (.app3 .selp t_852 (.const 0) (.app1 (.initCell .w32) cellAddr)) =
      some (.num .fp32 ((i.oaccum ⟨s_idx, hs⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ ⟨4 * cid.x + t / 32, hr⟩ ⟨4 * (t % 32) + colOff, hc⟩ : ℝ) : ExtReal ℝ)) := by
  intro hr hc cellAddr
  rw [exactVal_selp_false hoob (by decide)]
  have hld := cf.ho_load ⟨s_idx, hs⟩ ⟨4 * cid.x + t / 32, hr⟩ ⟨4 * (t % 32) + colOff, hc⟩
  dsimp only at hld
  by_cases h0 : colOff = 0
  · subst h0
    simp only [cellAddr, ↓reduceIte]
    have haddr' : exactVal env M₀ addrT =
        some (.int (paramInt L 120 .w64 + (((s_idx * sz.Lq + (4 * cid.x + t / 32)) * 128 + (4 * (t % 32) + 0) : Nat) : ℤ) * 4)) := by
      simpa using haddr
    rw [exactVal_initCell haddr' hld.1, hld.2.2]
  · simp only [cellAddr, h0, ↓reduceIte]
    have hadd := exactVal_add_w64_mod (bas := .b) haddr (exactVal_const env M₀ ((4 * colOff : Nat) : ℤ))
      (by have := hld.1; push_cast at this ⊢; linarith) (by have := hld.2.1; push_cast at this ⊢; linarith)
    have heq : paramInt L 120 .w64 + (((s_idx * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 + ((4 * colOff : Nat) : ℤ) =
        paramInt L 120 .w64 + (((s_idx * sz.Lq + (4 * cid.x + t / 32)) * 128 + (4 * (t % 32) + colOff) : Nat) : ℤ) * 4 := by
      push_cast; ring
    rw [heq] at hadd
    rw [exactVal_initCell hadd hld.1, hld.2.2]

private theorem eval_oaccum_main_addrs
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t k : Nat}
    (cf : CoreFacts L M₀ sz i) (hcx : cid.x < L.nctaid.x) (ht : t < 128)
    (hk : k < sz.Nsplit / 4)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env) :
    let envK := envAt env 0 (t : ℤ) (k : ℤ)
    exactVal envK M₀ t_856 = some (.int (paramInt L 120 .w64 + ((((4 * k) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) ∧
    exactVal envK M₀ t_862 = some (.int (paramInt L 120 .w64 + ((((4 * k + 1) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) ∧
    exactVal envK M₀ t_859 = some (.int (paramInt L 120 .w64 + ((((4 * k + 2) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) ∧
    exactVal envK M₀ t_857 = some (.int (paramInt L 120 .w64 + ((((4 * k + 3) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) := by
  set envK := envAt env 0 (t : ℤ) (k : ℤ)
  have hcx4_lt : 4 * cid.x + 3 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
  have hcta := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envK) cf hcx (fun v hv hs hnt hni _ => by
    simp only [envK, envAt, hnt, hni 0, ↓reduceIte]
    rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
  obtain ⟨_, hbase_oa⟩ := eval_oaccum_base_and_oob (kv := (k : ℤ)) cf hcx ht hbase
  have hstr1 := hcta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hstr4 := hcta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hstr16 := hcta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hld0 := cf.ho_load ⟨4 * k, by omega⟩ ⟨4 * cid.x + t / 32, by omega⟩ ⟨4 * (t % 32), by have := cf.hD; omega⟩
  have hld1 := cf.ho_load ⟨4 * k + 1, by omega⟩ ⟨4 * cid.x + t / 32, by omega⟩ ⟨4 * (t % 32), by have := cf.hD; omega⟩
  have hld2 := cf.ho_load ⟨4 * k + 2, by omega⟩ ⟨4 * cid.x + t / 32, by omega⟩ ⟨4 * (t % 32), by have := cf.hD; omega⟩
  have hld3 := cf.ho_load ⟨4 * k + 3, by omega⟩ ⟨4 * cid.x + t / 32, by omega⟩ ⟨4 * (t % 32), by have := cf.hD; omega⟩
  dsimp only at hld0 hld1 hld2 hld3
  have hiter_k : exactVal envK M₀ (.var (.iter 0)) = some (.int (k : ℤ)) := by rw [exactVal_var]; simp [envK, envAt]
  have hk16 : exactVal envK M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.iter 0)) t_855) =
      some (.int ((k * (16 * (sz.Lq * 128)) : Nat) : ℤ)) := by
    refine exactVal_ibin_s64 hiter_k hstr16 (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
      (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    have hm : (k : ℤ) * ((16 * (sz.Lq * 128) : Nat) : ℤ) = ((k * (16 * (sz.Lq * 128)) : Nat) : ℤ) := by push_cast; ring
    have hlt : ((k * (16 * (sz.Lq * 128)) : Nat) : ℤ) < 2 ^ 64 := by
      have := cf.hNsplit; have := cf.hLq_128; have hk_le : (k : ℤ) ≤ 32 := by omega
      push_cast; nlinarith
    rw [hm, Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt]
  have ha0 : exactVal envK M₀ t_856 =
      some (.int (paramInt L 120 .w64 + ((((4 * k) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) := by
    have heq : paramInt L 120 .w64 + (((4 * cid.x + t / 32) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 + ((k * (16 * (sz.Lq * 128)) : Nat) : ℤ) =
        paramInt L 120 .w64 + ((((4 * k) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 := by push_cast; ring
    have h := exactVal_add_w64_mod (bas := .s) hbase_oa hk16 (by rw [heq]; exact hld0.1) (by rw [heq]; have := hld0.2.1; omega)
    dsimp only [t_856]; rwa [heq] at h
  have ha1 : exactVal envK M₀ t_862 =
      some (.int (paramInt L 120 .w64 + ((((4 * k + 1) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) := by
    have heq : paramInt L 120 .w64 + ((((4 * k) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 + ((4 * (sz.Lq * 128) : Nat) : ℤ) =
        paramInt L 120 .w64 + ((((4 * k + 1) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 := by push_cast; ring
    have h := exactVal_add_w64_mod (bas := .s) ha0 hstr4 (by rw [heq]; exact hld1.1) (by rw [heq]; have := hld1.2.1; omega)
    dsimp only [t_862]; rwa [heq] at h
  have hstr8 : exactVal envK M₀ (.app2 (.shl { basic := .b, width := .w64 }) t_854 (.const 3)) =
      some (.int ((8 * (sz.Lq * 128) : Nat) : ℤ)) := by
    have h := exactVal_shl_w64 (bas := .b) (k := 3) hstr1 (Nat.cast_nonneg _) (by decide) (by decide) (by have := cf.hLq_128; simp; omega)
    simpa only [show ((sz.Lq * 128 : Nat) : ℤ) * 2 ^ (3 : ℤ).toNat = ((8 * (sz.Lq * 128) : Nat) : ℤ) by push_cast; ring] using h
  have ha2 : exactVal envK M₀ t_859 =
      some (.int (paramInt L 120 .w64 + ((((4 * k + 2) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) := by
    have heq : paramInt L 120 .w64 + ((((4 * k) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 + ((8 * (sz.Lq * 128) : Nat) : ℤ) =
        paramInt L 120 .w64 + ((((4 * k + 2) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 := by push_cast; ring
    have h := exactVal_add_w64_mod (bas := .s) ha0 hstr8 (by rw [heq]; exact hld2.1) (by rw [heq]; have := hld2.2.1; omega)
    dsimp only [t_859]; rwa [heq] at h
  have hstr12 : exactVal envK M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) t_854 (.const 12)) =
      some (.int ((12 * (sz.Lq * 128) : Nat) : ℤ)) := by
    refine exactVal_ibin_s64 hstr1 (exactVal_const envK M₀ 12) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (by decide) (by decide) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    rw [show ((sz.Lq * 128 : Nat) : ℤ) * 12 = ((12 * (sz.Lq * 128) : Nat) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)]
  have ha3 : exactVal envK M₀ t_857 =
      some (.int (paramInt L 120 .w64 + ((((4 * k + 3) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) := by
    have heq : paramInt L 120 .w64 + ((((4 * k) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 + ((12 * (sz.Lq * 128) : Nat) : ℤ) =
        paramInt L 120 .w64 + ((((4 * k + 3) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 := by push_cast; ring
    have h := exactVal_add_w64_mod (bas := .s) ha0 hstr12 (by rw [heq]; exact hld3.1) (by rw [heq]; have := hld3.2.1; omega)
    dsimp only [t_857]; rwa [heq] at h
  exact ⟨ha0, ha1, ha2, ha3⟩

private theorem eval_oaccum_rem_addr
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t k : Nat}
    (cf : CoreFacts L M₀ sz i) (hcx : cid.x < L.nctaid.x) (ht : t < 128)
    (hk : k < sz.Nsplit % 4)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env) :
    exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ t_866 =
      some (.int (paramInt L 120 .w64 + ((((4 * (sz.Nsplit / 4) + k) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) := by
  set envK := envAt env 0 (t : ℤ) (k : ℤ)
  have hcx4_lt : 4 * cid.x + 3 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
  have hcta := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envK) cf hcx (fun v hv hs hnt hni _ => by
    simp only [envK, envAt, hnt, hni 0, ↓reduceIte]
    rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
  obtain ⟨_, hbase_oa⟩ := eval_oaccum_base_and_oob (kv := (k : ℤ)) cf hcx ht hbase
  have hstr4 := hcta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hstr16 := hcta.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hld_q := cf.ho_load ⟨4 * (sz.Nsplit / 4), by omega⟩ ⟨4 * cid.x + t / 32, by omega⟩ ⟨4 * (t % 32), by have := cf.hD; omega⟩
  have hld_r := cf.ho_load ⟨4 * (sz.Nsplit / 4) + k, by omega⟩ ⟨4 * cid.x + t / 32, by omega⟩ ⟨4 * (t % 32), by have := cf.hD; omega⟩
  dsimp only at hld_q hld_r
  have hbase_q : exactVal envK M₀ (.app3 .selp t_819 t_853
      (.app2 (.ibin .add { basic := .s, width := .w64 }) t_853
        (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) t_820 t_855))) =
      some (.int (paramInt L 120 .w64 + ((((4 * (sz.Nsplit / 4)) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) := by
    by_cases hlt4 : sz.Nsplit < 4
    · have h1 : exactVal envK M₀ t_819 = some (.int 1) := by simpa [hlt4] using hcta.2.2.2.2.2.2.2.1
      rw [exactVal_selp_true h1, hbase_oa]
      have hq0 : sz.Nsplit / 4 = 0 := by omega
      simp [hq0]
    · have h0 : exactVal envK M₀ t_819 = some (.int 0) := by simpa [hlt4] using hcta.2.2.2.2.2.2.2.1
      rw [exactVal_selp_false h0 (by decide)]
      have htm := hcta.2.2.2.2.2.2.2.2.1 (by omega)
      have hmul : exactVal envK M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) t_820 t_855) =
          some (.int (((sz.Nsplit / 4) * (16 * (sz.Lq * 128)) : Nat) : ℤ)) := by
        refine exactVal_ibin_s64 htm hstr16 (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
          (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) ?_
        simp only [IBin.eval, Option.map_some, Option.some.injEq]
        have hm : ((sz.Nsplit / 4 : Nat) : ℤ) * ((16 * (sz.Lq * 128) : Nat) : ℤ) = (((sz.Nsplit / 4) * (16 * (sz.Lq * 128)) : Nat) : ℤ) := by push_cast; ring
        have hlt : (((sz.Nsplit / 4) * (16 * (sz.Lq * 128)) : Nat) : ℤ) < 2 ^ 64 := by
          have := cf.hNsplit; have := cf.hLq_128
          have h1 : (sz.Nsplit / 4) * (16 * (sz.Lq * 128)) ≤ 32 * (16 * (sz.Lq * 128)) := Nat.mul_le_mul_right _ (by omega)
          omega
        rw [hm, Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt]
      have heq : paramInt L 120 .w64 + (((4 * cid.x + t / 32) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 + (((sz.Nsplit / 4) * (16 * (sz.Lq * 128)) : Nat) : ℤ) =
          paramInt L 120 .w64 + ((((4 * (sz.Nsplit / 4)) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 := by push_cast; ring
      have hadd := exactVal_add_w64_mod (bas := .s) hbase_oa hmul (by rw [heq]; exact hld_q.1) (by rw [heq]; have := hld_q.2.1; omega)
      rwa [heq] at hadd
  have hiter_k : exactVal envK M₀ (.var (.iter 0)) = some (.int (k : ℤ)) := by rw [exactVal_var]; simp [envK, envAt]
  have hk4 : exactVal envK M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.iter 0)) t_861) =
      some (.int ((k * (4 * (sz.Lq * 128)) : Nat) : ℤ)) := by
    refine exactVal_ibin_s64 hiter_k hstr4 (Nat.cast_nonneg _) (by omega)
      (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    have hm : (k : ℤ) * ((4 * (sz.Lq * 128) : Nat) : ℤ) = ((k * (4 * (sz.Lq * 128)) : Nat) : ℤ) := by push_cast; ring
    have hlt : ((k * (4 * (sz.Lq * 128)) : Nat) : ℤ) < 2 ^ 64 := by
      have := cf.hLq_128; have hk_le : (k : ℤ) ≤ 4 := by omega
      push_cast; nlinarith
    rw [hm, Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt]
  have heq : paramInt L 120 .w64 + ((((4 * (sz.Nsplit / 4)) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 + ((k * (4 * (sz.Lq * 128)) : Nat) : ℤ) =
      paramInt L 120 .w64 + ((((4 * (sz.Nsplit / 4) + k) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 := by push_cast; ring
  have hadd := exactVal_add_w64_mod (bas := .s) hbase_q hk4 (by rw [heq]; exact hld_r.1) (by rw [heq]; have := hld_r.2.1; omega)
  dsimp only [t_866]; rwa [heq] at hadd

set_option maxHeartbeats 8000000 in
private theorem eval_one_col_fold
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t : Nat}
    (cf : CoreFacts L M₀ sz i) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (ht : t < 128)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : asNumerics.ExactDefsRun env M₀)
    (fIdx : Nat) (hfIdx : fIdx < 4) :
    have hr : 4 * cid.x + t / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    let colOff : Nat := match fIdx with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
    have hc : 4 * (t % 32) + colOff < sz.D := by have := cf.hD; dsimp [colOff]; split <;> omega
    let r : Fin sz.Lq := ⟨4 * cid.x + t / 32, hr⟩
    let c : Fin sz.D := ⟨4 * (t % 32) + colOff, hc⟩
    let initT := match fIdx with | 0 => t_864 | 1 => t_869 | 2 => t_870 | _ => t_871
    let reg : Nat := match fIdx with | 0 => 398 | 1 => 399 | 2 => 396 | _ => 397
    exactVal env M₀ (.app3 .selp t_1368 (.const 0)
      (.app3 .selp t_1369 initT (.app2 (.carried 427 3 reg) (.var .tid) t_868))) =
      some (.num .fp32 (((∑ k : Fin sz.Nsplit, softmaxWeight i cf.hB cf.hH r k * i.oaccum k ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c : ℝ) : ExtReal ℝ))) := by
  intro hr colOff hc r c initT reg
  have hcta_env := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := env) cf hcx (fun v hv _ hnt hni _ => by
    rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
  have htid_env : exactVal env M₀ (.var .tid) = some (.int t) := by
    rw [exactVal_var, hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcta_at : ∀ kv : ℤ,
      (4 ≤ sz.Nsplit → exactVal (envAt env 0 (t : ℤ) kv) M₀ t_820 = some (.int ((sz.Nsplit / 4 : Nat) : ℤ))) ∧
      exactVal (envAt env 0 (t : ℤ) kv) M₀ t_868 = some (.int ((sz.Nsplit % 4 : Nat) : ℤ)) ∧
      exactVal (envAt env 0 (t : ℤ) kv) M₀ t_819 = some (.int (if sz.Nsplit < 4 then 1 else 0)) := by
    intro kv
    have h := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envAt env 0 (t : ℤ) kv) cf hcx (fun v hv hs hnt hni _ => by
      simp only [envAt, hnt, hni 0, ↓reduceIte]
      rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
    exact ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
  let wFn (s : Nat) : ℝ := if hs : s < sz.Nsplit then softmaxWeight i cf.hB cf.hH r ⟨s, hs⟩ else 0
  let vFn (s : Nat) : ℝ := if hs : s < sz.Nsplit then i.oaccum ⟨s, hs⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c else 0
  have hsum_fin : (∑ s ∈ Finset.range sz.Nsplit, wFn s * vFn s) =
      ∑ k : Fin sz.Nsplit, softmaxWeight i cf.hB cf.hH r k * i.oaccum k ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hlt := Finset.mem_range.mp hs; simp only [hlt, ↓reduceDIte, wFn, vFn]
  rw [exactVal_selp_false hcta_env.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)]
  -- Step 1: evaluate `initT` on `env` AND `envAt env 0 t 0`!
  have henv_eq : envAt env 0 (t : ℤ) 0 = env := by
    funext v; simp only [envAt]
    by_cases h1 : v = .tid
    · subst h1; rw [hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : v = .iter 0
      · subst h2; rw [hbase _ rfl]; simp [writeBaseEnv, envAt]
      · simp [h2]
  have hw_main : ∀ (p_idx : Nat) (hp : p_idx < 4) (k : Nat) (hk : k < sz.Nsplit / 4),
      ∃ vk, exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀
        (.app3 (.familyReadOf 0 384 0) (.var .tid) (.var (.iter 0)) (.app2 .idxCons (.const p_idx) (.const 0))) = some vk ∧
        FP.ofVal .fp32 vk = some ((wFn (4 * k + p_idx) : ℝ) : ExtReal ℝ) := by
    intro p_idx hp k hk
    have hs : 4 * k + p_idx < sz.Nsplit := by omega
    exact ⟨_, eval_fd0_scale cf hcx hcy hcz ht hk hp hbase hruns, by simp [FP.ofVal, wFn, hs, r]⟩
  have hmain_f : 4 ≤ sz.Nsplit →
      exactVal env M₀ (.app2 (.carried 381 3 reg) (.var .tid) t_820) =
        some (.num .fp32 (((∑ s ∈ Finset.range (4 * (sz.Nsplit / 4)), wFn s * vFn s : ℝ) : ExtReal ℝ))) := by
    intro hge4
    have hN_pos : 1 ≤ sz.Nsplit / 4 := by omega
    have htr_loop : ∀ k < sz.Nsplit / 4, t_820.evalVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ = some (.int ((sz.Nsplit / 4 : Nat) : ℤ)) := by
      intro k _
      have h := (hcta_at (k : ℤ)).1 hge4
      rwa [exactVal, readExp_of_noMathOps (by decide : noMathOps t_820 = true)] at h
    rcases (show fIdx = 0 ∨ fIdx = 1 ∨ fIdx = 2 ∨ fIdx = 3 by omega) with rfl | rfl | rfl | rfl
    · exact exactVal_fmaFold4_fp32 (N_sum := asNumerics) (f := fold_0) (m := fMod) (wFn := wFn) (vFn := vFn)
        hruns (EnvGlobalAgree.refl env) (List.mem_of_getElem? (i := 0) rfl) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) rfl rfl
        hN_pos htid_env (hcta_env.2.2.2.2.2.2.2.2.1 hge4) htr_loop
        (hw_main 0 (by decide)) (hw_main 1 (by decide)) (hw_main 2 (by decide)) (hw_main 3 (by decide))
        (fun k hk => by obtain ⟨hoob, _⟩ := eval_oaccum_base_and_oob (kv := k) cf hcx ht hbase; obtain ⟨ha0, _, _, _⟩ := eval_oaccum_main_addrs cf hcx ht hk hbase; exact ⟨_, eval_oaccum_at_off (colOff := 1) cf hcx ht (by omega) (by decide) hoob ha0, by simp [FP.ofVal, vFn, show 4 * k < sz.Nsplit by omega, r, c, colOff]⟩)
        (fun k hk => by obtain ⟨hoob, _⟩ := eval_oaccum_base_and_oob (kv := k) cf hcx ht hbase; obtain ⟨_, ha1, _, _⟩ := eval_oaccum_main_addrs cf hcx ht hk hbase; exact ⟨_, eval_oaccum_at_off (colOff := 1) cf hcx ht (by omega) (by decide) hoob ha1, by simp [FP.ofVal, vFn, show 4 * k + 1 < sz.Nsplit by omega, r, c, colOff]⟩)
        (fun k hk => by obtain ⟨hoob, _⟩ := eval_oaccum_base_and_oob (kv := k) cf hcx ht hbase; obtain ⟨_, _, ha2, _⟩ := eval_oaccum_main_addrs cf hcx ht hk hbase; exact ⟨_, eval_oaccum_at_off (colOff := 1) cf hcx ht (by omega) (by decide) hoob ha2, by simp [FP.ofVal, vFn, show 4 * k + 2 < sz.Nsplit by omega, r, c, colOff]⟩)
        (fun k hk => by obtain ⟨hoob, _⟩ := eval_oaccum_base_and_oob (kv := k) cf hcx ht hbase; obtain ⟨_, _, _, ha3⟩ := eval_oaccum_main_addrs cf hcx ht hk hbase; exact ⟨_, eval_oaccum_at_off (colOff := 1) cf hcx ht (by omega) (by decide) hoob ha3, by simp [FP.ofVal, vFn, show 4 * k + 3 < sz.Nsplit by omega, r, c, colOff]⟩)
    · exact exactVal_fmaFold4_fp32 (N_sum := asNumerics) (f := fold_2) (m := fMod) (wFn := wFn) (vFn := vFn)
        hruns (EnvGlobalAgree.refl env) (List.mem_of_getElem? (i := 2) rfl) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) rfl rfl
        hN_pos htid_env (hcta_env.2.2.2.2.2.2.2.2.1 hge4) htr_loop
        (hw_main 0 (by decide)) (hw_main 1 (by decide)) (hw_main 2 (by decide)) (hw_main 3 (by decide))
        (fun k hk => by obtain ⟨hoob, _⟩ := eval_oaccum_base_and_oob (kv := k) cf hcx ht hbase; obtain ⟨ha0, _, _, _⟩ := eval_oaccum_main_addrs cf hcx ht hk hbase; exact ⟨_, eval_oaccum_at_off (colOff := 0) cf hcx ht (by omega) (by decide) hoob ha0, by simp [FP.ofVal, vFn, show 4 * k < sz.Nsplit by omega, r, c, colOff]⟩)
        (fun k hk => by obtain ⟨hoob, _⟩ := eval_oaccum_base_and_oob (kv := k) cf hcx ht hbase; obtain ⟨_, ha1, _, _⟩ := eval_oaccum_main_addrs cf hcx ht hk hbase; exact ⟨_, eval_oaccum_at_off (colOff := 0) cf hcx ht (by omega) (by decide) hoob ha1, by simp [FP.ofVal, vFn, show 4 * k + 1 < sz.Nsplit by omega, r, c, colOff]⟩)
        (fun k hk => by obtain ⟨hoob, _⟩ := eval_oaccum_base_and_oob (kv := k) cf hcx ht hbase; obtain ⟨_, _, ha2, _⟩ := eval_oaccum_main_addrs cf hcx ht hk hbase; exact ⟨_, eval_oaccum_at_off (colOff := 0) cf hcx ht (by omega) (by decide) hoob ha2, by simp [FP.ofVal, vFn, show 4 * k + 2 < sz.Nsplit by omega, r, c, colOff]⟩)
        (fun k hk => by obtain ⟨hoob, _⟩ := eval_oaccum_base_and_oob (kv := k) cf hcx ht hbase; obtain ⟨_, _, _, ha3⟩ := eval_oaccum_main_addrs cf hcx ht hk hbase; exact ⟨_, eval_oaccum_at_off (colOff := 0) cf hcx ht (by omega) (by decide) hoob ha3, by simp [FP.ofVal, vFn, show 4 * k + 3 < sz.Nsplit by omega, r, c, colOff]⟩)
    · exact exactVal_fmaFold4_fp32 (N_sum := asNumerics) (f := fold_4) (m := fMod) (wFn := wFn) (vFn := vFn)
        hruns (EnvGlobalAgree.refl env) (List.mem_of_getElem? (i := 4) rfl) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) rfl rfl
        hN_pos htid_env (hcta_env.2.2.2.2.2.2.2.2.1 hge4) htr_loop
        (hw_main 0 (by decide)) (hw_main 1 (by decide)) (hw_main 2 (by decide)) (hw_main 3 (by decide))
        (fun k hk => by obtain ⟨hoob, _⟩ := eval_oaccum_base_and_oob (kv := k) cf hcx ht hbase; obtain ⟨ha0, _, _, _⟩ := eval_oaccum_main_addrs cf hcx ht hk hbase; exact ⟨_, eval_oaccum_at_off (colOff := 3) cf hcx ht (by omega) (by decide) hoob ha0, by simp [FP.ofVal, vFn, show 4 * k < sz.Nsplit by omega, r, c, colOff]⟩)
        (fun k hk => by obtain ⟨hoob, _⟩ := eval_oaccum_base_and_oob (kv := k) cf hcx ht hbase; obtain ⟨_, ha1, _, _⟩ := eval_oaccum_main_addrs cf hcx ht hk hbase; exact ⟨_, eval_oaccum_at_off (colOff := 3) cf hcx ht (by omega) (by decide) hoob ha1, by simp [FP.ofVal, vFn, show 4 * k + 1 < sz.Nsplit by omega, r, c, colOff]⟩)
        (fun k hk => by obtain ⟨hoob, _⟩ := eval_oaccum_base_and_oob (kv := k) cf hcx ht hbase; obtain ⟨_, _, ha2, _⟩ := eval_oaccum_main_addrs cf hcx ht hk hbase; exact ⟨_, eval_oaccum_at_off (colOff := 3) cf hcx ht (by omega) (by decide) hoob ha2, by simp [FP.ofVal, vFn, show 4 * k + 2 < sz.Nsplit by omega, r, c, colOff]⟩)
        (fun k hk => by obtain ⟨hoob, _⟩ := eval_oaccum_base_and_oob (kv := k) cf hcx ht hbase; obtain ⟨_, _, _, ha3⟩ := eval_oaccum_main_addrs cf hcx ht hk hbase; exact ⟨_, eval_oaccum_at_off (colOff := 3) cf hcx ht (by omega) (by decide) hoob ha3, by simp [FP.ofVal, vFn, show 4 * k + 3 < sz.Nsplit by omega, r, c, colOff]⟩)
    · exact exactVal_fmaFold4_fp32 (N_sum := asNumerics) (f := fold_6) (m := fMod) (wFn := wFn) (vFn := vFn)
        hruns (EnvGlobalAgree.refl env) (List.mem_of_getElem? (i := 6) rfl) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) rfl rfl
        hN_pos htid_env (hcta_env.2.2.2.2.2.2.2.2.1 hge4) htr_loop
        (hw_main 0 (by decide)) (hw_main 1 (by decide)) (hw_main 2 (by decide)) (hw_main 3 (by decide))
        (fun k hk => by obtain ⟨hoob, _⟩ := eval_oaccum_base_and_oob (kv := k) cf hcx ht hbase; obtain ⟨ha0, _, _, _⟩ := eval_oaccum_main_addrs cf hcx ht hk hbase; exact ⟨_, eval_oaccum_at_off (colOff := 2) cf hcx ht (by omega) (by decide) hoob ha0, by simp [FP.ofVal, vFn, show 4 * k < sz.Nsplit by omega, r, c, colOff]⟩)
        (fun k hk => by obtain ⟨hoob, _⟩ := eval_oaccum_base_and_oob (kv := k) cf hcx ht hbase; obtain ⟨_, ha1, _, _⟩ := eval_oaccum_main_addrs cf hcx ht hk hbase; exact ⟨_, eval_oaccum_at_off (colOff := 2) cf hcx ht (by omega) (by decide) hoob ha1, by simp [FP.ofVal, vFn, show 4 * k + 1 < sz.Nsplit by omega, r, c, colOff]⟩)
        (fun k hk => by obtain ⟨hoob, _⟩ := eval_oaccum_base_and_oob (kv := k) cf hcx ht hbase; obtain ⟨_, _, ha2, _⟩ := eval_oaccum_main_addrs cf hcx ht hk hbase; exact ⟨_, eval_oaccum_at_off (colOff := 2) cf hcx ht (by omega) (by decide) hoob ha2, by simp [FP.ofVal, vFn, show 4 * k + 2 < sz.Nsplit by omega, r, c, colOff]⟩)
        (fun k hk => by obtain ⟨hoob, _⟩ := eval_oaccum_base_and_oob (kv := k) cf hcx ht hbase; obtain ⟨_, _, _, ha3⟩ := eval_oaccum_main_addrs cf hcx ht hk hbase; exact ⟨_, eval_oaccum_at_off (colOff := 2) cf hcx ht (by omega) (by decide) hoob ha3, by simp [FP.ofVal, vFn, show 4 * k + 3 < sz.Nsplit by omega, r, c, colOff]⟩)
  have hinit_eq : initT = .app3 .selp t_819 (.const 0) (.app2 (.carried 381 3 reg) (.var .tid) t_820) := by
    rcases (show fIdx = 0 ∨ fIdx = 1 ∨ fIdx = 2 ∨ fIdx = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have hinit_ev : ∃ vi, exactVal env M₀ initT = some vi ∧
      FP.ofVal .fp32 vi = some (((∑ s ∈ Finset.range (4 * (sz.Nsplit / 4)), wFn s * vFn s : ℝ) : ExtReal ℝ)) ∧
      (4 ≤ sz.Nsplit → vi = .num .fp32 (((∑ s ∈ Finset.range (4 * (sz.Nsplit / 4)), wFn s * vFn s : ℝ) : ExtReal ℝ))) := by
    rw [hinit_eq]
    by_cases hlt4 : sz.Nsplit < 4
    · have h1 : exactVal env M₀ t_819 = some (.int 1) := by simpa [hlt4] using hcta_env.2.2.2.2.2.2.2.1
      rw [exactVal_selp_true h1, exactVal_const]
      have hq0 : sz.Nsplit / 4 = 0 := by omega
      exact ⟨.int 0, rfl, by simp [hq0, FP.ofVal_fp32_int_zero], fun h => by omega⟩
    · have h0 : exactVal env M₀ t_819 = some (.int 0) := by simpa [hlt4] using hcta_env.2.2.2.2.2.2.2.1
      rw [exactVal_selp_false h0 (by decide), hmain_f (by omega)]
      exact ⟨_, rfl, rfl, fun _ => rfl⟩
  by_cases hrem0 : sz.Nsplit % 4 = 0
  · have h1 : exactVal env M₀ t_1369 = some (.int 1) := by simpa [hrem0] using hcta_env.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [exactVal_selp_true h1]
    have hge4 : 4 ≤ sz.Nsplit := by have := cf.hNsplit; omega
    obtain ⟨vi, hvi, _, hnum⟩ := hinit_ev
    rw [hvi, hnum hge4, show 4 * (sz.Nsplit / 4) = sz.Nsplit by omega, hsum_fin]
  · have h0 : exactVal env M₀ t_1369 = some (.int 0) := by simpa [hrem0] using hcta_env.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [exactVal_selp_false h0 (by decide)]
    have hR_pos : 1 ≤ sz.Nsplit % 4 := by omega
    have htr_rem_loop : ∀ k < sz.Nsplit % 4, t_868.evalVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ = some (.int ((sz.Nsplit % 4 : Nat) : ℤ)) := by
      intro k _
      have h := (hcta_at (k : ℤ)).2.1
      rwa [exactVal, readExp_of_noMathOps (by decide : noMathOps t_868 = true)] at h
    have hw_rem : ∀ k < sz.Nsplit % 4, ∃ vk, exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ t_865 = some vk ∧
        FP.ofVal .fp32 vk = some ((wFn (4 * (sz.Nsplit / 4) + k) : ℝ) : ExtReal ℝ) := fun k hk =>
      ⟨_, eval_sc_rem cf hcx hcy hcz ht hk hbase hruns, by simp [FP.ofVal, wFn, show 4 * (sz.Nsplit / 4) + k < sz.Nsplit by omega, r]⟩
    have hinit_at0 : ∃ vi, exactVal (envAt env 0 (t : ℤ) 0) M₀ initT = some vi ∧
        FP.ofVal .fp32 vi = some (((∑ s ∈ Finset.range (4 * (sz.Nsplit / 4)), wFn s * vFn s : ℝ) : ExtReal ℝ)) := by
      rw [henv_eq]; obtain ⟨vi, h1, h2, _⟩ := hinit_ev; exact ⟨vi, h1, h2⟩
    have hrem_f : exactVal env M₀ (.app2 (.carried 427 3 reg) (.var .tid) t_868) =
        some (.num .fp32 (((∑ s ∈ Finset.range (4 * (sz.Nsplit / 4)), wFn s * vFn s) +
          ∑ k ∈ Finset.range (sz.Nsplit % 4), wFn (4 * (sz.Nsplit / 4) + k) * vFn (4 * (sz.Nsplit / 4) + k) : ℝ) : ExtReal ℝ)) := by
      rcases (show fIdx = 0 ∨ fIdx = 1 ∨ fIdx = 2 ∨ fIdx = 3 by omega) with rfl | rfl | rfl | rfl
      · exact exactVal_fmaFold_init_fp32 (N_sum := asNumerics) (f := fold_1) (m := fMod) (wFn := fun k => wFn (4 * (sz.Nsplit / 4) + k)) (vFn := fun k => vFn (4 * (sz.Nsplit / 4) + k))
          hruns (EnvGlobalAgree.refl env) (List.mem_of_getElem? (i := 1) rfl) rfl hinit_at0 rfl (by decide) rfl rfl
          hR_pos htid_env hcta_env.2.2.2.2.2.2.2.2.2.2.1 htr_rem_loop hw_rem
          (fun k hk => by obtain ⟨hoob, _⟩ := eval_oaccum_base_and_oob (kv := k) cf hcx ht hbase; have ha := eval_oaccum_rem_addr cf hcx ht hk hbase; exact ⟨_, eval_oaccum_at_off (colOff := 1) cf hcx ht (by omega) (by decide) hoob ha, by simp [FP.ofVal, vFn, show 4 * (sz.Nsplit / 4) + k < sz.Nsplit by omega, r, c, colOff]⟩)
      · exact exactVal_fmaFold_init_fp32 (N_sum := asNumerics) (f := fold_3) (m := fMod) (wFn := fun k => wFn (4 * (sz.Nsplit / 4) + k)) (vFn := fun k => vFn (4 * (sz.Nsplit / 4) + k))
          hruns (EnvGlobalAgree.refl env) (List.mem_of_getElem? (i := 3) rfl) rfl hinit_at0 rfl (by decide) rfl rfl
          hR_pos htid_env hcta_env.2.2.2.2.2.2.2.2.2.2.1 htr_rem_loop hw_rem
          (fun k hk => by obtain ⟨hoob, _⟩ := eval_oaccum_base_and_oob (kv := k) cf hcx ht hbase; have ha := eval_oaccum_rem_addr cf hcx ht hk hbase; exact ⟨_, eval_oaccum_at_off (colOff := 0) cf hcx ht (by omega) (by decide) hoob ha, by simp [FP.ofVal, vFn, show 4 * (sz.Nsplit / 4) + k < sz.Nsplit by omega, r, c, colOff]⟩)
      · exact exactVal_fmaFold_init_fp32 (N_sum := asNumerics) (f := fold_5) (m := fMod) (wFn := fun k => wFn (4 * (sz.Nsplit / 4) + k)) (vFn := fun k => vFn (4 * (sz.Nsplit / 4) + k))
          hruns (EnvGlobalAgree.refl env) (List.mem_of_getElem? (i := 5) rfl) rfl hinit_at0 rfl (by decide) rfl rfl
          hR_pos htid_env hcta_env.2.2.2.2.2.2.2.2.2.2.1 htr_rem_loop hw_rem
          (fun k hk => by obtain ⟨hoob, _⟩ := eval_oaccum_base_and_oob (kv := k) cf hcx ht hbase; have ha := eval_oaccum_rem_addr cf hcx ht hk hbase; exact ⟨_, eval_oaccum_at_off (colOff := 3) cf hcx ht (by omega) (by decide) hoob ha, by simp [FP.ofVal, vFn, show 4 * (sz.Nsplit / 4) + k < sz.Nsplit by omega, r, c, colOff]⟩)
      · exact exactVal_fmaFold_init_fp32 (N_sum := asNumerics) (f := fold_7) (m := fMod) (wFn := fun k => wFn (4 * (sz.Nsplit / 4) + k)) (vFn := fun k => vFn (4 * (sz.Nsplit / 4) + k))
          hruns (EnvGlobalAgree.refl env) (List.mem_of_getElem? (i := 7) rfl) rfl hinit_at0 rfl (by decide) rfl rfl
          hR_pos htid_env hcta_env.2.2.2.2.2.2.2.2.2.2.1 htr_rem_loop hw_rem
          (fun k hk => by obtain ⟨hoob, _⟩ := eval_oaccum_base_and_oob (kv := k) cf hcx ht hbase; have ha := eval_oaccum_rem_addr cf hcx ht hk hbase; exact ⟨_, eval_oaccum_at_off (colOff := 2) cf hcx ht (by omega) (by decide) hoob ha, by simp [FP.ofVal, vFn, show 4 * (sz.Nsplit / 4) + k < sz.Nsplit by omega, r, c, colOff]⟩)
    rw [hrem_f, ← Finset.sum_range_add, show 4 * (sz.Nsplit / 4) + sz.Nsplit % 4 = sz.Nsplit by omega, hsum_fin]

private theorem write_o_indices_at {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    {cuts : CutVal} {cid : Dim3} {t : Nat} {isW3 : Bool}
    (cf : CoreFacts L M₀ sz i) (hcx : cid.x < L.nctaid.x) (ht : t < 128) :
    (if isW3 then w_3 else w_2).elem.indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [0, ((4 * cid.x + t / 32 : Nat) : ℤ), 0, ((4 * (t % 32) + (if isW3 then 2 else 0) : Nat) : ℤ)] := by
  set envW := cutIterEnv cuts L cid t none 0
  have hr : 4 * cid.x + t / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
  have hcta := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envW) cf hcx (fun _ _ _ _ _ _ => rfl)
  have hv : ∀ v z, (if v == .tid then some (t : ℤ) else none) = some z → envW v = some (.int z) := by
    intro v z hv'; split_ifs at hv' with h; cases hv'; rw [beq_iff_eq.mp h]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hchk : ((List.range 128).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t_8 == some ((t0 / 32 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t_1367 == some ((4 * (t0 % 32) : Nat) : ℤ)) = true := by decide
  have hc := List.all_eq_true.mp hchk t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true] at hc
  have htw := exactVal_of_evalPureIntOver (M₀ := M₀) hv (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1)
  have hcol0_ex := exactVal_of_evalPureIntOver (M₀ := M₀) hv (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2)
  have hcx_ev : exactVal envW M₀ (.var (.sreg .ctaidX)) = some (.int (cid.x : ℤ)) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, Launch.sreg]
  have h96_ev : exactVal envW M₀ (.var (.param 96 .w32)) = some (.int 1) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_96]
  have h180_ev : exactVal envW M₀ (.var (.param 180 .w32)) = some (.int (sz.Lq : ℤ)) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_180]
  have hrow32 : exactVal envW M₀ t_1291 = some (.int ((4 * cid.x + t / 32 : Nat) : ℤ)) := by
    refine exactVal_ibin_s32 hcta.2.2.2.2.2.2.1 htw (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    rw [show ((4 * cid.x : Nat) : ℤ) + ((t / 32 : Nat) : ℤ) = ((4 * cid.x + t / 32 : Nat) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)]
  have hdiv1 := exactVal_ibin_s32 (op := .div) hrow32 hcta.1 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := 0) (by
      simp only [IBin.eval, show (sz.Lq : ℤ) ≠ 0 by omega, show (sz.Lq : ℤ) ≠ -1 by omega, false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
      rw [Int.tdiv_eq_ediv_of_nonneg (Nat.cast_nonneg _), Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by omega)]; rfl)
  have hrem1 := exactVal_ibin_s32 (op := .rem) hrow32 hcta.1 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := ((4 * cid.x + t / 32 : Nat) : ℤ)) (by
      simp only [IBin.eval, show (sz.Lq : ℤ) ≠ 0 by omega, show (sz.Lq : ℤ) ≠ -1 by omega, reduceCtorEq, false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
      rw [Int.tmod_eq_emod_of_nonneg (Nat.cast_nonneg _), Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega), Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
  have hdiv2 := exactVal_ibin_s32 (op := .div) hrem1 h180_ev (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := 0) (by
      simp only [IBin.eval, show (sz.Lq : ℤ) ≠ 0 by omega, show (sz.Lq : ℤ) ≠ -1 by omega, false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
      rw [Int.tdiv_eq_ediv_of_nonneg (Nat.cast_nonneg _), Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by omega)]; rfl)
  have hb_ex : exactVal envW M₀ t_1364 = some (.int 0) := exactVal_cvt_w32_to_w64 (dstS := false) hdiv1 (by decide) (by decide)
  have hh_ex : exactVal envW M₀ t_1365 = some (.int 0) := exactVal_cvt_w32_to_w64 (dstS := false) hdiv2 (by decide) (by decide)
  have hlq64 : exactVal envW M₀ t_878 = some (.int (sz.Lq : ℤ)) := exactVal_cvt_w32_to_w64 (dstS := false) h180_ev (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
  have hh64 : exactVal envW M₀ t_880 = some (.int 1) := exactVal_cvt_w32_to_w64 (dstS := false) h96_ev (by decide) (by decide)
  have hz1a := exactVal_ibin_s64 (op := .mulLo) hb_ex hlq64 (by decide) (by decide) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := 0) (by simp [IBin.eval])
  have hz1b := exactVal_ibin_s64 (op := .mulLo) hz1a hh64 (by decide) (by decide) (by decide) (by decide) (r := 0) (by decide)
  have hz1 := exactVal_app2_int (f := .ibin .mulLo { basic := .s, width := .w64 }) rfl hz1b (exactVal_const envW M₀ (-1 : ℤ)) (r := 0) (by decide)
  have hz2a := exactVal_ibin_s64 (op := .mulLo) hlq64 hh_ex (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (by decide) (by decide) (r := 0) (by simp [IBin.eval])
  have hz2 := exactVal_app2_int (f := .ibin .mulLo { basic := .s, width := .w64 }) rfl hz2a (exactVal_const envW M₀ (-1 : ℤ)) (r := 0) (by decide)
  have hzz := exactVal_ibin_s64 (op := .add) hz1 hz2 (by decide) (by decide) (by decide) (by decide) (r := 0) (by decide)
  have hcx64 := exactVal_cvt_w32_to_w64 (srcS := true) (dstS := false) hcx_ev (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
  have hcx4 := exactVal_ibin_s64 (op := .mulLo) hcx64 (exactVal_const envW M₀ 4) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (by decide) (by decide)
    (r := ((4 * cid.x : Nat) : ℤ)) (by simp only [IBin.eval, Option.map_some, Option.some.injEq]; rw [show (cid.x : ℤ) * 4 = ((4 * cid.x : Nat) : ℤ) by push_cast; ring, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
  have hzz4 := exactVal_add_w64_mod (bas := .s) hzz hcx4 (by omega) (by have := cf.hLq_128; omega)
  have htw64 := exactVal_cvt_w32_to_w64 (srcS := true) (dstS := false) htw (Nat.cast_nonneg _) (by omega)
  have hr_ex : exactVal envW M₀ t_1366 = some (.int ((4 * cid.x + t / 32 : Nat) : ℤ)) := by
    have h := exactVal_add_w64_mod (bas := .s) hzz4 htw64 (by omega) (by have := cf.hLq_128; omega)
    dsimp only [t_1366]
    simpa only [zero_add, show ((4 * cid.x : Nat) : ℤ) + ((t / 32 : Nat) : ℤ) = ((4 * cid.x + t / 32 : Nat) : ℤ) by push_cast; ring] using h
  have e0 := evalInt_of_exactVal_noMath (by decide) hb_ex
  have e1 := evalInt_of_exactVal_noMath (by decide) hr_ex
  have e2 := evalInt_of_exactVal_noMath (by decide) hh_ex
  have ec0 := evalInt_of_exactVal_noMath (by decide) hcol0_ex
  cases isW3 with
  | false =>
    change List.mapM (evalInt envW M₀) [t_1364, t_1366, t_1365, t_1367] = _
    rw [List.mapM_cons, e0, List.mapM_cons, e1, List.mapM_cons, e2, List.mapM_cons, ec0]; rfl
  | true =>
    have hcol2_ex : exactVal envW M₀ (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const 2) t_1367) =
        some (.int ((4 * (t % 32) + 2 : Nat) : ℤ)) := by
      have h := exactVal_add_w64_mod (bas := .s) (exactVal_const envW M₀ 2) hcol0_ex (by omega) (by omega)
      simpa only [show (2 : ℤ) + ((4 * (t % 32) : Nat) : ℤ) = ((4 * (t % 32) + 2 : Nat) : ℤ) by push_cast; ring] using h
    have ec2 := evalInt_of_exactVal_noMath (by decide) hcol2_ex
    change List.mapM (evalInt envW M₀) [t_1364, t_1366, t_1365, _] = _
    rw [List.mapM_cons, e0, List.mapM_cons, e1, List.mapM_cons, e2, List.mapM_cons, ec2]; rfl

/-- Unconditional functional correctness of `output.o` (`w_2`, `w_3`) under `SafeCombineAll`
alone — holds for ALL `1 < Nsplit ≤ 32` and ALL rows (including all-`-∞` rows). -/
theorem o_final_values :
    summary.WriteExactValueAt (memSpec (𝕜 := ℝ)) SafeCombineAll (fun _ _ _ _ _ _ => True) w_2 ∧
    summary.WriteExactValueAt (memSpec (𝕜 := ℝ)) SafeCombineAll (fun _ _ _ _ _ _ => True) w_3 := by
  have hboth : ∀ (isW3 : Bool),
      summary.WriteExactValueAt (memSpec (𝕜 := ℝ)) SafeCombineAll (fun _ _ _ _ _ _ => True) (if isW3 then w_3 else w_2) := by
    intro isW3 L M₀ (sz : Sizes) s i cuts env hsafe hL hM hcells hspec hpre _hcuts cid t iter
      hgrid hiter hguard hbase hruns layout hlay view hview idx hidx
    have cf := extract_coreFacts hsafe hL hspec hpre (Nat.zero_lt_of_lt hgrid.1)
    have hcx : cid.x < L.nctaid.x := hgrid.1
    have hcy : cid.y < L.nctaid.y := hgrid.2.1
    have hcz : cid.z < L.nctaid.z := hgrid.2.2.1
    have ht : t < 128 := by simpa [show summary.ntid = 128 from rfl] using hgrid.2.2.2
    have hw_meta : (if isW3 then w_3 else w_2).loop = none ∧
        (if isW3 then w_3 else w_2).elem.view = 0 ∧
        (if isW3 then w_3 else w_2).span = 2 := by cases isW3 <;> exact ⟨rfl, rfl, rfl⟩
    have hiter0 : iter = 0 := by rw [hw_meta.1] at hiter; exact hiter
    subst hiter0
    rw [hw_meta.1] at hbase hidx
    rw [write_o_indices_at (isW3 := isW3) cf hcx ht] at hidx; cases hidx
    have hr0 : 4 * cid.x + t / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    have hc0 : 4 * (t % 32) + (if isW3 then 2 else 0) < sz.D := by have := cf.hD; split_ifs <;> omega
    have hc1 : 4 * (t % 32) + (if isW3 then 2 else 0) + 1 < sz.D := by have := cf.hD; split_ifs <;> omega
    let r : Fin sz.Lq := ⟨4 * cid.x + t / 32, hr0⟩
    let c0 : Fin sz.D := ⟨4 * (t % 32) + (if isW3 then 2 else 0), hc0⟩
    let c1 : Fin sz.D := ⟨4 * (t % 32) + (if isW3 then 2 else 0) + 1, hc1⟩
    have hpv : exactVal env M₀ (if isW3 then w_3 else w_2).value =
        some (.pair
          (.num .bf16 (((∑ k : Fin sz.Nsplit, softmaxWeight i cf.hB cf.hH r k * i.oaccum k ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c0 : ℝ) : ExtReal ℝ)))
          (.num .bf16 (((∑ k : Fin sz.Nsplit, softmaxWeight i cf.hB cf.hH r k * i.oaccum k ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c1 : ℝ) : ExtReal ℝ)))) := by
      cases isW3 with
      | false =>
        have hhi := eval_one_col_fold cf hcx hcy hcz ht hbase (exactDefsRun_asNumerics hruns) 0 (by decide)
        have hlo := eval_one_col_fold cf hcx hcy hcz ht hbase (exactDefsRun_asNumerics hruns) 1 (by decide)
        exact exactVal_cvtPack_bf16x2 hhi hlo rfl rfl
      | true =>
        have hhi := eval_one_col_fold cf hcx hcy hcz ht hbase (exactDefsRun_asNumerics hruns) 2 (by decide)
        have hlo := eval_one_col_fold cf hcx hcy hcz ht hbase (exactDefsRun_asNumerics hruns) 3 (by decide)
        exact exactVal_cvtPack_bf16x2 hhi hlo rfl rfl
    refine ⟨_, hpv, ?_⟩
    intro k hk e he
    rw [hw_meta.2.2] at hk ⊢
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
            cases hptr : MemRead.intAt? L.param 112 .w64 with
            | none => lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hptr] at h1
            | some p0 => lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hptr] at h1; exact ⟨p0, h1.symm⟩
          obtain ⟨p0, rfl⟩ := hv1
          cases v2 with
          | int off => simp [SrcValue.add, SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.bf16] at hev; exact hev.2.symm
          | _ => simp [SrcValue.add] at hev
    have hB0 : 0 < sz.B := by have := cf.hB; omega
    have hH0 : 0 < sz.H := by have := cf.hH; omega
    have hbe0 : be = ⟨0, hB0⟩ := Fin.ext (by dsimp only; omega)
    have hhe0 : he' = ⟨0, hH0⟩ := Fin.ext (by dsimp only; omega)
    have hre0 : re = r := Fin.ext (by dsimp only [r]; omega)
    subst hbe0; subst hhe0; subst hre0
    let lse_s : Tensor (WithBot ℝ) [sz.B, sz.H, sz.Lq, sz.Nsplit] := fun b h q j => i.softmax_lseaccum j b h q
    let o_s : Tensor ℝ [sz.B, sz.H, sz.Lq, sz.Nsplit, sz.D] := fun b h q j => i.oaccum j b h q
    have hgoal_sum : ∀ (cFin : Fin sz.D), de = cFin →
        SrcValue.Same (decodeVal (SrcType.float .bf16) (.num .bf16
          (((∑ k_s : Fin sz.Nsplit, softmaxWeight i cf.hB cf.hH r k_s *
            i.oaccum k_s ⟨0, hB0⟩ ⟨0, hH0⟩ r cFin : ℝ) : ExtReal ℝ))))
          (some (.real ((((Tensor.matmul (Tensor.softmax lse_s) o_s)
            ⟨0, hB0⟩ ⟨0, hH0⟩ r de : ℝ) : ExtReal ℝ)))) := by
      intro cFin hde_eq; subst hde_eq
      refine srcValue_same_float_num ?_
      dsimp only [lse_s, o_s, Tensor.matmul, Tensor.MatMul.matmul, Tensor.memo, Tensor.memoBox, Tensor.Memo.get]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (· * _) (softmaxWeight_eq_spec i cf.hB cf.hH r j)
    rcases k with _ | _ | k
    · refine ⟨_, by rw [valElementOf_span2]; rfl, fun f_l _ p target hev => ?_⟩
      dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, cast_eq] at hev ⊢
      rw [htarget_bf16 _ p target hev, Spec.Lowering.srcValue_real]
      exact hgoal_sum c0 (Fin.ext (by change (de : ℕ) = 4 * (t % 32) + (if isW3 then 2 else 0); split_ifs at hde ⊢ <;> omega))
    · refine ⟨_, by rw [valElementOf_span2]; rfl, fun f_l _ p target hev => ?_⟩
      dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, cast_eq] at hev ⊢
      rw [htarget_bf16 _ p target hev, Spec.Lowering.srcValue_real]
      exact hgoal_sum c1 (Fin.ext (by change (de : ℕ) = 4 * (t % 32) + (if isW3 then 2 else 0) + 1; split_ifs at hde ⊢ <;> omega))
    · omega
  exact ⟨hboth false, hboth true⟩

set_option maxHeartbeats 4000000 in
/-- Full decoupled, release-clean Functional Correctness (`summary.AllFinalValuesUnder`) for
`flash_fwd_splitkv_combine_kernel` (sm100, `sm100_5917d5459a`, `Log_max_splits = 5`, `M = 32`) over `ℝ`
under `SafeCombineFinalValues`. -/
theorem final_values :
    summary.AllFinalValuesUnder (memSpec (𝕜 := ℝ)) SafeCombineFinalValues := by
  intro j hj L M₀ (sz : Sizes) (s : Unit) (i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq) cuts env hsafe_fv hL hM hcells hspec hpre hcuts cid t iter
    hgrid hiter hguard hbase hruns layout hlay view hview idx hidx
  have hj4 : j < 4 := by simpa [summary] using hj
  rcases j with _ | _ | _ | _ | j
  · -- `j = 0` (`w_0`: `output.softmax_lse`, `span = 1`)
    have cf := extract_coreFacts hsafe_fv.1 hL hspec hpre (Nat.zero_lt_of_lt hgrid.1)
    have hcx : cid.x < L.nctaid.x := hgrid.1
    have ht : t < 128 := by simpa [show summary.ntid = 128 from rfl] using hgrid.2.2.2
    have hiter0 : iter = 0 := hiter
    subst hiter0
    set envW := cutIterEnv cuts L cid t none 0
    have htid_w : envW .tid = some (.int t) := by simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
    have hv_w : ∀ v z, (if v == .tid then some (t : ℤ) else none) = some z → envW v = some (.int z) := by
      intro v z hv'; split_ifs at hv' with hv; cases hv'; rw [beq_iff_eq.mp hv]; exact htid_w
    have ht_ok : t < 128 ∧ t % 32 = 0 := by
      have hgd_ex : exactVal envW M₀ (.app2 (.pbin .and) t_872 t_873) = some (.int 1) := by
        change HoldsIn envW M₀ (.app2 (.pbin .and) t_872 t_873) at hguard
        rwa [exactVal, readExp_of_noMathOps (by decide)]
      have htid_g := (exactVal_pbin_and_eq_one hgd_ex).1
      have hchk_g : ((List.range 128).all fun t0 =>
          evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t_872 ==
            some (if t0 < 128 ∧ t0 % 32 = 0 then 1 else 0)) = true := by decide
      have hev_g := exactVal_of_evalPureIntOver (M₀ := M₀) hv_w (fun _ _ h => by cases h)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_g t (List.mem_range.mpr ht)))
      rw [htid_g] at hev_g; split_ifs at hev_g with h <;> simp_all
    have hr : 4 * cid.x + t / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    let r : Fin sz.Lq := ⟨4 * cid.x + t / 32, hr⟩
    let keep : Finset (Fin sz.Nsplit) := Finset.univ.filter (fun j => i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r ≠ ⊥)
    have hne : keep.Nonempty := by
      obtain ⟨s0, hs0_lt, v0, x0, hld0, hfp0⟩ := hsafe_fv.2 (4 * cid.x + t / 32) hr
      refine ⟨⟨s0, hs0_lt⟩, ?_⟩
      simp only [keep, Finset.mem_filter, Finset.mem_univ, true_and]
      have hld := (cf.hlse_load ⟨s0, hs0_lt⟩ r).2.2
      rw [hld0] at hld; cases hld
      simp only [FP.ofVal, Option.some.injEq] at hfp0
      intro hbot; rw [hbot, toExt_bot] at hfp0; simp at hfp0
    have hlse_val : exactVal env M₀ w_0.value =
        some (.num .fp32 ((Real.log (∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r))) : ℝ) : ExtReal ℝ)) := by
      exact eval_w0_lse cf hcx ht_ok.1 ht_ok.2 hbase hne
    -- Evaluate `w_0.elem.indicesAt envW M₀ = [0, 0, 4*cid.x + t/lanes]`:
    have hidx_w0 : idx = [0, 0, ((4 * cid.x + t / 32 : Nat) : ℤ)] := by
      have h464_w : exactVal envW M₀ (.var (.param 464 .w8)) = some (.int 0) := by
        rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_464]
      have h465_w : exactVal envW M₀ (.var (.param 465 .w8)) = some (.int 0) := by
        rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_465]
      have h465_0 : exactVal envW M₀ t_874 = some (.int 1) :=
        exactVal_setp_s64 (c := .eq) h465_w (exactVal_const _ _ 0) (by decide) (by decide) (by decide) (by decide)
      have h464_0 : exactVal envW M₀ t_875 = some (.int 1) :=
        exactVal_setp_s64 (c := .eq) h464_w (exactVal_const _ _ 0) (by decide) (by decide) (by decide) (by decide)
      have h465_and_464 : exactVal envW M₀ t_876 = some (.int 1) :=
        exactVal_pbin_and_11 h465_0 h464_0
      have hchk_r : ((List.range 128).all fun t0 =>
          evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t_8)) == some ((t0 / 32 : Nat) : ℤ)) = true := by decide
      have hr_tid := exactVal_of_evalPureIntOver (M₀ := M₀) hv_w (fun _ _ h => by cases h)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_r t (List.mem_range.mpr ht_ok.1)))
      have hcx_ev : exactVal envW M₀ (.var (.sreg .ctaidX)) = some (.int (cid.x : ℤ)) := by
        rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, Launch.sreg]
      have h96_ev : exactVal envW M₀ (.var (.param 96 .w32)) = some (.int 1) := by
        rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_96]
      have h180_ev : exactVal envW M₀ (.var (.param 180 .w32)) = some (.int (sz.Lq : ℤ)) := by
        rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_180]
      have hcx4 := exactVal_ibin_s64 (op := .mulLo) hcx_ev (exactVal_const envW M₀ 4) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (by decide) (by decide)
        (r := ((4 * cid.x : Nat) : ℤ)) (by simp only [IBin.eval, Option.map_some, Option.some.injEq]; rw [show (cid.x : ℤ) * 4 = ((4 * cid.x : Nat) : ℤ) by push_cast; ring, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
      have hrow64 : exactVal envW M₀ t_877 = some (.int ((4 * cid.x + t / 32 : Nat) : ℤ)) := by
        have h := exactVal_add_w64_mod (bas := .s) hcx4 hr_tid (by omega) (by have := cf.hLq_128; omega)
        dsimp only [t_877]
        simpa only [show ((4 * cid.x : Nat) : ℤ) + ((t / 32 : Nat) : ℤ) = ((4 * cid.x + t / 32 : Nat) : ℤ) by push_cast; ring] using h
      have hlq64 : exactVal envW M₀ t_878 = some (.int (sz.Lq : ℤ)) := exactVal_cvt_w32_to_w64 (dstS := false) h180_ev (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
      have hh64 : exactVal envW M₀ t_880 = some (.int 1) := exactVal_cvt_w32_to_w64 (dstS := false) h96_ev (by decide) (by decide)
      have hdiv : exactVal envW M₀ t_879 = some (.int 0) :=
        exactVal_ibin_s64 (op := .div) hrow64 hlq64 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := 0) (by
          simp only [IBin.eval, show (sz.Lq : ℤ) ≠ 0 by omega, show (sz.Lq : ℤ) ≠ -1 by omega, false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
          rw [Int.tdiv_eq_ediv_of_nonneg (Nat.cast_nonneg _), Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by omega)]; rfl)
      have hrem : exactVal envW M₀ t_884 = some (.int ((4 * cid.x + t / 32 : Nat) : ℤ)) :=
        exactVal_ibin_s64 (op := .rem) hrow64 hlq64 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := ((4 * cid.x + t / 32 : Nat) : ℤ)) (by
          simp only [IBin.eval, show (sz.Lq : ℤ) ≠ 0 by omega, show (sz.Lq : ℤ) ≠ -1 by omega, reduceCtorEq, false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
          rw [Int.tmod_eq_emod_of_nonneg (Nat.cast_nonneg _), Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega), Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
      have hi0 : evalInt envW M₀ w_0.elem.indices[0] = some 0 := evalInt_of_exactVal_noMath (by decide) (by
        simp only [w_0, List.getElem_cons_zero]
        rw [exactVal_selp_true h465_and_464]
        exact exactVal_ibin_s64 (op := .div) hdiv hh64 (by decide) (by decide) (by decide) (by decide) (r := 0) (by decide))
      have hi1 : evalInt envW M₀ w_0.elem.indices[1] = some 0 := evalInt_of_exactVal_noMath (by decide) (by
        simp only [w_0, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [exactVal_selp_true h465_and_464]
        exact exactVal_ibin_s64 (op := .rem) hdiv hh64 (by decide) (by decide) (by decide) (by decide) (r := 0) (by decide))
      have hi2 : evalInt envW M₀ w_0.elem.indices[2] = some ((4 * cid.x + t / 32 : Nat) : ℤ) := evalInt_of_exactVal_noMath (by decide) (by
        simp only [w_0, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [exactVal_selp_true h465_and_464]; exact hrem)
      change List.mapM (evalInt envW M₀) [w_0.elem.indices[0], w_0.elem.indices[1], w_0.elem.indices[2]] = some idx at hidx
      rw [List.mapM_cons, hi0, List.mapM_cons, hi1, List.mapM_cons, hi2] at hidx
      simp only [List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hidx
      exact hidx.symm
    subst hidx_w0
    refine ⟨_, hlse_val, ?_⟩
    intro k hk e he
    have hk0 : k = 0 := by change k < 1 at hk; omega
    subst hk0
    dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    dsimp only [summary, w_0, List.getElem_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
    injection hview with hv_eq; subst hv_eq
    rcases e with ⟨be, he', re, ⟨⟩⟩
    dsimp only [bumpLast, Shape.Index.toInts] at he
    injection he with hbe he; injection he with hhe he; injection he with hre _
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
            cases hptr : MemRead.intAt? L.param 160 .w64 with
            | none => lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hptr] at h1
            | some p0 => lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hptr] at h1; exact ⟨p0, h1.symm⟩
          obtain ⟨p0, rfl⟩ := hv1
          cases v2 with
          | int off => simp [SrcValue.add, SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32] at hev; exact hev.2.symm
          | _ => simp [SrcValue.add] at hev
    have hB0 : 0 < sz.B := by have := cf.hB; omega
    have hH0 : 0 < sz.H := by have := cf.hH; omega
    have hbe0 : be = ⟨0, hB0⟩ := Fin.ext (by dsimp only; omega)
    have hhe0 : he' = ⟨0, hH0⟩ := Fin.ext (by dsimp only; omega)
    have hre0 : re = r := Fin.ext (by dsimp only [r]; omega)
    subst hbe0; subst hhe0; subst hre0
    refine ⟨_, valElementOf_span1 _, fun f_l _ p target hev => ?_⟩
    dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec,
      Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
      Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, cast_eq] at hev ⊢
    rw [htarget_fp32 _ p target hev, Spec.Lowering.srcValue_extendedReal]
    refine srcValue_same_float_num_ext ?_
    dsimp only [Tensor.logsumexp, Tensor.Rows.reduceRows, Tensor.LogSumExp.lse, Tensor.Logit.toBot, id_eq,
      Tensor.memo, Tensor.memoBox, Tensor.Memo.get, Spec.Shape.Tensor, GetElem.getElem, Spec.log, Spec.exp]
    split_ifs with hcond
    · rfl
    · exact absurd hne hcond
  · -- `j = 1` (`w_1`: `unpadded_lse ≠ 0`, vacuous under `param 464 = 0`)
    exfalso
    have cf := extract_coreFacts hsafe_fv.1 hL hspec hpre (Nat.zero_lt_of_lt hgrid.1)
    have hiter0 : iter = 0 := hiter; subst hiter0
    set envW := cutIterEnv cuts L cid t none 0
    have hcta := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envW) cf hgrid.1 (fun _ _ _ _ _ _ => rfl)
    have hgd_ex : exactVal envW M₀ w_1.guard = some (.int 1) := by
      change HoldsIn envW M₀ w_1.guard at hguard
      rwa [exactVal, readExp_of_noMathOps (by decide)]
    have h1 := (exactVal_pbin_and_eq_one hgd_ex).1
    have hnot := (exactVal_pbin_and_eq_one h1).2
    have h0 : exactVal envW M₀ (.app1 .pnot t_873) = some (.int 0) :=
      exactVal_pnot_one hcta.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [h0] at hnot; cases hnot
  · -- `j = 2` (`w_2`: `output.o` low pair)
    exact o_final_values.1 L M₀ sz s i cuts env hsafe_fv.1 hL hM hcells hspec hpre hcuts cid t iter
      hgrid hiter hguard hbase hruns layout hlay view hview idx hidx
  · -- `j = 3` (`w_3`: `output.o` high pair)
    exact o_final_values.2 L M₀ sz s i cuts env hsafe_fv.1 hL hM hcells hspec hpre hcuts cid t iter
      hgrid hiter hguard hbase hruns layout hlay view hview idx hidx
  · omega

end Helpers

#print axioms o_final_values
#print axioms final_values

end FA_2.flash_fwd_splitkv_combine_kernel.sm100_5917d5459a.Functional
