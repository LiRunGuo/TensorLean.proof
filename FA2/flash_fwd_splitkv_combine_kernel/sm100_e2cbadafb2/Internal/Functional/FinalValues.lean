import FA2.flash_fwd_splitkv_combine_kernel.sm100_e2cbadafb2.Internal.Functional.Summary
import Reconstruct.FinalValue

/-!
# Standalone, Decoupled, Release-Clean Functional Correctness Proof (`FinalValues`) for
`flash_fwd_splitkv_combine_kernel` (sm100, `sm100_e2cbadafb2`, `Log_max_splits = 2`, `M = 4`)

Pure `ProofCore`-only (zero `Structural/`, zero `Numerics/`, zero `Check`, zero `ErrorBound`,
zero SMT, zero `sorryAx`, zero `native_decide`) functional correctness proof over `ℝ`:
1. `o_final_values`: exact value correctness of `output.o` (`w_2`, `w_3`) unconditionally under
   `SafeCombineAll` (for ALL `1 < Nsplit ≤ 4`, including all-`-∞` rows where `scale = 0`).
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
open _ZN5flash32flash_fwd_splitkv_combine_kernelI23Flash_fwd_kernel_traitsILi128ELi64ELi128ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi4ES3_EELi4ELi2ELb1EEEvNS_16Flash_fwd_paramsE
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template
  (flash_fwd_splitkv_combine_kernel_spec flash_fwd_splitkv_combine_kernel_In flash_fwd_splitkv_combine_kernel_Out)

namespace FA_2.flash_fwd_splitkv_combine_kernel.sm100_e2cbadafb2.Functional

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
`1 < Nsplit ≤ 4`. -/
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
    (htv : tv < 128) (hm : m < 32) :
    exactVal env M₀ (.app2 (.shr { basic := .u, width := .w32 }) a (.const 5)) =
      some (.int ((tv / 32 : Nat) : ℤ)) := by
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
    (htv : tv < 128) (hm : m < 32) (hbit : bit < 32) (hm' : (m ^^^ bit) = m') :
    exactVal env M₀
      (.app2 (.ibin .add { basic := .u, width := .w32 }) shlT
        (.app2 (.ibin .and { basic := .u, width := .w32 })
          (.app2 (.ibin .xor { basic := .b, width := .w32 }) par (.const bit))
          (.const 31))) =
      some (.int ((tv ^^^ m' : Nat) : ℤ)) := by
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
    (htv : tv < 16) (hm : m < 4) :
    exactVal env M₀ (.app2 (.setp .gt { basic := .u, width := .w32 }) idxT (.const 15)) =
      some (.int 0) := by
  have hlt : tv ^^^ m < 16 := by
    have : ∀ x < 16, ∀ y < 4, x ^^^ y < 16 := by decide
    exact this tv htv m hm
  have h := exactVal_setp_u32 (c := .gt) hidx (exactVal_const env M₀ 15)
  simp only [Cmp.eval, decide_eq_true_eq, show ¬ (15 < ((tv ^^^ m : Nat) : ℤ)) by omega, ↓reduceIte] at h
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
    (ha : MaxOk env M₀ f m ba a) (hb : MaxOk env M₀ f m bb b) (hbc : (ba ||| bb) = bc) :
    MaxOk env M₀ f m bc (.app2 (.fbin .max fMod .f32) a b) := by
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
    (hk : k < M)
    (ha : ∃ va, exactVal env M₀ a = some va ∧ FP.ofVal .fp32 va = some (toExt (f k)))
    (hb : ∃ vb, exactVal env M₀ b = some vb ∧ FP.ofVal .fp32 vb = some (m : ExtReal ℝ)) :
    SumOk env M₀ M (fun j => if f j = ⊥ then 0 else Real.exp (WithBot.unbotD 0 (f j) - m)) (1 <<< k)
      (.app1 (.fun1 .ex2 exMod .f32) (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) a b) (.const 1069066811))) := by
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
    (hdisj : (ba &&& bb) = 0) (hor : (ba ||| bb) = bc) :
    SumOk env M₀ M g bc (.app2 (.fbin .add fMod .f32) a b) := by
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
  hNsplit   : 1 < sz.Nsplit ∧ sz.Nsplit ≤ 4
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
  have hN_b : 1 < sz.Nsplit ∧ sz.Nsplit ≤ 4 := by omega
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
    exactVal env M₀ t_74 = some (.int (sz.Lq : ℤ)) ∧
    exactVal env M₀ t_75 = some (.int ((4 * cid.x : Nat) : ℤ)) ∧
    exactVal env M₀ t_42 = some (.int (if sz.Nsplit < 4 then 1 else 0)) ∧
    (4 ≤ sz.Nsplit → exactVal env M₀ t_43 = some (.int ((sz.Nsplit / 4 : Nat) : ℤ))) ∧
    exactVal env M₀ t_92 = some (.int ((sz.Nsplit % 4 : Nat) : ℤ)) ∧
    exactVal env M₀ t_93 = some (.int ((sz.Nsplit % 4 : Nat) : ℤ)) ∧
    exactVal env M₀ t_245 = some (.int 0) ∧
    exactVal env M₀ t_246 = some (.int (if sz.Nsplit % 4 = 0 then 1 else 0)) ∧
    exactVal env M₀ t_98 = some (.int 1) ∧
    exactVal env M₀ t_79 = some (.int ((sz.Lq * 128 : Nat) : ℤ)) ∧
    exactVal env M₀ t_86 = some (.int ((4 * (sz.Lq * 128) : Nat) : ℤ)) ∧
    exactVal env M₀ t_80 = some (.int ((16 * (sz.Lq * 128) : Nat) : ℤ)) := by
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
  have hLq32 : exactVal env M₀ t_74 = some (.int (sz.Lq : ℤ)) :=
    exactVal_cvt_w64_to_w32 ht3 (Nat.cast_nonneg _) (by omega)
  have h4cx32 : exactVal env M₀ t_75 = some (.int ((4 * cid.x : Nat) : ℤ)) :=
    exactVal_cvt_w64_to_w32 ht4 (Nat.cast_nonneg _) (by omega)
  have hns_lt4 : exactVal env M₀ t_42 = some (.int (if sz.Nsplit < 4 then 1 else 0)) := by
    have h := exactVal_setp_u32 (c := .lt) h444 (exactVal_const env M₀ 4)
    simp only [Cmp.eval, decide_eq_true_eq] at h
    dsimp only [t_42]
    simpa only [show ((sz.Nsplit : ℤ) < 4) ↔ (sz.Nsplit < 4) by omega] using h
  have htrips_main : 4 ≤ sz.Nsplit → exactVal env M₀ t_43 = some (.int ((sz.Nsplit / 4 : Nat) : ℤ)) := by
    intro hge4
    have hand := exactVal_and_b32_c (m := 2147483644) h444 (by omega) (by decide)
    have hand_eq : (sz.Nsplit &&& 2147483644) = 4 * (sz.Nsplit / 4) := by
      have : ∀ n ≤ 4, (n &&& 2147483644) = 4 * (n / 4) := by decide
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
  have hrem4 : exactVal env M₀ t_92 = some (.int ((sz.Nsplit % 4 : Nat) : ℤ)) := by
    have h := exactVal_and_b32_c (m := 3) h444 (by omega) (by decide)
    have heq : (sz.Nsplit &&& 3) = sz.Nsplit % 4 := by
      have : ∀ n ≤ 4, (n &&& 3) = n % 4 := by decide
      exact this sz.Nsplit hN_b.2
    rwa [heq] at h
  have htrips_rem : exactVal env M₀ t_93 = some (.int ((sz.Nsplit % 4 : Nat) : ℤ)) := by
    have hcvt := exactVal_cvt_w32_to_w64 (srcS := false) (dstS := false) hrem4 (Nat.cast_nonneg _) (by omega)
    have hsub : exactVal env M₀ (.app2 (.ibin .sub { basic := .s, width := .w64 })
        (.app1 (.cvt false .w32 false .w64 .w64) t_92) (.const 1)) =
        some (.int ((((sz.Nsplit % 4 : Nat) : ℤ) - 1) % 2 ^ 64)) :=
      exactVal_ibin_s64 hcvt (exactVal_const env M₀ 1) (Nat.cast_nonneg _) (by omega) (by decide) (by decide) rfl
    by_cases hr0 : sz.Nsplit % 4 = 0
    · rw [hr0] at hsub ⊢
      have hsub' : exactVal env M₀ (.app2 (.ibin .sub { basic := .s, width := .w64 })
          (.app1 (.cvt false .w32 false .w64 .w64) t_92) (.const 1)) = some (.int (2 ^ 64 - 1)) := by
        simpa using hsub
      exact exactVal_app2_int rfl hsub' (exactVal_const env M₀ 1) (by decide)
    · have hsub' : exactVal env M₀ (.app2 (.ibin .sub { basic := .s, width := .w64 })
          (.app1 (.cvt false .w32 false .w64 .w64) t_92) (.const 1)) = some (.int ((sz.Nsplit % 4 - 1 : Nat) : ℤ)) := by
        have hs : (((sz.Nsplit % 4 : Nat) : ℤ) - 1) % 2 ^ 64 = ((sz.Nsplit % 4 - 1 : Nat) : ℤ) := by
          rw [show ((sz.Nsplit % 4 : Nat) : ℤ) - 1 = ((sz.Nsplit % 4 - 1 : Nat) : ℤ) by omega]
          exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
        rwa [hs] at hsub
      have ha := exactVal_add_w64_mod (bas := .s) hsub' (exactVal_const env M₀ 1) (by omega) (by omega)
      dsimp only [t_93]
      simpa only [show ((sz.Nsplit % 4 - 1 : Nat) : ℤ) + 1 = ((sz.Nsplit % 4 : Nat) : ℤ) by omega] using ha
  have hns_lt1 : exactVal env M₀ t_245 = some (.int 0) := by
    have h := exactVal_setp_s32 (c := .lt) h444 (exactVal_const env M₀ 1) (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Cmp.eval, decide_eq_true_eq, show ¬ ((sz.Nsplit : ℤ) < 1) by omega, ↓reduceIte] at h
    exact h
  have hrem_eq0 : exactVal env M₀ t_246 = some (.int (if sz.Nsplit % 4 = 0 then 1 else 0)) := by
    have h := exactVal_setp_s32 (c := .eq) hrem4 (exactVal_const env M₀ 0) (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Cmp.eval, decide_eq_true_eq] at h
    dsimp only [t_246]
    simpa only [show (((sz.Nsplit % 4 : Nat) : ℤ) = 0) ↔ (sz.Nsplit % 4 = 0) by omega] using h
  have hunpad0 : exactVal env M₀ t_98 = some (.int 1) :=
    exactVal_app2_int rfl (exactVal_app1_int rfl h464 rfl) (exactVal_const env M₀ 0) rfl
  have hstr1_32 : exactVal env M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) t_74 (.var (.param 204 .w32))) =
      some (.int ((sz.Lq * 128 : Nat) : ℤ)) := by
    refine exactVal_ibin_s32 hLq32 h204 (Nat.cast_nonneg _) hLq_lt31 (by decide) (by decide) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    rw [show (sz.Lq : ℤ) * 128 = ((sz.Lq * 128 : Nat) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)]
  have hstr1 : exactVal env M₀ t_79 = some (.int ((sz.Lq * 128 : Nat) : ℤ)) :=
    exactVal_cvt_w32_to_w64 hstr1_32 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
  have hstr4 : exactVal env M₀ t_86 = some (.int ((4 * (sz.Lq * 128) : Nat) : ℤ)) := by
    have h := exactVal_shl_w64 (bas := .b) (k := 2) hstr1 (Nat.cast_nonneg _) (by decide) (by decide) (by have := cf.hLq_128; simp; omega)
    dsimp only [t_86]
    simpa only [show ((sz.Lq * 128 : Nat) : ℤ) * 2 ^ (2 : ℤ).toNat = ((4 * (sz.Lq * 128) : Nat) : ℤ) by push_cast; ring] using h
  have hstr16 : exactVal env M₀ t_80 = some (.int ((16 * (sz.Lq * 128) : Nat) : ℤ)) := by
    have h := exactVal_shl_w64 (bas := .b) (k := 4) hstr1 (Nat.cast_nonneg _) (by decide) (by decide) (by have := cf.hLq_128; simp; omega)
    dsimp only [t_80]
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
    (ht' : t' < 16) (hsp : t' / 4 < sz.Nsplit)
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
  have hchk : ((List.range 16).all fun u =>
      evalPureIntOver (fun v => if v == .tid then some (u : ℤ) else none) (fun _ => none) (t_8) == some ((u / 4 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (u : ℤ) else none) (fun _ => none) (t_7) == some ((u % 4 : Nat) : ℤ)) = true := by decide
  have hc := List.all_eq_true.mp hchk t' (List.mem_range.mpr ht')
  simp only [Bool.and_eq_true] at hc
  have ht0_64 := exactVal_of_evalPureIntOver (M₀ := M₀) hv (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1)
  have ht6 := exactVal_of_evalPureIntOver (M₀ := M₀) hv (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2)
  have h168 : exactVal envT M₀ (.var (.param 168 .w64)) = some (.int (paramInt L 168 .w64)) := by
    rw [exactVal_var]; simp only [envT, envAt, reduceCtorEq, ↓reduceIte]
    rw [hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_168]
  have hmul : exactVal envT M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) t_3 (t_8)) =
      some (.int (((t' / 4) * sz.Lq : Nat) : ℤ)) := by
    refine exactVal_ibin_s64 hcta.2.2.1 ht0_64 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    have hm : (sz.Lq : ℤ) * ((t' / 4 : Nat) : ℤ) = (((t' / 4) * sz.Lq : Nat) : ℤ) := by push_cast; ring
    have hlt : (((t' / 4) * sz.Lq : Nat) : ℤ) < 2 ^ 64 := by have := cf.hLq_128; have h1 : (t' / 4) * sz.Lq ≤ 4 * sz.Lq := Nat.mul_le_mul_right sz.Lq (by omega); omega
    rw [hm, Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt]
  have hrow := exactVal_add_w64_mod (bas := .s) hcta.2.2.2.1 ht6 (by omega) (by have := cf.hLq_128; omega)
  have hidx := exactVal_add_w64_mod (bas := .s) hrow hmul (by omega) (by have := cf.hLq_128; have h1 : (t' / 4) * sz.Lq ≤ 4 * sz.Lq := Nat.mul_le_mul_right sz.Lq (by omega); omega)
  have hidx_eq : ((4 * cid.x : Nat) : ℤ) + ((t' % 4 : Nat) : ℤ) + (((t' / 4) * sz.Lq : Nat) : ℤ) =
      (((t' / 4) * sz.Lq + (4 * cid.x + t' % 4) : Nat) : ℤ) := by push_cast; ring
  rw [hidx_eq] at hidx
  have hsh := exactVal_shl_w64 (bas := .b) (k := 2) hidx (Nat.cast_nonneg _) (by decide) (by decide) (by have := cf.hLq_128; have h1 : (t' / 4) * sz.Lq ≤ 4 * sz.Lq := Nat.mul_le_mul_right sz.Lq (by omega); simp only [show (2 : ℤ).toNat = 2 from rfl]; omega)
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
    (htv : tv < 16)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : asNumerics.ExactDefsRun env M₀) :
    have hr : 4 * cid.x + tv / 4 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    ∃ v : Val ℝ, exactVal (envAt env 0 (tv : ℤ) kv) M₀ rd_3.body = some v ∧
      FP.ofVal .fp32 v = some (toExt (rowLse i cf.hB cf.hH ⟨4 * cid.x + tv / 4, hr⟩ (tv % 4))) := by
  intro hr
  set envT := envAt env 0 (tv : ℤ) kv
  have htid : envT .tid = some (.int tv) := by simp [envT, envAt]
  have hv : ∀ v z, (if v == .tid then some (tv : ℤ) else none) = some z → envT v = some (.int z) := by
    intro v z hv'; split_ifs at hv' with h; cases hv'; rw [beq_iff_eq.mp h]; exact htid
  have hchk : ((List.range 16).all fun u =>
      evalPureIntOver (fun v => if v == .tid then some (u : ℤ) else none) (fun _ => none) t_39 == some ((4 * (u % 4) + u / 4 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (u : ℤ) else none) (fun _ => none) t_40 == some ((u % 4 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (u : ℤ) else none) (fun _ => none) t_41 == some 1 &&
      evalPureIntOver (fun v => if v == .tid then some (u : ℤ) else none) (fun _ => none)
        (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .and { basic := .b, width := .w32 }) t_39 (.const 3))) == some ((u / 4 : Nat) : ℤ)) = true := by decide
  have hc := List.all_eq_true.mp hchk tv (List.mem_range.mpr htv)
  simp only [Bool.and_eq_true] at hc
  have hu := exactVal_of_evalPureIntOver (M₀ := M₀) hv (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.1)
  have hsp := exactVal_of_evalPureIntOver (M₀ := M₀) hv (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.1.2)
  have hhit := exactVal_of_evalPureIntOver (M₀ := M₀) hv (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1.2)
  have hrow := exactVal_of_evalPureIntOver (M₀ := M₀) hv (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2)
  have htid_b : ∃ z, exactVal envT M₀ (.var .tid) = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ 63 := ⟨tv, by rw [exactVal_var]; exact htid, Nat.cast_nonneg _, by omega⟩
  have hu_b : ∃ z, exactVal envT M₀ t_39 = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ 63 := ⟨_, hu, Nat.cast_nonneg _, by omega⟩
  have hgd := exactVal_pbin_or_1l hhit (exactVal_pbin_and_01 (exactVal_setp_s64_01 hu_b htid_b) ⟨1, hhit, Or.inr rfl⟩)
  dsimp only [rd_3]
  rw [exactVal_selp_true hgd]
  have h444 : exactVal envT M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)) := by
    rw [exactVal_var]; simp only [envT, envAt, reduceCtorEq, ↓reduceIte]
    rw [hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_444]
  have hge := exactVal_setp_s32 (c := .ge) hsp h444 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
  by_cases hsp_lt : tv % 4 < sz.Nsplit
  · have hge0 : exactVal envT M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) t_40 (.var (.param 444 .w32))) = some (.int 0) := by
      simp only [Cmp.eval, decide_eq_true_eq, ge_iff_le] at hge; rw [if_neg (by omega)] at hge; exact hge
    rw [exactVal_selp_false hge0 (by decide)]
    have hcta := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envT) cf hcx (fun v hv hs hnt hni _ => by
      simp only [envT, envAt, hnt, hni 0, ↓reduceIte]
      rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
    have hle := exactVal_setp_s64 (c := .le) hcta.2.2.2.2.1 hrow (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega)
    have hle0 : exactVal envT M₀ (.app2 (.setp .le { basic := .s, width := .w64 }) t_5
        (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .and { basic := .b, width := .w32 }) t_39 (.const 3)))) = some (.int 0) := by
      simp only [Cmp.eval, decide_eq_true_eq] at hle; rw [if_neg (by omega)] at hle; exact hle
    rw [exactVal_selp_false hle0 (by decide)]
    have hrd1 := exactVal_readOf (N := asNumerics) (d := rd_1) (tTerm := t_39) (kTerm := .var (.iter 0))
      (tv := ((4 * (tv % 4) + tv / 4 : Nat) : ℤ)) (kv := kv) hruns ((EnvGlobalAgree.refl env).envAt 0 tv kv)
      (List.mem_of_getElem? (i := 1) rfl) hu (by rw [exactVal_var]; simp [envT, envAt])
    dsimp only [rd_1] at hrd1
    rw [hrd1]
    have hu_lt : 4 * (tv % 4) + tv / 4 < 16 := by omega
    have hu_div : (4 * (tv % 4) + tv / 4) / 4 = tv % 4 := by omega
    have hev1 := eval_rd1_lseaccum (t' := 4 * (tv % 4) + tv / 4) (kv := kv) cf hcx hu_lt (by omega) hbase
    dsimp only [rd_1] at hev1
    rw [hev1]
    refine ⟨_, rfl, ?_⟩
    simp only [FP.ofVal, rowLse, hsp_lt, ↓reduceDIte]
    refine congrArg (fun x => some (toExt x)) ?_
    congr 1
    · exact Fin.ext hu_div
    · exact Fin.ext (by dsimp only; omega)
  · have hge1 : exactVal envT M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) t_40 (.var (.param 444 .w32))) = some (.int 1) := by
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
    (r : Fin sz.Lq) (hN : sz.Nsplit ≤ 4)
    (hne : (Finset.univ.filter (fun j : Fin sz.Nsplit => i.softmax_lseaccum j ⟨0, by omega⟩ ⟨0, by omega⟩ r ≠ ⊥)).Nonempty) :
    ∃ m : ℝ, (∀ s < 4, toExt (rowLse i hB hH r s) ≤ (m : ExtReal ℝ)) ∧
      (∃ s < 4, toExt (rowLse i hB hH r s) = (m : ExtReal ℝ)) := by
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
  (k / 4) * 4 + ((base % 4) ^^^ (k % 4))

private theorem permLane_inv (base : Nat) (k : Nat) (hk : k < 4) :
    permLane base k < 4 ∧ permLane base (permLane base k) = k := by
  have hall : ((List.range 4).all fun b => (List.range 4).all fun j =>
      let y := (j / 4) * 4 + (b ^^^ (j % 4))
      decide (y < 4 ∧ (y / 4) * 4 + (b ^^^ (y % 4)) = j)) = true := by decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp hall (base % 4) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))) k (List.mem_range.mpr hk)
  exact of_decide_eq_true h

private theorem sum_range_permLane (base : Nat) (h : Nat → ℝ) :
    (∑ k ∈ Finset.range 4, h (permLane base k)) = ∑ s ∈ Finset.range 4, h s := by
  refine Finset.sum_bij (fun k _ => permLane base k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk; exact Finset.mem_range.mpr (permLane_inv base k (Finset.mem_range.mp hk)).1
  · intro a ha b hb hab
    have := congrArg (permLane base) hab
    rw [(permLane_inv base a (Finset.mem_range.mp ha)).2, (permLane_inv base b (Finset.mem_range.mp hb)).2] at this
    exact this
  · intro s hs
    exact ⟨permLane base s, Finset.mem_range.mpr (permLane_inv base s (Finset.mem_range.mp hs)).1, (permLane_inv base s (Finset.mem_range.mp hs)).2⟩

private theorem sum_range_M_eq_keep {sz : Sizes} (i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq) (hB : sz.B = 1) (hH : sz.H = 1)
    (r : Fin sz.Lq) (hN : sz.Nsplit ≤ 4) (m : ℝ) :
    (∑ s ∈ Finset.range 4, if rowLse i hB hH r s = ⊥ then (0 : ℝ) else Real.exp (WithBot.unbotD 0 (rowLse i hB hH r s) - m)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin sz.Nsplit => i.softmax_lseaccum j ⟨0, by omega⟩ ⟨0, by omega⟩ r ≠ ⊥),
        Real.exp (WithBot.unbotD 0 (i.softmax_lseaccum j ⟨0, by omega⟩ ⟨0, by omega⟩ r) - m) := by
  rw [show (4 : Nat) = sz.Nsplit + (4 - sz.Nsplit) by omega, Finset.sum_range_add]
  have htail : ∑ x ∈ Finset.range (4 - sz.Nsplit),
      (if rowLse i hB hH r (sz.Nsplit + x) = ⊥ then (0 : ℝ) else Real.exp (WithBot.unbotD 0 (rowLse i hB hH r (sz.Nsplit + x)) - m)) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp [rowLse, show ¬ (sz.Nsplit + x < sz.Nsplit) by omega]
  rw [htail, add_zero, Finset.sum_filter, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hlt := Finset.mem_range.mp hs
  simp only [rowLse, hlt, ↓reduceDIte]
  by_cases hb : i.softmax_lseaccum ⟨s, hlt⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ r = ⊥ <;> simp [hb]

set_option maxHeartbeats 8000000 in
private theorem eval_rd2_scale
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t tv : Nat} {kv : ℤ}
    (cf : CoreFacts L M₀ sz i) (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (htv_act : tv < 16) (hsp : tv % 4 < sz.Nsplit)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : asNumerics.ExactDefsRun env M₀) :
    have hr : 4 * cid.x + tv / 4 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    exactVal (envAt env 0 (tv : ℤ) kv) M₀ rd_2.body =
      some (.num .fp32 ((softmaxWeight i cf.hB cf.hH ⟨4 * cid.x + tv / 4, hr⟩ ⟨tv % 4, hsp⟩ : ℝ) : ExtReal ℝ)) := by
  intro hr
  set envT := envAt env 0 (tv : ℤ) kv
  have htv_lt128 : tv < 128 := by omega
  let r : Fin sz.Lq := ⟨4 * cid.x + tv / 4, hr⟩
  let keep : Finset (Fin sz.Nsplit) := Finset.univ.filter (fun j => i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r ≠ ⊥)
  let fRow (k : Nat) : WithBot ℝ := rowLse i cf.hB cf.hH r (permLane tv k)
  let fExt (k : Nat) : ExtReal ℝ := toExt (fRow k)
  have htid_0 : exactVal envT M₀ (.var .tid) = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := by
    rw [exactVal_var]; simp [envT, envAt]
  have hiter_ex : exactVal envT M₀ (.var (.iter 0)) = some (.int kv) := by
    rw [exactVal_var]; simp [envT, envAt]
  have hleaf_bare : ∀ {idxT : SymTerm} {m_x : Nat},
      exactVal envT M₀ idxT = some (.int ((tv ^^^ m_x : Nat) : ℤ)) → m_x < 4 →
      ∃ v, exactVal envT M₀ (.app2 (.readOf 0 151 0) idxT (.var (.iter 0))) = some v ∧
        FP.ofVal .fp32 v = some (fExt m_x) := by
    intro idxT m_x hidx hm
    have hxor_props : tv ^^^ m_x < 16 ∧ (tv ^^^ m_x) / 4 = tv / 4 ∧ (tv ^^^ m_x) % 4 = (tv % 4) ^^^ m_x := by
      have : ∀ x < 16, ∀ y < 4, x ^^^ y < 16 ∧ (x ^^^ y) / 4 = x / 4 ∧ (x ^^^ y) % 4 = (x % 4) ^^^ y := by decide
      exact this tv htv_act m_x hm
    have hrd3 := exactVal_readOf (N := asNumerics) (d := rd_3) (tTerm := idxT) (kTerm := .var (.iter 0))
      (tv := ((tv ^^^ m_x : Nat) : ℤ)) (kv := kv) hruns ((EnvGlobalAgree.refl env).envAt 0 tv kv)
      (List.mem_of_getElem? (i := 3) rfl) hidx hiter_ex
    dsimp only [rd_3] at hrd3
    rw [hrd3]
    obtain ⟨v, hv, hfp⟩ := eval_rd3_sLSE (tv := tv ^^^ m_x) (kv := kv) cf hcx hxor_props.1 hbase hruns
    refine ⟨v, hv, ?_⟩
    have hpm : permLane tv m_x = (tv ^^^ m_x) % 4 := by
      simp only [permLane, Nat.div_eq_of_lt hm, zero_mul, zero_add, Nat.mod_eq_of_lt hm, hxor_props.2.2]
    have hr_eq : (⟨4 * cid.x + (tv ^^^ m_x) / 4, by have := cf.hgx; have := cf.hLq_mod4; omega⟩ : Fin sz.Lq) = r :=
      Fin.ext (by dsimp [r]; omega)
    simpa [fExt, fRow, hpm, hr_eq] using hfp
  have hleaf_selp : ∀ {gtT idxT : SymTerm} {m_x : Nat},
      exactVal envT M₀ gtT = some (.int 0) →
      exactVal envT M₀ idxT = some (.int ((tv ^^^ m_x : Nat) : ℤ)) → m_x < 4 →
      ∃ v, exactVal envT M₀ (.app3 .selp gtT (.const 4286578688) (.app2 (.readOf 0 151 0) idxT (.var (.iter 0)))) = some v ∧
        FP.ofVal .fp32 v = some (fExt m_x) := by
    intro gtT idxT m_x hgt hidx hm
    rw [exactVal_selp_false hgt (by decide)]
    exact hleaf_bare hidx hm
  by_cases hne : keep.Nonempty
  · obtain ⟨m, hm_le, ⟨s0, hs0_lt, hs0_eq⟩⟩ := exists_row_max i cf.hB cf.hH r cf.hNsplit.2 hne
    have hf_le : ∀ k < 4, fExt k ≤ (m : ExtReal ℝ) := fun k hk => hm_le _ (permLane_inv tv k hk).1
    have hf_att : ∃ k < 4, fExt k = (m : ExtReal ℝ) :=
      ⟨permLane tv s0, (permLane_inv tv s0 hs0_lt).1, by simp only [fExt, fRow, (permLane_inv tv s0 hs0_lt).2, hs0_eq]⟩
    let gExp (k : Nat) : ℝ := if fRow k = ⊥ then 0 else Real.exp (WithBot.unbotD 0 (fRow k) - m)
    have h_t_9 : exactVal envT M₀ t_9 = some (.int 0) := (exactVal_gt_active htid_0 htv_act (by decide : 0 < 4))
    have h_t_10 : ∃ v, exactVal envT M₀ t_10 = some v ∧ FP.ofVal .fp32 v = some (fExt 0) := (hleaf_selp h_t_9 htid_0 (by decide : 0 < 4))
    have h_t_11 : exactVal envT M₀ t_11 = some (.int ((tv / 32 : Nat) : ℤ)) := (exactVal_shr5_xor htid_0 htv_lt128 (by decide : 0 < 32))
    have h_t_12 : exactVal envT M₀ t_12 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 h_t_11 htv_lt128)
    have h_t_13 : exactVal envT M₀ t_13 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl h_t_12 htid_0 htv_lt128 (by decide : 0 < 32) (by decide : 2 < 32) (by decide : (0 ^^^ 2) = 2))
    have h_t_14 : ∃ v, exactVal envT M₀ t_14 = some v ∧ FP.ofVal .fp32 v = some (fExt 2) := (hleaf_selp (exactVal_gt_active h_t_13 htv_act (by decide : 2 < 4)) h_t_13 (by decide : 2 < 4))
    have h_t_15 : exactVal envT M₀ t_15 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl h_t_12 htid_0 htv_lt128 (by decide : 0 < 32) (by decide : 1 < 32) (by decide : (0 ^^^ 1) = 1))
    have h_t_16 : ∃ v, exactVal envT M₀ t_16 = some v ∧ FP.ofVal .fp32 v = some (fExt 1) := (hleaf_selp (exactVal_gt_active h_t_15 htv_act (by decide : 1 < 4)) h_t_15 (by decide : 1 < 4))
    have h_t_17 : exactVal envT M₀ t_17 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_15 htv_lt128 (by decide : 1 < 32)) htv_lt128)
    have h_t_18 : exactVal envT M₀ t_18 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl h_t_17 h_t_15 htv_lt128 (by decide : 1 < 32) (by decide : 2 < 32) (by decide : (1 ^^^ 2) = 3))
    have h_t_19 : ∃ v, exactVal envT M₀ t_19 = some v ∧ FP.ofVal .fp32 v = some (fExt 3) := (hleaf_selp (exactVal_gt_active h_t_18 htv_act (by decide : 3 < 4)) h_t_18 (by decide : 3 < 4))
    have h_t_20 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 10 t_20 := (maxOk_max (maxOk_leaf h_t_16 (hf_le 1 (by decide : 1 < 4))) (maxOk_leaf h_t_19 (hf_le 3 (by decide : 3 < 4))) (by decide : (2 ||| 8) = 10))
    have h_t_21 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 15 t_21 := (maxOk_max (maxOk_max (maxOk_leaf h_t_10 (hf_le 0 (by decide : 0 < 4))) (maxOk_leaf h_t_14 (hf_le 2 (by decide : 2 < 4))) (by decide : (1 ||| 4) = 5)) h_t_20 (by decide : (5 ||| 10) = 15))
    have h_t_22 : ∃ v, exactVal envT M₀ t_22 = some v ∧ FP.ofVal .fp32 v = some (m : ExtReal ℝ) := (maxOk_msafe_fin (M := 4) h_t_21 hf_att (by decide))
    have h_t_23 : exactVal envT M₀ t_23 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_13 htv_lt128 (by decide : 2 < 32)) htv_lt128)
    have h_t_24 : exactVal envT M₀ t_24 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl h_t_23 h_t_13 htv_lt128 (by decide : 2 < 32) (by decide : 2 < 32) (by decide : (2 ^^^ 2) = 0))
    have h_t_25 : exactVal envT M₀ t_25 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl h_t_23 h_t_13 htv_lt128 (by decide : 2 < 32) (by decide : 1 < 32) (by decide : (2 ^^^ 1) = 3))
    have h_t_26 : exactVal envT M₀ t_26 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (exactVal_shl5_div32 (exactVal_shr5_xor h_t_25 htv_lt128 (by decide : 3 < 32)) htv_lt128) h_t_25 htv_lt128 (by decide : 3 < 32) (by decide : 2 < 32) (by decide : (3 ^^^ 2) = 1))
    have h_t_27 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 15 t_27 := (maxOk_max (maxOk_max (maxOk_leaf h_t_14 (hf_le 2 (by decide : 2 < 4))) (maxOk_leaf (hleaf_selp (exactVal_gt_active h_t_24 htv_act (by decide : 0 < 4)) h_t_24 (by decide : 0 < 4)) (hf_le 0 (by decide : 0 < 4))) (by decide : (4 ||| 1) = 5)) (maxOk_max (maxOk_leaf (hleaf_selp (exactVal_gt_active h_t_25 htv_act (by decide : 3 < 4)) h_t_25 (by decide : 3 < 4)) (hf_le 3 (by decide : 3 < 4))) (maxOk_leaf (hleaf_selp (exactVal_gt_active h_t_26 htv_act (by decide : 1 < 4)) h_t_26 (by decide : 1 < 4)) (hf_le 1 (by decide : 1 < 4))) (by decide : (8 ||| 2) = 10)) (by decide : (5 ||| 10) = 15))
    have h_t_28 : exactVal envT M₀ t_28 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl h_t_17 h_t_15 htv_lt128 (by decide : 1 < 32) (by decide : 1 < 32) (by decide : (1 ^^^ 1) = 0))
    have h_t_29 : exactVal envT M₀ t_29 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (exactVal_shl5_div32 (exactVal_shr5_xor h_t_28 htv_lt128 (by decide : 0 < 32)) htv_lt128) h_t_28 htv_lt128 (by decide : 0 < 32) (by decide : 2 < 32) (by decide : (0 ^^^ 2) = 2))
    have h_t_30 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 15 t_30 := (maxOk_max h_t_20 (maxOk_max (maxOk_leaf (hleaf_selp (exactVal_gt_active h_t_28 htv_act (by decide : 0 < 4)) h_t_28 (by decide : 0 < 4)) (hf_le 0 (by decide : 0 < 4))) (maxOk_leaf (hleaf_selp (exactVal_gt_active h_t_29 htv_act (by decide : 2 < 4)) h_t_29 (by decide : 2 < 4)) (hf_le 2 (by decide : 2 < 4))) (by decide : (1 ||| 4) = 5)) (by decide : (10 ||| 5) = 15))
    have h_t_31 : exactVal envT M₀ t_31 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_18 htv_lt128 (by decide : 3 < 32)) htv_lt128)
    have h_t_32 : exactVal envT M₀ t_32 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl h_t_31 h_t_18 htv_lt128 (by decide : 3 < 32) (by decide : 2 < 32) (by decide : (3 ^^^ 2) = 1))
    have h_t_33 : exactVal envT M₀ t_33 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl h_t_31 h_t_18 htv_lt128 (by decide : 3 < 32) (by decide : 1 < 32) (by decide : (3 ^^^ 1) = 2))
    have h_t_34 : exactVal envT M₀ t_34 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (exactVal_shl5_div32 (exactVal_shr5_xor h_t_33 htv_lt128 (by decide : 2 < 32)) htv_lt128) h_t_33 htv_lt128 (by decide : 2 < 32) (by decide : 2 < 32) (by decide : (2 ^^^ 2) = 0))
    have h_t_35 : MaxOk envT M₀ fExt (m : ExtReal ℝ) 15 t_35 := (maxOk_max (maxOk_max (maxOk_leaf h_t_19 (hf_le 3 (by decide : 3 < 4))) (maxOk_leaf (hleaf_selp (exactVal_gt_active h_t_32 htv_act (by decide : 1 < 4)) h_t_32 (by decide : 1 < 4)) (hf_le 1 (by decide : 1 < 4))) (by decide : (8 ||| 2) = 10)) (maxOk_max (maxOk_leaf (hleaf_selp (exactVal_gt_active h_t_33 htv_act (by decide : 2 < 4)) h_t_33 (by decide : 2 < 4)) (hf_le 2 (by decide : 2 < 4))) (maxOk_leaf (hleaf_selp (exactVal_gt_active h_t_34 htv_act (by decide : 0 < 4)) h_t_34 (by decide : 0 < 4)) (hf_le 0 (by decide : 0 < 4))) (by decide : (4 ||| 1) = 5)) (by decide : (10 ||| 5) = 15))
    have h_t_36 : SumOk envT M₀ 4 gExp 15 t_36 := (sumOk_add (sumOk_add (sumOk_leaf_fin (M := 4) (k := 0) (by decide) h_t_10 h_t_22) (sumOk_leaf_fin (M := 4) (k := 2) (by decide) h_t_14 (maxOk_msafe_fin (M := 4) h_t_27 hf_att (by decide))) (by decide : (1 &&& 4) = 0) (by decide : (1 ||| 4) = 5)) (sumOk_add (sumOk_leaf_fin (M := 4) (k := 1) (by decide) h_t_16 (maxOk_msafe_fin (M := 4) h_t_30 hf_att (by decide))) (sumOk_leaf_fin (M := 4) (k := 3) (by decide) h_t_19 (maxOk_msafe_fin (M := 4) h_t_35 hf_att (by decide))) (by decide : (2 &&& 8) = 0) (by decide : (2 ||| 8) = 10)) (by decide : (5 &&& 10) = 0) (by decide : (5 ||| 10) = 15))
    have hsum_raw := sumOk_range h_t_36 (by decide)
    have hsum_eq : (∑ k ∈ Finset.range 4, gExp k) =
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
    obtain ⟨vms, hvms, hfpms⟩ := h_t_22
    have hlse : exactVal envT M₀ (.app3 .selp (.app2 (.fsetp .eq true .f32 false) t_36 (.const 0)) (.const 2139095040)
        (.app3 (.ffma fMod .f32) (.app1 (.fun1 .lg2 exMod .f32) t_36) (.const 1060205080) t_22)) =
        some (.num .fp32 ((Real.log (∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r))) : ℝ) : ExtReal ℝ)) := by
      rw [exactVal_selp_false hcmp (by decide)]
      have hffma := exactVal_ffma_lg2_ln2_f32 (m := fMod) (m' := exMod) rfl hS_pos hsum_raw rfl hvms hfpms
      simpa [Spec.log, fp32Ln2, hlog_eq] using hffma
    obtain ⟨vl0, hvl0, hfpl0⟩ := h_t_10
    have hf0_eq : fRow 0 = i.softmax_lseaccum ⟨tv % 4, hsp⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r := by
      simp [fRow, permLane, rowLse, hsp]
    rw [show fExt 0 = toExt (fRow 0) from rfl, hf0_eq] at hfpl0
    dsimp only [rd_2]
    by_cases hbot : i.softmax_lseaccum ⟨tv % 4, hsp⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = ⊥
    · rw [hbot, toExt_bot] at hfpl0
      simpa [softmaxWeight, r, hbot, fp32Log2e] using exactVal_exp_f32_mulR_bot (m := exMod) (m' := fMod)
        (exactVal_fbin_sub_f32_ext (m := fMod) rfl hvl0 hlse hfpl0 rfl (FP.sub_bot_coe _)) rfl
    · obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.mp hbot
      have hfs : i.softmax_lseaccum ⟨tv % 4, hsp⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = (x : WithBot ℝ) := hx.symm
      rw [hfs, toExt_coe] at hfpl0
      have hsub := exactVal_fbin_sub_f32 (m := fMod) rfl hvl0 hlse hfpl0 rfl
      have hex := exactVal_exp_f32_mulR (m := exMod) (m' := fMod) hsub rfl
      have hsc := hscale_eq ⟨tv % 4, hsp⟩ hbot
      rw [hfs, hlog_eq] at hsc; simp only [WithBot.unbotD_coe] at hsc
      simpa [softmaxWeight, r, hfs, Spec.exp, fp32Log2e, hsc] using hex
  · have hall_bot : ∀ j : Fin sz.Nsplit, i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r = ⊥ := by
      intro j; by_contra hne_j; exact hne ⟨j, by simp [keep, hne_j]⟩
    have hrow_bot : ∀ s, rowLse i cf.hB cf.hH r s = ⊥ := by
      intro s; by_cases hs : s < sz.Nsplit <;> simp [rowLse, hs, hall_bot]
    have hleaf_bot : ∀ {xT : SymTerm} {k : Nat},
        (∃ v, exactVal envT M₀ xT = some v ∧ FP.ofVal .fp32 v = some (fExt k)) →
        ∃ v, exactVal envT M₀ xT = some v ∧ FP.ofVal .fp32 v = some ⊥ := by
      intro xT k ⟨v, hv, hfp⟩
      exact ⟨v, hv, by simpa [fExt, fRow, hrow_bot, toExt_bot] using hfp⟩
    have h_t_9 : exactVal envT M₀ t_9 = some (.int 0) := (exactVal_gt_active htid_0 htv_act (by decide : 0 < 4))
    have h_t_10 : ∃ v, exactVal envT M₀ t_10 = some v ∧ FP.ofVal .fp32 v = some (fExt 0) := (hleaf_selp h_t_9 htid_0 (by decide : 0 < 4))
    have h_t_11 : exactVal envT M₀ t_11 = some (.int ((tv / 32 : Nat) : ℤ)) := (exactVal_shr5_xor htid_0 htv_lt128 (by decide : 0 < 32))
    have h_t_12 : exactVal envT M₀ t_12 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 h_t_11 htv_lt128)
    have h_t_13 : exactVal envT M₀ t_13 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl h_t_12 htid_0 htv_lt128 (by decide : 0 < 32) (by decide : 2 < 32) (by decide : (0 ^^^ 2) = 2))
    have h_t_14 : ∃ v, exactVal envT M₀ t_14 = some v ∧ FP.ofVal .fp32 v = some (fExt 2) := (hleaf_selp (exactVal_gt_active h_t_13 htv_act (by decide : 2 < 4)) h_t_13 (by decide : 2 < 4))
    have h_t_15 : exactVal envT M₀ t_15 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl h_t_12 htid_0 htv_lt128 (by decide : 0 < 32) (by decide : 1 < 32) (by decide : (0 ^^^ 1) = 1))
    have h_t_16 : ∃ v, exactVal envT M₀ t_16 = some v ∧ FP.ofVal .fp32 v = some (fExt 1) := (hleaf_selp (exactVal_gt_active h_t_15 htv_act (by decide : 1 < 4)) h_t_15 (by decide : 1 < 4))
    have h_t_17 : exactVal envT M₀ t_17 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_15 htv_lt128 (by decide : 1 < 32)) htv_lt128)
    have h_t_18 : exactVal envT M₀ t_18 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl h_t_17 h_t_15 htv_lt128 (by decide : 1 < 32) (by decide : 2 < 32) (by decide : (1 ^^^ 2) = 3))
    have h_t_19 : ∃ v, exactVal envT M₀ t_19 = some v ∧ FP.ofVal .fp32 v = some (fExt 3) := (hleaf_selp (exactVal_gt_active h_t_18 htv_act (by decide : 3 < 4)) h_t_18 (by decide : 3 < 4))
    have h_t_20 : ∃ v, exactVal envT M₀ t_20 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (hleaf_bot h_t_16) (hleaf_bot h_t_19))
    have h_t_21 : ∃ v, exactVal envT M₀ t_21 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_10) (hleaf_bot h_t_14)) h_t_20)
    have h_t_22 : exactVal envT M₀ t_22 = some (.int 0) := (exactVal_msafe_bot h_t_21)
    have h_t_23 : exactVal envT M₀ t_23 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_13 htv_lt128 (by decide : 2 < 32)) htv_lt128)
    have h_t_24 : exactVal envT M₀ t_24 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl h_t_23 h_t_13 htv_lt128 (by decide : 2 < 32) (by decide : 2 < 32) (by decide : (2 ^^^ 2) = 0))
    have h_t_25 : exactVal envT M₀ t_25 = some (.int ((tv ^^^ 3 : Nat) : ℤ)) := (exactVal_shfl_step_shl h_t_23 h_t_13 htv_lt128 (by decide : 2 < 32) (by decide : 1 < 32) (by decide : (2 ^^^ 1) = 3))
    have h_t_26 : exactVal envT M₀ t_26 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl (exactVal_shl5_div32 (exactVal_shr5_xor h_t_25 htv_lt128 (by decide : 3 < 32)) htv_lt128) h_t_25 htv_lt128 (by decide : 3 < 32) (by decide : 2 < 32) (by decide : (3 ^^^ 2) = 1))
    have h_t_27 : ∃ v, exactVal envT M₀ t_27 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_14) (hleaf_bot (hleaf_selp (exactVal_gt_active h_t_24 htv_act (by decide : 0 < 4)) h_t_24 (by decide : 0 < 4)))) (exactVal_max_bot (hleaf_bot (hleaf_selp (exactVal_gt_active h_t_25 htv_act (by decide : 3 < 4)) h_t_25 (by decide : 3 < 4))) (hleaf_bot (hleaf_selp (exactVal_gt_active h_t_26 htv_act (by decide : 1 < 4)) h_t_26 (by decide : 1 < 4)))))
    have h_t_28 : exactVal envT M₀ t_28 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl h_t_17 h_t_15 htv_lt128 (by decide : 1 < 32) (by decide : 1 < 32) (by decide : (1 ^^^ 1) = 0))
    have h_t_29 : exactVal envT M₀ t_29 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl (exactVal_shl5_div32 (exactVal_shr5_xor h_t_28 htv_lt128 (by decide : 0 < 32)) htv_lt128) h_t_28 htv_lt128 (by decide : 0 < 32) (by decide : 2 < 32) (by decide : (0 ^^^ 2) = 2))
    have h_t_30 : ∃ v, exactVal envT M₀ t_30 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot h_t_20 (exactVal_max_bot (hleaf_bot (hleaf_selp (exactVal_gt_active h_t_28 htv_act (by decide : 0 < 4)) h_t_28 (by decide : 0 < 4))) (hleaf_bot (hleaf_selp (exactVal_gt_active h_t_29 htv_act (by decide : 2 < 4)) h_t_29 (by decide : 2 < 4)))))
    have h_t_31 : exactVal envT M₀ t_31 = some (.int ((tv / 32 * 32 : Nat) : ℤ)) := (exactVal_shl5_div32 (exactVal_shr5_xor h_t_18 htv_lt128 (by decide : 3 < 32)) htv_lt128)
    have h_t_32 : exactVal envT M₀ t_32 = some (.int ((tv ^^^ 1 : Nat) : ℤ)) := (exactVal_shfl_step_shl h_t_31 h_t_18 htv_lt128 (by decide : 3 < 32) (by decide : 2 < 32) (by decide : (3 ^^^ 2) = 1))
    have h_t_33 : exactVal envT M₀ t_33 = some (.int ((tv ^^^ 2 : Nat) : ℤ)) := (exactVal_shfl_step_shl h_t_31 h_t_18 htv_lt128 (by decide : 3 < 32) (by decide : 1 < 32) (by decide : (3 ^^^ 1) = 2))
    have h_t_34 : exactVal envT M₀ t_34 = some (.int ((tv ^^^ 0 : Nat) : ℤ)) := (exactVal_shfl_step_shl (exactVal_shl5_div32 (exactVal_shr5_xor h_t_33 htv_lt128 (by decide : 2 < 32)) htv_lt128) h_t_33 htv_lt128 (by decide : 2 < 32) (by decide : 2 < 32) (by decide : (2 ^^^ 2) = 0))
    have h_t_35 : ∃ v, exactVal envT M₀ t_35 = some v ∧ FP.ofVal .fp32 v = some ⊥ := (exactVal_max_bot (exactVal_max_bot (hleaf_bot h_t_19) (hleaf_bot (hleaf_selp (exactVal_gt_active h_t_32 htv_act (by decide : 1 < 4)) h_t_32 (by decide : 1 < 4)))) (exactVal_max_bot (hleaf_bot (hleaf_selp (exactVal_gt_active h_t_33 htv_act (by decide : 2 < 4)) h_t_33 (by decide : 2 < 4))) (hleaf_bot (hleaf_selp (exactVal_gt_active h_t_34 htv_act (by decide : 0 < 4)) h_t_34 (by decide : 0 < 4)))))
    have h_t_36 : exactVal envT M₀ t_36 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) := (exactVal_add_zero (exactVal_add_zero (exactVal_exp_bot (hleaf_bot h_t_10) h_t_22) (exactVal_exp_bot (hleaf_bot h_t_14) (exactVal_msafe_bot h_t_27))) (exactVal_add_zero (exactVal_exp_bot (hleaf_bot h_t_16) (exactVal_msafe_bot h_t_30)) (exactVal_exp_bot (hleaf_bot h_t_19) (exactVal_msafe_bot h_t_35))))
    have hcmp := exactVal_fsetp_f32 .eq true h_t_36 (exactVal_const _ _ 0) rfl FP.ofVal_fp32_int_zero
    simp only [Cmp.eval, decide_eq_true_eq, ↓reduceIte] at hcmp
    have hlse : exactVal envT M₀ (.app3 .selp (.app2 (.fsetp .eq true .f32 false) t_36 (.const 0)) (.const 2139095040)
        (.app3 (.ffma fMod .f32) (.app1 (.fun1 .lg2 exMod .f32) t_36) (.const 1060205080) t_22)) =
        some (.int 2139095040) := by
      rw [exactVal_selp_true hcmp, exactVal_const]
    obtain ⟨vl0, hvl0, hfpl0⟩ := hleaf_bot h_t_10
    dsimp only [rd_2]
    have hsub := exactVal_fbin_sub_f32_ext (m := fMod) rfl hvl0 hlse hfpl0 FP.ofVal_fp32_posinf FP.sub_bot_top
    have hex := exactVal_exp_f32_mulR_bot (m := exMod) (m' := fMod) hsub rfl
    have hfb := hall_bot ⟨tv % 4, hsp⟩
    simpa [softmaxWeight, r, hfb, fp32Log2e] using hex

private theorem eval_w0_init_leaf_core
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    {env : Var → Option (Val ℝ)} {cid : Dim3} {r0 s0 : Nat}
    {hitT spT rwT sp64T rwBT t4cx4 initShT : SymTerm} {addrOrd : Fin 3}
    (cf : CoreFacts L M₀ sz i) (hcx : cid.x < L.nctaid.x) (hr0 : r0 < 4) (hs0 : s0 < 4)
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
    (ht_lt : t < 16) (ht_mod : t % 4 = 0)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hne : (Finset.univ.filter (fun j : Fin sz.Nsplit =>
      i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩
        ⟨4 * cid.x + t / 4, by have := cf.hgx; have := cf.hLq_mod4; omega⟩ ≠ ⊥)).Nonempty) :
    have hr : 4 * cid.x + t / 4 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    let r : Fin sz.Lq := ⟨4 * cid.x + t / 4, hr⟩
    let keep : Finset (Fin sz.Nsplit) := Finset.univ.filter (fun j => i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r ≠ ⊥)
    exactVal env M₀ t_166 =
      some (.num .fp32 ((Real.log (∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r))) : ℝ) : ExtReal ℝ)) := by
  intro hr r keep
  set r0 : Nat := t / 4
  have hr0 : r0 < 4 := by omega
  have ht_eq : t = 4 * r0 := by omega
  have hcta := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := env) cf hcx (fun v hv _ hnt hni _ => by
    rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
  have h4cx4 : exactVal env M₀ t_121 = some (.int ((4 * (4 * cid.x) : Nat) : ℤ)) := by
    have h := exactVal_shl_w64 (bas := .s) (k := 2) hcta.2.2.2.1 (Nat.cast_nonneg _) (by decide) (by decide) (by have := cf.hLq_128; simp; omega)
    dsimp only [t_121]
    simpa only [show ((4 * cid.x : Nat) : ℤ) * 2 ^ (2 : ℤ).toNat = ((4 * (4 * cid.x) : Nat) : ℤ) by push_cast; ring] using h
  have h444 : exactVal env M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)) := by
    rw [exactVal_var, hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_444]
  have h168 : exactVal env M₀ (.var (.param 168 .w64)) = some (.int (paramInt L 168 .w64)) := by
    rw [exactVal_var, hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_168]
  have htid_env : env .tid = some (.int t) := by
    rw [hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
  let vt (q : Nat) (v : Var) : Option ℤ := if v == .tid then some ((4 * q : Nat) : ℤ) else none
  have hvt : ∀ v z, vt r0 v = some z → env v = some (.int z) := by
    intro v z hv'; dsimp only [vt] at hv'; split_ifs at hv' with h; cases hv'; rw [beq_iff_eq.mp h, ← ht_eq]; exact htid_env
  have hchk_w0 : ((List.range 4).all fun r0 =>
      (evalPureIntOver (vt r0) (fun _ => none) (t_9) == some 0) &&
      (evalPureIntOver (vt r0) (fun _ => none) (t_120) == some 1) &&
      (evalPureIntOver (vt r0) (fun _ => none) (t_118) == some 0) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_116) (SymTerm.const 3))) == some (r0 : ℤ)) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_116) (SymTerm.const 2)) (SymTerm.const 31)) == some 0) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_116) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * r0 : Nat) : ℤ)) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_127) (SymTerm.const 15)) == some 0) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_132) (t_133)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_131) (t_127)) (t_132)) (t_133))) == some 1) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_136) (SymTerm.const 2)) == some 2) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_136) (SymTerm.const 3))) == some (r0 : ℤ)) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_136) (SymTerm.const 2)) (SymTerm.const 31)) == some 2) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_136) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * r0 : Nat) : ℤ)) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_138) (SymTerm.const 15)) == some 0) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_141) (t_142)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_140) (t_138)) (t_141)) (t_142))) == some 1) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_144) (SymTerm.const 2)) == some 1) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_144) (SymTerm.const 3))) == some (r0 : ℤ)) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_144) (SymTerm.const 2)) (SymTerm.const 31)) == some 1) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_144) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * r0 : Nat) : ℤ)) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_146) (SymTerm.const 15)) == some 0) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_149) (t_150)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_148) (t_146)) (t_149)) (t_150))) == some 1) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_152) (SymTerm.const 2)) == some 3) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_152) (SymTerm.const 3))) == some (r0 : ℤ)) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_152) (SymTerm.const 2)) (SymTerm.const 31)) == some 3) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_152) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * r0 : Nat) : ℤ)) &&
      (evalPureIntOver (vt r0) (fun _ => none) (t_9) == some 0) &&
      (evalPureIntOver (vt r0) (fun _ => none) (t_120) == some 1) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_158) (SymTerm.const 2)) == some 0) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_158) (SymTerm.const 3))) == some (r0 : ℤ)) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_158) (SymTerm.const 2)) (SymTerm.const 31)) == some 0) &&
      (evalPureIntOver (vt r0) (fun _ => none) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_158) (SymTerm.const 3)) (SymTerm.const 2)) == some ((4 * r0 : Nat) : ℤ))) = true := by decide
  have hw0_ok := List.all_eq_true.mp hchk_w0 r0 (List.mem_range.mpr hr0)
  simp only [Bool.and_eq_true] at hw0_ok
  let fRow (k : Nat) : WithBot ℝ := rowLse i cf.hB cf.hH r k
  let fExt (k : Nat) : ExtReal ℝ := toExt (fRow k)
  obtain ⟨m, hm_le, ⟨s0_m, hs0_m_lt, hs0_m_eq⟩⟩ := exists_row_max i cf.hB cf.hH r cf.hNsplit.2 hne
  have hf_le : ∀ k < 4, fExt k ≤ (m : ExtReal ℝ) := fun k hk => hm_le k hk
  have hf_att : ∃ k < 4, fExt k = (m : ExtReal ℝ) := ⟨s0_m, hs0_m_lt, hs0_m_eq⟩
  let gExp (k : Nat) : ℝ := if fRow k = ⊥ then 0 else Real.exp (WithBot.unbotD 0 (fRow k) - m)
  have hw0_leaf_0 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (t_9) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (t_120) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_118) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_116) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_116) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_116) (SymTerm.const 3)) (SymTerm.const 2))) (t_121)) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_115)))) = some v ∧ FP.ofVal .fp32 v = some (fExt 0) := by
    rw [exactVal_selp_false (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1)) (by decide)]
    exact eval_w0_init_leaf_core (addrOrd := ⟨1, by decide⟩) cf hcx hr0 (by decide : 0 < 4) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2))
  have hw0_leaf_1 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_127) (SymTerm.const 15)) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_132) (t_133)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_131) (t_127)) (t_132)) (t_133))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_136) (SymTerm.const 2)) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_136) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_136) (SymTerm.const 3)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_136) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2))) (t_121)) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_135)))) = some v ∧ FP.ofVal .fp32 v = some (fExt 2) := by
    rw [exactVal_selp_false (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2)) (by decide)]
    exact eval_w0_init_leaf_core (addrOrd := ⟨2, by decide⟩) cf hcx hr0 (by decide : 2 < 4) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2))
  have hw0_leaf_2 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_138) (SymTerm.const 15)) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_141) (t_142)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_140) (t_138)) (t_141)) (t_142))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_144) (SymTerm.const 2)) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_144) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_144) (SymTerm.const 3)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_144) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2))) (t_121)) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_143)))) = some v ∧ FP.ofVal .fp32 v = some (fExt 1) := by
    rw [exactVal_selp_false (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2)) (by decide)]
    exact eval_w0_init_leaf_core (addrOrd := ⟨2, by decide⟩) cf hcx hr0 (by decide : 1 < 4) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.1.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.1.1.1.2))
  have hw0_leaf_3 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_146) (SymTerm.const 15)) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_149) (t_150)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_148) (t_146)) (t_149)) (t_150))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_152) (SymTerm.const 2)) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_152) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_152) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (t_121)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_152) (SymTerm.const 3)) (SymTerm.const 2))) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_151)))) = some v ∧ FP.ofVal .fp32 v = some (fExt 3) := by
    rw [exactVal_selp_false (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.1.1.2)) (by decide)]
    exact eval_w0_init_leaf_core (addrOrd := ⟨0, by decide⟩) cf hcx hr0 (by decide : 3 < 4) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.1.2))
  have hw0_leaf_4 : ∃ v, exactVal env M₀ (SymTerm.app3 (Fn3.selp) (t_9) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (t_120) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_158) (SymTerm.const 2)) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_5) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_158) (SymTerm.const 3)))) (SymTerm.const 4286578688) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_158) (SymTerm.const 2)) (SymTerm.const 31))) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_158) (SymTerm.const 3)) (SymTerm.const 2))) (t_121)) (SymTerm.var (Var.param 168 (Width.w64))))))) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_157)))) = some v ∧ FP.ofVal .fp32 v = some (fExt 0) := by
    rw [exactVal_selp_false (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.1.2)) (by decide)]
    exact eval_w0_init_leaf_core (addrOrd := ⟨1, by decide⟩) cf hcx hr0 (by decide : 0 < 4) hcta.2.2.1 hcta.2.2.2.2.1 h4cx4 h444 h168
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.1.2))
      (exactVal_of_evalPureIntOver hvt (fun _ _ h => by cases h) (beq_iff_eq.mp hw0_ok.2))
  have h_t_122 : ∃ v, exactVal env M₀ t_122 = some v ∧ FP.ofVal .fp32 v = some (fExt 0) := hw0_leaf_0
  have h_t_137 : ∃ v, exactVal env M₀ t_137 = some v ∧ FP.ofVal .fp32 v = some (fExt 2) := hw0_leaf_1
  have h_t_145 : ∃ v, exactVal env M₀ t_145 = some v ∧ FP.ofVal .fp32 v = some (fExt 1) := hw0_leaf_2
  have h_t_153 : ∃ v, exactVal env M₀ t_153 = some v ∧ FP.ofVal .fp32 v = some (fExt 3) := hw0_leaf_3
  have h_t_154 : MaxOk env M₀ fExt (m : ExtReal ℝ) 10 t_154 := (maxOk_max (maxOk_leaf h_t_145 (hf_le 1 (by decide : 1 < 4))) (maxOk_leaf h_t_153 (hf_le 3 (by decide : 3 < 4))) (by decide : (2 ||| 8) = 10))
  have h_t_155 : MaxOk env M₀ fExt (m : ExtReal ℝ) 15 t_155 := (maxOk_max (maxOk_max (maxOk_leaf h_t_122 (hf_le 0 (by decide : 0 < 4))) (maxOk_leaf h_t_137 (hf_le 2 (by decide : 2 < 4))) (by decide : (1 ||| 4) = 5)) h_t_154 (by decide : (5 ||| 10) = 15))
  have h_t_156 : ∃ v, exactVal env M₀ t_156 = some v ∧ FP.ofVal .fp32 v = some (m : ExtReal ℝ) := (maxOk_msafe_fin (M := 4) h_t_155 hf_att (by decide))
  have h_t_159 : ∃ v, exactVal env M₀ t_159 = some v ∧ FP.ofVal .fp32 v = some (fExt 0) := hw0_leaf_4
  have h_t_160 : MaxOk env M₀ fExt (m : ExtReal ℝ) 5 t_160 := (maxOk_max (maxOk_leaf h_t_137 (hf_le 2 (by decide : 2 < 4))) (maxOk_leaf h_t_159 (hf_le 0 (by decide : 0 < 4))) (by decide : (4 ||| 1) = 5))
  have h_t_161 : MaxOk env M₀ fExt (m : ExtReal ℝ) 10 t_161 := (maxOk_max (maxOk_leaf h_t_153 (hf_le 3 (by decide : 3 < 4))) (maxOk_leaf h_t_145 (hf_le 1 (by decide : 1 < 4))) (by decide : (8 ||| 2) = 10))
  have h_t_162 : MaxOk env M₀ fExt (m : ExtReal ℝ) 15 t_162 := (maxOk_max h_t_160 h_t_161 (by decide : (5 ||| 10) = 15))
  have h_t_163 : MaxOk env M₀ fExt (m : ExtReal ℝ) 15 t_163 := (maxOk_max h_t_154 (maxOk_max (maxOk_leaf h_t_159 (hf_le 0 (by decide : 0 < 4))) (maxOk_leaf h_t_137 (hf_le 2 (by decide : 2 < 4))) (by decide : (1 ||| 4) = 5)) (by decide : (10 ||| 5) = 15))
  have h_t_164 : MaxOk env M₀ fExt (m : ExtReal ℝ) 15 t_164 := (maxOk_max h_t_161 h_t_160 (by decide : (10 ||| 5) = 15))
  have h_t_165 : SumOk env M₀ 4 gExp 15 t_165 := (sumOk_add (sumOk_add (sumOk_leaf_fin (M := 4) (k := 0) (by decide) h_t_122 h_t_156) (sumOk_leaf_fin (M := 4) (k := 2) (by decide) h_t_137 (maxOk_msafe_fin (M := 4) h_t_162 hf_att (by decide))) (by decide : (1 &&& 4) = 0) (by decide : (1 ||| 4) = 5)) (sumOk_add (sumOk_leaf_fin (M := 4) (k := 1) (by decide) h_t_145 (maxOk_msafe_fin (M := 4) h_t_163 hf_att (by decide))) (sumOk_leaf_fin (M := 4) (k := 3) (by decide) h_t_153 (maxOk_msafe_fin (M := 4) h_t_164 hf_att (by decide))) (by decide : (2 &&& 8) = 0) (by decide : (2 ||| 8) = 10)) (by decide : (5 &&& 10) = 0) (by decide : (5 ||| 10) = 15))
  have hsum_raw := sumOk_range h_t_165 (by decide)
  rw [sum_range_M_eq_keep i cf.hB cf.hH r cf.hNsplit.2 m] at hsum_raw
  obtain ⟨hS_pos, hlog_eq, _⟩ := logsumexp_shifted_eq (fun j => i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r) keep rfl hne m
  have hcmp := exactVal_fsetp_f32 .eq true hsum_raw (exactVal_const _ _ 0) rfl FP.ofVal_fp32_int_zero
  have hne0 : (((∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r) - m) : ℝ) : ExtReal ℝ)) ≠ ((0 : ℝ) : ExtReal ℝ) := by
    intro h; have := WithBot.coe_eq_coe.mp (WithTop.coe_eq_coe.mp h); linarith
  simp only [Cmp.eval, decide_eq_true_eq] at hcmp
  rw [if_neg hne0] at hcmp
  obtain ⟨vms, hvms, hfpms⟩ := h_t_156
  dsimp only [t_166]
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
    exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ t_90 =
      some (.num .fp32 ((softmaxWeight i cf.hB cf.hH ⟨4 * cid.x + t / 32, hr⟩ ⟨4 * (sz.Nsplit / 4) + k, hs_lt⟩ : ℝ) : ExtReal ℝ)) := by
  intro hr hs_lt
  set envK := envAt env 0 (t : ℤ) (k : ℤ)
  set s_idx : Nat := 4 * (sz.Nsplit / 4) + k
  have hrd := exactVal_readOf (N := asNumerics) (d := rd_4) (tTerm := .var .tid) (kTerm := .var (.iter 0))
    (tv := (t : ℤ)) (kv := (k : ℤ)) hruns ((EnvGlobalAgree.refl env).envAt 0 t k)
    (List.mem_of_getElem? (i := 4) rfl)
    (by rw [exactVal_var]; simp [envK, envAt]) (by rw [exactVal_var]; simp [envK, envAt])
  dsimp only [rd_4] at hrd
  change exactVal envK M₀ (.app2 (.readOf 0 402 0) (.var .tid) (.var (.iter 0))) = _
  rw [hrd]
  have hcta := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envK) cf hcx (fun v hv hs hnt hni _ => by
    simp only [envK, envAt, hnt, hni 0, ↓reduceIte]
    rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
  have hchk_w4 : ((List.range 128).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t_44 == some ((4 * (t0 / 32) : Nat) : ℤ)) = true := by decide
  have hw4 := exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀)
    (fun v z hv => by split_ifs at hv with h; cases hv; rw [beq_iff_eq.mp h]; simp [envK, envAt])
    (fun _ _ h => by cases h) (beq_iff_eq.mp (List.all_eq_true.mp hchk_w4 t (List.mem_range.mpr ht)))
  have hbase_sp : exactVal envK M₀ (.app3 .selp t_42 (.const 0)
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) t_43 (.const 4))) =
      some (.int ((4 * (sz.Nsplit / 4) : Nat) : ℤ)) := by
    by_cases hlt4 : sz.Nsplit < 4
    · have h1 : exactVal envK M₀ t_42 = some (.int 1) := by simpa [hlt4] using hcta.2.2.2.2.2.2.2.1
      rw [exactVal_selp_true h1, exactVal_const]
      congr 2; omega
    · have h0 : exactVal envK M₀ t_42 = some (.int 0) := by simpa [hlt4] using hcta.2.2.2.2.2.2.2.1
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
  have haddr : exactVal envK M₀ t_45 = some (.int ((4 * (t / 32) + 20 * s_idx : Nat) : ℤ)) := by
    refine exactVal_ibin_s32 hadd0 hk20 (by omega) (by have := cf.hNsplit; omega) (Nat.cast_nonneg _) (by omega) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    have ha : ((4 * (sz.Nsplit / 4) : Nat) : ℤ) * 20 + ((4 * (t / 32) : Nat) : ℤ) + ((20 * k : Nat) : ℤ) =
        ((4 * (t / 32) + 20 * s_idx : Nat) : ℤ) := by dsimp [s_idx]; push_cast; ring
    rw [ha, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)]
  let ovAddr (w0 s0 : Nat) (x : SymTerm) : Option ℤ :=
    if symEq x t_45 then some ((4 * w0 + 20 * s0 : Nat) : ℤ) else none
  have hovA : ∀ x z, ovAddr (t / 32) s_idx x = some z → exactVal envK M₀ x = some (.int z) := by
    intro x z hx; dsimp only [ovAddr] at hx; split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact haddr
  have hchk_sr : ((List.range 4).all fun w0 => (List.range 4).all fun s0 =>
      (match evalPureIntOver (fun _ => none) (ovAddr w0 s0) t_49 with | some u => decide (0 ≤ u ∧ u < 2 ^ 31) | none => false) &&
      (evalPureIntOver (fun _ => none) (ovAddr w0 s0) t_50 == some (if s0 / 4 = 0 then 1 else 0)) &&
      (match evalPureIntOver (fun _ => none) (ovAddr w0 s0) t_53 with | some u => decide (0 ≤ u ∧ u < 2 ^ 31 ∧ (s0 / 4 = 0 → u = ((4 * w0 + s0 % 4 : Nat) : ℤ))) | none => false) &&
      (match evalPureIntOver (fun _ => none) (ovAddr w0 s0) (t_54) with | some v => decide (0 ≤ v ∧ v < 2 ^ 31 ∧ (s0 / 4 = 0 → v = (s0 : ℤ))) | none => false) &&
      (match evalPureIntOver (fun _ => none) (ovAddr w0 s0) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_53) (SymTerm.const 15)), evalPureIntOver (fun _ => none) (ovAddr w0 s0) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_53) (SymTerm.const 128)), evalPureIntOver (fun _ => none) (ovAddr w0 s0) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_54) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_53) (SymTerm.const 1020))) (t_45)) with | some g, some l, some r => decide ((g = 0 ∨ g = 1) ∧ (l = 0 ∨ l = 1) ∧ (r = 0 ∨ r = 1) ∧ (s0 / 4 = 0 → g = 0 ∧ l = 1 ∧ r = 1) ∧ (s0 / 4 ≠ 0 → g = 1 ∨ l = 0 ∨ r = 0)) | _, _, _ => false)) = true := by decide
  have hsr_ok := List.all_eq_true.mp (List.all_eq_true.mp hchk_sr (t / 32) (List.mem_range.mpr (by omega))) s_idx (List.mem_range.mpr (by have := cf.hNsplit; omega))
  simp only [Bool.and_eq_true] at hsr_ok
  have htid_ex : exactVal envK M₀ (.var .tid) = some (.int (t : ℤ)) := by rw [exactVal_var]; simp [envK, envAt]
  have h444_ex : exactVal envK M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)) := by
    rw [exactVal_var]; simp only [envK, envAt, reduceCtorEq, ↓reduceIte]
    rw [hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_444]
  have htid_b : ∃ z, exactVal envK M₀ (.var .tid) = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ 63 := ⟨t, htid_ex, Nat.cast_nonneg _, by omega⟩
  have hlu_0 : ∃ z, exactVal envK M₀ t_49 = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ 63 := by
    have h0 := hsr_ok.1.1.1.1; cases hv : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) t_49 with | none => simp [hv] at h0 | some z =>
      simp only [hv, decide_eq_true_eq] at h0; exact ⟨z, exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hv, h0.1, by omega⟩
  have hlhit_0 : exactVal envK M₀ t_50 = some (.int (if s_idx / 4 = 0 then 1 else 0)) :=
    exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA (beq_iff_eq.mp hsr_ok.1.1.1.2)
  have hsu_0 : ∃ z, exactVal envK M₀ t_53 = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ 63 ∧ (s_idx / 4 = 0 → z = ((4 * (t / 32) + s_idx % 4 : Nat) : ℤ)) := by
    have h0 := hsr_ok.1.1.2; cases hv : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) t_53 with | none => simp [hv] at h0 | some z =>
      simp only [hv, decide_eq_true_eq] at h0; exact ⟨z, exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hv, h0.1, by omega, h0.2.2⟩
  have hsu_0_b : ∃ z, exactVal envK M₀ t_53 = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ 63 := let ⟨z, h1, h2, h3, _⟩ := hsu_0; ⟨z, h1, h2, h3⟩
  have hshit_0 : exactVal envK M₀ t_55 = some (.int (if s_idx / 4 = 0 then 1 else 0)) := by
    have hsp0 := hsr_ok.1.2; have hglr0 := hsr_ok.2
    cases hvs : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) (t_54) with | none => simp [hvs] at hsp0 | some vs =>
    simp only [hvs, decide_eq_true_eq] at hsp0
    have hsp_ev := exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hvs
    have hcmp := exactVal_setp_s32 (c := .ge) hsp_ev h444_ex hsp0.1 hsp0.2.1 (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
    cases hvg : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_53) (SymTerm.const 15)) with | none => simp [hvg] at hglr0 | some vg =>
    cases hvl : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_53) (SymTerm.const 128)) with | none => simp [hvg, hvl] at hglr0 | some vl =>
    cases hvr : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_54) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_53) (SymTerm.const 1020))) (t_45)) with | none => simp [hvg, hvl, hvr] at hglr0 | some vr =>
    simp only [hvg, hvl, hvr, decide_eq_true_eq] at hglr0
    have hge := exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hvg
    have hle := exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hvl
    have hre := exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hvr
    by_cases hp : s_idx / 4 = 0
    · simp only [hp, ↓reduceIte]
      obtain ⟨rfl, rfl, rfl⟩ := hglr0.2.2.2.1 hp
      have hvs_eq : vs = (s_idx : ℤ) := hsp0.2.2 hp; subst hvs_eq
      simp only [Cmp.eval, decide_eq_true_eq, ge_iff_le] at hcmp; rw [if_neg (by omega)] at hcmp
      exact exactVal_sc_hit_one hge hcmp hle hre
    · simp only [hp, ↓reduceIte]
      exact exactVal_sc_hit_zero hge ⟨_, hcmp, by split_ifs <;> simp⟩ hle hre hglr0.1 hglr0.2.1 hglr0.2.2.1 (hglr0.2.2.2.2 hp)
  have hp0_lt : s_idx / 4 < 1 := by have := cf.hNsplit; omega
  have hp0 : s_idx / 4 = 0 := by omega
  have hlhit_0' : exactVal envK M₀ t_50 = some (.int 1) := by simpa [hp0] using hlhit_0
  have hleq_0 : ∃ z, exactVal envK M₀ t_51 = some (.int z) ∧ (z = 0 ∨ z = 1) := exactVal_pbin_and_01 (exactVal_setp_s64_01 hlu_0 htid_b) ⟨1, hlhit_0', Or.inr rfl⟩
  have hlor_0 : exactVal envK M₀ t_52 = some (.int 1) := exactVal_pbin_or_1l hlhit_0' hleq_0
  have hshit_0' : exactVal envK M₀ t_55 = some (.int 1) := by simpa [hp0] using hshit_0
  have hseq_0 : ∃ z, exactVal envK M₀ t_56 = some (.int z) ∧ (z = 0 ∨ z = 1) := exactVal_pbin_and_01 (exactVal_setp_s64_01 hsu_0_b htid_b) ⟨1, hshit_0', Or.inr rfl⟩
  have hsor_0 : exactVal envK M₀ t_57 = some (.int 1) := exactVal_pbin_or_1l hshit_0' hseq_0
  have hsor2_0 : exactVal envK M₀ t_58 = some (.int 1) := exactVal_pbin_or_1r ⟨0, exactVal_pbin_and_0r hseq_0 (exactVal_pnot_one hshit_0'), Or.inl rfl⟩ hshit_0'
  have hbr_0 : exactVal envK M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_52) (SymTerm.app1 (Fn1.pnot) (t_57))) = some (.int 0) := (exactVal_pbin_and_0r ⟨1, hlor_0, Or.inr rfl⟩ (exactVal_pnot_one hsor_0))
  have hbr_1 : exactVal envK M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_57) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (t_52)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_51) (SymTerm.app1 (Fn1.pnot) (t_50))) (t_58)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_50) (t_58))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_49) (t_53))))) = some (.int 1) := (exactVal_pbin_and_11 hsor_0 (exactVal_pbin_or_1r ⟨0, (exactVal_pnot_one hlor_0), Or.inl rfl⟩ (exactVal_pbin_or_1l (exactVal_pbin_or_1r ⟨0, (exactVal_pbin_and_0l (exactVal_pbin_and_0r hleq_0 (exactVal_pnot_one hlhit_0')) ⟨1, hsor2_0, Or.inr rfl⟩), Or.inl rfl⟩ (exactVal_pbin_and_11 hlhit_0' hsor2_0)) (exactVal_setp_s64_01 hlu_0 hsu_0_b))))
  rw [exactVal_selp_false hbr_0 (by decide), exactVal_selp_true hbr_1]
  have hu_eq : exactVal envK M₀ t_53 = some (.int ((4 * (t / 32) + s_idx % 4 : Nat) : ℤ)) := by
    obtain ⟨z, hz, _, _, heq⟩ := hsu_0; rw [heq hp0] at hz; exact hz
  have hrd_sc := exactVal_readOf (N := asNumerics) (d := rd_2) (tTerm := t_53) (kTerm := .var (.iter 0))
    (tv := ((4 * (t / 32) + s_idx % 4 : Nat) : ℤ)) (kv := (k : ℤ)) hruns
    ((EnvGlobalAgree.refl env).envAt 0 t k)
    (List.mem_of_getElem? (i := 2) rfl) hu_eq (by rw [exactVal_var]; simp [envK, envAt])
  dsimp only [rd_2] at hrd_sc
  rw [hrd_sc]
  have htv_lt : 4 * (t / 32) + s_idx % 4 < 16 := by omega
  have hsc_ev := eval_rd2_scale (tv := 4 * (t / 32) + s_idx % 4) (kv := (k : ℤ)) cf hcx hcy hcz htv_lt (by omega) hbase hruns
  dsimp only [rd_2] at hsc_ev
  rw [hsc_ev]; refine congrArg (fun x : ℝ => some (Val.num .fp32 (x : ExtReal ℝ))) ?_
  congr 1
  · exact Fin.ext (by dsimp only; omega)
  · exact Fin.ext (by dsimp only; omega)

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
      (.app3 (.familyReadOf 0 356 0) (.var .tid) (.var (.iter 0)) (.app2 .idxCons (.const p_idx) (.const 0))) =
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
  have henvF_def : envF = fun v => if v == Var.partIndex 356 0 then some (.int (p_idx : ℤ)) else envAt env 0 (t : ℤ) (k : ℤ) v :=
    envAtIndices_singleton env 0 (t : ℤ) (k : ℤ) (Var.partIndex 356 0) (p_idx : ℤ)
  have hchk_w4 : ((List.range 128).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t_44 == some ((4 * (t0 / 32) : Nat) : ℤ)) = true := by decide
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
  have hp_var : exactVal envF M₀ (.var (Var.partIndex 356 0)) = some (.int (p_idx : ℤ)) := by
    rw [exactVal_var, henvF_def]; simp
  have hp20 : exactVal envF M₀ (.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (.var (Var.partIndex 356 0)) (.const 20)) =
      some (.int ((20 * p_idx : Nat) : ℤ)) := by
    refine exactVal_app2_int rfl hp_var (exactVal_const envF M₀ 20) ?_
    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
    rw [show (p_idx : ℤ) * 20 = ((20 * p_idx : Nat) : ℤ) by push_cast; ring, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  have haddr : exactVal envF M₀ t_59 = some (.int ((4 * (t / 32) + 20 * s_idx : Nat) : ℤ)) := by
    refine exactVal_app2_int rfl hadd1 hp20 ?_
    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
    have ha : ((4 * (t / 32) + 80 * k : Nat) : ℤ) + ((20 * p_idx : Nat) : ℤ) = ((4 * (t / 32) + 20 * s_idx : Nat) : ℤ) := by
      dsimp [s_idx]; push_cast; ring
    rw [ha, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)]
  let ovAddr (w0 s0 : Nat) (x : SymTerm) : Option ℤ :=
    if symEq x t_59 then some ((4 * w0 + 20 * s0 : Nat) : ℤ) else none
  have hovA : ∀ x z, ovAddr (t / 32) s_idx x = some z → exactVal envF M₀ x = some (.int z) := by
    intro x z hx; dsimp only [ovAddr] at hx; split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact haddr
  have hchk_sr : ((List.range 4).all fun w0 => (List.range 4).all fun s0 =>
      (match evalPureIntOver (fun _ => none) (ovAddr w0 s0) t_63 with | some u => decide (0 ≤ u ∧ u < 2 ^ 31) | none => false) &&
      (evalPureIntOver (fun _ => none) (ovAddr w0 s0) t_64 == some (if s0 / 4 = 0 then 1 else 0)) &&
      (match evalPureIntOver (fun _ => none) (ovAddr w0 s0) t_67 with | some u => decide (0 ≤ u ∧ u < 2 ^ 31 ∧ (s0 / 4 = 0 → u = ((4 * w0 + s0 % 4 : Nat) : ℤ))) | none => false) &&
      (match evalPureIntOver (fun _ => none) (ovAddr w0 s0) (t_68) with | some v => decide (0 ≤ v ∧ v < 2 ^ 31 ∧ (s0 / 4 = 0 → v = (s0 : ℤ))) | none => false) &&
      (match evalPureIntOver (fun _ => none) (ovAddr w0 s0) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_67) (SymTerm.const 15)), evalPureIntOver (fun _ => none) (ovAddr w0 s0) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_67) (SymTerm.const 128)), evalPureIntOver (fun _ => none) (ovAddr w0 s0) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_68) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_67) (SymTerm.const 1020))) (t_59)) with | some g, some l, some r => decide ((g = 0 ∨ g = 1) ∧ (l = 0 ∨ l = 1) ∧ (r = 0 ∨ r = 1) ∧ (s0 / 4 = 0 → g = 0 ∧ l = 1 ∧ r = 1) ∧ (s0 / 4 ≠ 0 → g = 1 ∨ l = 0 ∨ r = 0)) | _, _, _ => false)) = true := by decide
  have hsr_ok := List.all_eq_true.mp (List.all_eq_true.mp hchk_sr (t / 32) (List.mem_range.mpr (by omega))) s_idx (List.mem_range.mpr (by have := cf.hNsplit; omega))
  simp only [Bool.and_eq_true] at hsr_ok
  have htid_ex : exactVal envF M₀ (.var .tid) = some (.int (t : ℤ)) := by rw [exactVal_var, henvF_def]; simp [envAt]
  have h444_ex : exactVal envF M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)) := by
    rw [exactVal_var, henvF_def]; simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, envAt]
    rw [hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_444]
  have htid_b : ∃ z, exactVal envF M₀ (.var .tid) = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ 63 := ⟨t, htid_ex, Nat.cast_nonneg _, by omega⟩
  have hlu_0 : ∃ z, exactVal envF M₀ t_63 = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ 63 := by
    have h0 := hsr_ok.1.1.1.1; cases hv : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) t_63 with | none => simp [hv] at h0 | some z =>
      simp only [hv, decide_eq_true_eq] at h0; exact ⟨z, exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hv, h0.1, by omega⟩
  have hlhit_0 : exactVal envF M₀ t_64 = some (.int (if s_idx / 4 = 0 then 1 else 0)) :=
    exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA (beq_iff_eq.mp hsr_ok.1.1.1.2)
  have hsu_0 : ∃ z, exactVal envF M₀ t_67 = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ 63 ∧ (s_idx / 4 = 0 → z = ((4 * (t / 32) + s_idx % 4 : Nat) : ℤ)) := by
    have h0 := hsr_ok.1.1.2; cases hv : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) t_67 with | none => simp [hv] at h0 | some z =>
      simp only [hv, decide_eq_true_eq] at h0; exact ⟨z, exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hv, h0.1, by omega, h0.2.2⟩
  have hsu_0_b : ∃ z, exactVal envF M₀ t_67 = some (.int z) ∧ 0 ≤ z ∧ z < 2 ^ 63 := let ⟨z, h1, h2, h3, _⟩ := hsu_0; ⟨z, h1, h2, h3⟩
  have hshit_0 : exactVal envF M₀ t_69 = some (.int (if s_idx / 4 = 0 then 1 else 0)) := by
    have hsp0 := hsr_ok.1.2; have hglr0 := hsr_ok.2
    cases hvs : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) (t_68) with | none => simp [hvs] at hsp0 | some vs =>
    simp only [hvs, decide_eq_true_eq] at hsp0
    have hsp_ev := exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hvs
    have hcmp := exactVal_setp_s32 (c := .ge) hsp_ev h444_ex hsp0.1 hsp0.2.1 (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
    cases hvg : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_67) (SymTerm.const 15)) with | none => simp [hvg] at hglr0 | some vg =>
    cases hvl : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_67) (SymTerm.const 128)) with | none => simp [hvg, hvl] at hglr0 | some vl =>
    cases hvr : evalPureIntOver (fun _ => none) (ovAddr (t / 32) s_idx) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_68) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_67) (SymTerm.const 1020))) (t_59)) with | none => simp [hvg, hvl, hvr] at hglr0 | some vr =>
    simp only [hvg, hvl, hvr, decide_eq_true_eq] at hglr0
    have hge := exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hvg
    have hle := exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hvl
    have hre := exactVal_of_evalPureIntOver (fun _ _ h => by cases h) hovA hvr
    by_cases hp : s_idx / 4 = 0
    · simp only [hp, ↓reduceIte]
      obtain ⟨rfl, rfl, rfl⟩ := hglr0.2.2.2.1 hp
      have hvs_eq : vs = (s_idx : ℤ) := hsp0.2.2 hp; subst hvs_eq
      simp only [Cmp.eval, decide_eq_true_eq, ge_iff_le] at hcmp; rw [if_neg (by omega)] at hcmp
      exact exactVal_sc_hit_one hge hcmp hle hre
    · simp only [hp, ↓reduceIte]
      exact exactVal_sc_hit_zero hge ⟨_, hcmp, by split_ifs <;> simp⟩ hle hre hglr0.1 hglr0.2.1 hglr0.2.2.1 (hglr0.2.2.2.2 hp)
  have hp0_lt : s_idx / 4 < 1 := by have := cf.hNsplit; omega
  have hp0 : s_idx / 4 = 0 := by omega
  have hlhit_0' : exactVal envF M₀ t_64 = some (.int 1) := by simpa [hp0] using hlhit_0
  have hleq_0 : ∃ z, exactVal envF M₀ t_65 = some (.int z) ∧ (z = 0 ∨ z = 1) := exactVal_pbin_and_01 (exactVal_setp_s64_01 hlu_0 htid_b) ⟨1, hlhit_0', Or.inr rfl⟩
  have hlor_0 : exactVal envF M₀ t_66 = some (.int 1) := exactVal_pbin_or_1l hlhit_0' hleq_0
  have hshit_0' : exactVal envF M₀ t_69 = some (.int 1) := by simpa [hp0] using hshit_0
  have hseq_0 : ∃ z, exactVal envF M₀ t_70 = some (.int z) ∧ (z = 0 ∨ z = 1) := exactVal_pbin_and_01 (exactVal_setp_s64_01 hsu_0_b htid_b) ⟨1, hshit_0', Or.inr rfl⟩
  have hsor_0 : exactVal envF M₀ t_71 = some (.int 1) := exactVal_pbin_or_1l hshit_0' hseq_0
  have hsor2_0 : exactVal envF M₀ t_72 = some (.int 1) := exactVal_pbin_or_1r ⟨0, exactVal_pbin_and_0r hseq_0 (exactVal_pnot_one hshit_0'), Or.inl rfl⟩ hshit_0'
  have hbr_0 : exactVal envF M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_66) (SymTerm.app1 (Fn1.pnot) (t_71))) = some (.int 0) := (exactVal_pbin_and_0r ⟨1, hlor_0, Or.inr rfl⟩ (exactVal_pnot_one hsor_0))
  have hbr_1 : exactVal envF M₀ (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_71) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (t_66)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_65) (SymTerm.app1 (Fn1.pnot) (t_64))) (t_72)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_64) (t_72))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_63) (t_67))))) = some (.int 1) := (exactVal_pbin_and_11 hsor_0 (exactVal_pbin_or_1r ⟨0, (exactVal_pnot_one hlor_0), Or.inl rfl⟩ (exactVal_pbin_or_1l (exactVal_pbin_or_1r ⟨0, (exactVal_pbin_and_0l (exactVal_pbin_and_0r hleq_0 (exactVal_pnot_one hlhit_0')) ⟨1, hsor2_0, Or.inr rfl⟩), Or.inl rfl⟩ (exactVal_pbin_and_11 hlhit_0' hsor2_0)) (exactVal_setp_s64_01 hlu_0 hsu_0_b))))
  rw [exactVal_selp_false hbr_0 (by decide), exactVal_selp_true hbr_1]
  have hu_eq : exactVal envF M₀ t_67 = some (.int ((4 * (t / 32) + s_idx % 4 : Nat) : ℤ)) := by
    obtain ⟨z, hz, _, _, heq⟩ := hsu_0; rw [heq hp0] at hz; exact hz
  have hrd_sc := exactVal_readOf (N := asNumerics) (d := rd_2) (tTerm := t_67) (kTerm := .var (.iter 0))
    (tv := ((4 * (t / 32) + s_idx % 4 : Nat) : ℤ)) (kv := (k : ℤ)) hruns
    (show EnvGlobalAgree env envF from envGlobalAgree_envAtIndices_partIndex env 0 t k 356 0 (p_idx : ℤ))
    (List.mem_of_getElem? (i := 2) rfl) hu_eq (by rw [exactVal_var, henvF_def]; simp [envAt])
  dsimp only [rd_2] at hrd_sc
  rw [hrd_sc]
  have htv_lt : 4 * (t / 32) + s_idx % 4 < 16 := by omega
  have hsc_ev := eval_rd2_scale (tv := 4 * (t / 32) + s_idx % 4) (kv := (k : ℤ)) cf hcx hcy hcz htv_lt (by omega) hbase hruns
  dsimp only [rd_2] at hsc_ev
  rw [hsc_ev]; refine congrArg (fun x : ℝ => some (Val.num .fp32 (x : ExtReal ℝ))) ?_
  congr 1
  · exact Fin.ext (by dsimp only; omega)
  · exact Fin.ext (by dsimp only; omega)

/-! ## 7. Exact `oaccum` Reads, 4× + Remainder FMA Folds, `o_final_values`, & `final_values` -/

private theorem eval_oaccum_base_and_oob
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t : Nat} {kv : ℤ}
    (cf : CoreFacts L M₀ sz i) (hcx : cid.x < L.nctaid.x) (ht : t < 128)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env) :
    exactVal (envAt env 0 (t : ℤ) kv) M₀ t_76 = some (.int 0) ∧
    exactVal (envAt env 0 (t : ℤ) kv) M₀ t_78 =
      some (.int (paramInt L 120 .w64 + (((4 * cid.x + t / 32) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) := by
  set envK := envAt env 0 (t : ℤ) kv
  have hcx4_lt : 4 * cid.x + 3 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
  have hcta := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envK) cf hcx (fun v hv hs hnt hni _ => by
    simp only [envK, envAt, hnt, hni 0, ↓reduceIte]
    rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
  have hchk : ((List.range 128).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t_11 == some ((t0 / 32 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) (t_77) == some ((4 * t0 : Nat) : ℤ)) = true := by decide
  have hc := List.all_eq_true.mp hchk t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true] at hc
  have hv : ∀ v z, (if v == .tid then some (t : ℤ) else none) = some z → envK v = some (.int z) := by
    intro v z hv'; split_ifs at hv' with h; cases hv'; rw [beq_iff_eq.mp h]; simp [envK, envAt]
  have htw := exactVal_of_evalPureIntOver (M₀ := M₀) hv (fun _ _ h => by cases h) (beq_iff_eq.mp hc.1)
  have htid4 := exactVal_of_evalPureIntOver (M₀ := M₀) hv (fun _ _ h => by cases h) (beq_iff_eq.mp hc.2)
  have hsub : exactVal envK M₀ (.app2 (.ibin .sub { basic := .s, width := .w32 }) t_74 t_75) =
      some (.int ((sz.Lq - 4 * cid.x : Nat) : ℤ)) := by
    refine exactVal_ibin_s32 hcta.2.2.2.2.2.1 hcta.2.2.2.2.2.2.1 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
      (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    have hs : (sz.Lq : ℤ) - ((4 * cid.x : Nat) : ℤ) = ((sz.Lq - 4 * cid.x : Nat) : ℤ) := by omega
    rw [hs, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)]
  have hoob : exactVal envK M₀ t_76 = some (.int 0) := by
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
  have hmul32 : exactVal envK M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 204 .w32)) t_75) =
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
    (hoob : exactVal env M₀ t_76 = some (.int 0))
    (haddr : exactVal env M₀ addrT =
      some (.int (paramInt L 120 .w64 + (((s_idx * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4))) :
    have hr : 4 * cid.x + t / 32 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    have hc : 4 * (t % 32) + colOff < sz.D := by have := cf.hD; omega
    let cellAddr := if colOff = 0 then addrT else .app2 (.ibin .add { basic := .b, width := .w64 }) addrT (.const ((4 * colOff : Nat) : ℤ))
    exactVal env M₀ (.app3 .selp t_76 (.const 0) (.app1 (.initCell .w32) cellAddr)) =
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
    exactVal envK M₀ t_81 = some (.int (paramInt L 120 .w64 + ((((4 * k) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) ∧
    exactVal envK M₀ t_87 = some (.int (paramInt L 120 .w64 + ((((4 * k + 1) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) ∧
    exactVal envK M₀ t_84 = some (.int (paramInt L 120 .w64 + ((((4 * k + 2) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) ∧
    exactVal envK M₀ t_82 = some (.int (paramInt L 120 .w64 + ((((4 * k + 3) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) := by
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
  have hk16 : exactVal envK M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.iter 0)) t_80) =
      some (.int ((k * (16 * (sz.Lq * 128)) : Nat) : ℤ)) := by
    refine exactVal_ibin_s64 hiter_k hstr16 (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
      (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    have hm : (k : ℤ) * ((16 * (sz.Lq * 128) : Nat) : ℤ) = ((k * (16 * (sz.Lq * 128)) : Nat) : ℤ) := by push_cast; ring
    have hlt : ((k * (16 * (sz.Lq * 128)) : Nat) : ℤ) < 2 ^ 64 := by
      have := cf.hNsplit; have := cf.hLq_128; have hk_le : (k : ℤ) ≤ 4 := by omega
      push_cast; nlinarith
    rw [hm, Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt]
  have ha0 : exactVal envK M₀ t_81 =
      some (.int (paramInt L 120 .w64 + ((((4 * k) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) := by
    have heq : paramInt L 120 .w64 + (((4 * cid.x + t / 32) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 + ((k * (16 * (sz.Lq * 128)) : Nat) : ℤ) =
        paramInt L 120 .w64 + ((((4 * k) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 := by push_cast; ring
    have h := exactVal_add_w64_mod (bas := .s) hbase_oa hk16 (by rw [heq]; exact hld0.1) (by rw [heq]; have := hld0.2.1; omega)
    dsimp only [t_81]; rwa [heq] at h
  have ha1 : exactVal envK M₀ t_87 =
      some (.int (paramInt L 120 .w64 + ((((4 * k + 1) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) := by
    have heq : paramInt L 120 .w64 + ((((4 * k) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 + ((4 * (sz.Lq * 128) : Nat) : ℤ) =
        paramInt L 120 .w64 + ((((4 * k + 1) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 := by push_cast; ring
    have h := exactVal_add_w64_mod (bas := .s) ha0 hstr4 (by rw [heq]; exact hld1.1) (by rw [heq]; have := hld1.2.1; omega)
    dsimp only [t_87]; rwa [heq] at h
  have hstr8 : exactVal envK M₀ (.app2 (.shl { basic := .b, width := .w64 }) t_79 (.const 3)) =
      some (.int ((8 * (sz.Lq * 128) : Nat) : ℤ)) := by
    have h := exactVal_shl_w64 (bas := .b) (k := 3) hstr1 (Nat.cast_nonneg _) (by decide) (by decide) (by have := cf.hLq_128; simp; omega)
    simpa only [show ((sz.Lq * 128 : Nat) : ℤ) * 2 ^ (3 : ℤ).toNat = ((8 * (sz.Lq * 128) : Nat) : ℤ) by push_cast; ring] using h
  have ha2 : exactVal envK M₀ t_84 =
      some (.int (paramInt L 120 .w64 + ((((4 * k + 2) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) := by
    have heq : paramInt L 120 .w64 + ((((4 * k) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 + ((8 * (sz.Lq * 128) : Nat) : ℤ) =
        paramInt L 120 .w64 + ((((4 * k + 2) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 := by push_cast; ring
    have h := exactVal_add_w64_mod (bas := .s) ha0 hstr8 (by rw [heq]; exact hld2.1) (by rw [heq]; have := hld2.2.1; omega)
    dsimp only [t_84]; rwa [heq] at h
  have hstr12 : exactVal envK M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) t_79 (.const 12)) =
      some (.int ((12 * (sz.Lq * 128) : Nat) : ℤ)) := by
    refine exactVal_ibin_s64 hstr1 (exactVal_const envK M₀ 12) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (by decide) (by decide) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    rw [show ((sz.Lq * 128 : Nat) : ℤ) * 12 = ((12 * (sz.Lq * 128) : Nat) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)]
  have ha3 : exactVal envK M₀ t_82 =
      some (.int (paramInt L 120 .w64 + ((((4 * k + 3) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) := by
    have heq : paramInt L 120 .w64 + ((((4 * k) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 + ((12 * (sz.Lq * 128) : Nat) : ℤ) =
        paramInt L 120 .w64 + ((((4 * k + 3) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 := by push_cast; ring
    have h := exactVal_add_w64_mod (bas := .s) ha0 hstr12 (by rw [heq]; exact hld3.1) (by rw [heq]; have := hld3.2.1; omega)
    dsimp only [t_82]; rwa [heq] at h
  exact ⟨ha0, ha1, ha2, ha3⟩

private theorem eval_oaccum_rem_addr
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {i : flash_fwd_splitkv_combine_kernel_In ℝ sz.Nsplit sz.B sz.H sz.D sz.Lq}
    {cuts : CutVal} {env : Var → Option (Val ℝ)} {cid : Dim3} {t k : Nat}
    (cf : CoreFacts L M₀ sz i) (hcx : cid.x < L.nctaid.x) (ht : t < 128)
    (hk : k < sz.Nsplit % 4)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env) :
    exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ t_91 =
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
  have hbase_q : exactVal envK M₀ (.app3 .selp t_42 t_78
      (.app2 (.ibin .add { basic := .s, width := .w64 }) t_78
        (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) t_43 t_80))) =
      some (.int (paramInt L 120 .w64 + ((((4 * (sz.Nsplit / 4)) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4)) := by
    by_cases hlt4 : sz.Nsplit < 4
    · have h1 : exactVal envK M₀ t_42 = some (.int 1) := by simpa [hlt4] using hcta.2.2.2.2.2.2.2.1
      rw [exactVal_selp_true h1, hbase_oa]
      have hq0 : sz.Nsplit / 4 = 0 := by omega
      simp [hq0]
    · have h0 : exactVal envK M₀ t_42 = some (.int 0) := by simpa [hlt4] using hcta.2.2.2.2.2.2.2.1
      rw [exactVal_selp_false h0 (by decide)]
      have htm := hcta.2.2.2.2.2.2.2.2.1 (by omega)
      have hmul : exactVal envK M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) t_43 t_80) =
          some (.int (((sz.Nsplit / 4) * (16 * (sz.Lq * 128)) : Nat) : ℤ)) := by
        refine exactVal_ibin_s64 htm hstr16 (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
          (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) ?_
        simp only [IBin.eval, Option.map_some, Option.some.injEq]
        have hm : ((sz.Nsplit / 4 : Nat) : ℤ) * ((16 * (sz.Lq * 128) : Nat) : ℤ) = (((sz.Nsplit / 4) * (16 * (sz.Lq * 128)) : Nat) : ℤ) := by push_cast; ring
        have hlt : (((sz.Nsplit / 4) * (16 * (sz.Lq * 128)) : Nat) : ℤ) < 2 ^ 64 := by
          have := cf.hNsplit; have := cf.hLq_128
          have h1 : (sz.Nsplit / 4) * (16 * (sz.Lq * 128)) ≤ 4 * (16 * (sz.Lq * 128)) := Nat.mul_le_mul_right _ (by omega)
          omega
        rw [hm, Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt]
      have heq : paramInt L 120 .w64 + (((4 * cid.x + t / 32) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 + (((sz.Nsplit / 4) * (16 * (sz.Lq * 128)) : Nat) : ℤ) =
          paramInt L 120 .w64 + ((((4 * (sz.Nsplit / 4)) * sz.Lq + (4 * cid.x + t / 32)) * 128 + 4 * (t % 32) : Nat) : ℤ) * 4 := by push_cast; ring
      have hadd := exactVal_add_w64_mod (bas := .s) hbase_oa hmul (by rw [heq]; exact hld_q.1) (by rw [heq]; have := hld_q.2.1; omega)
      rwa [heq] at hadd
  have hiter_k : exactVal envK M₀ (.var (.iter 0)) = some (.int (k : ℤ)) := by rw [exactVal_var]; simp [envK, envAt]
  have hk4 : exactVal envK M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.iter 0)) t_86) =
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
  dsimp only [t_91]; rwa [heq] at hadd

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
    let initT := match fIdx with | 0 => t_89 | 1 => t_94 | 2 => t_95 | _ => t_96
    let reg : Nat := match fIdx with | 0 => 374 | 1 => 375 | 2 => 372 | _ => 373
    exactVal env M₀ (.app3 .selp t_245 (.const 0)
      (.app3 .selp t_246 initT (.app2 (.carried 399 3 reg) (.var .tid) t_93))) =
      some (.num .fp32 (((∑ k : Fin sz.Nsplit, softmaxWeight i cf.hB cf.hH r k * i.oaccum k ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c : ℝ) : ExtReal ℝ))) := by
  intro hr colOff hc r c initT reg
  have hcta_env := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := env) cf hcx (fun v hv _ hnt hni _ => by
    rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
  have htid_env : exactVal env M₀ (.var .tid) = some (.int t) := by
    rw [exactVal_var, hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcta_at : ∀ kv : ℤ,
      (4 ≤ sz.Nsplit → exactVal (envAt env 0 (t : ℤ) kv) M₀ t_43 = some (.int ((sz.Nsplit / 4 : Nat) : ℤ))) ∧
      exactVal (envAt env 0 (t : ℤ) kv) M₀ t_93 = some (.int ((sz.Nsplit % 4 : Nat) : ℤ)) ∧
      exactVal (envAt env 0 (t : ℤ) kv) M₀ t_42 = some (.int (if sz.Nsplit < 4 then 1 else 0)) := by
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
        (.app3 (.familyReadOf 0 356 0) (.var .tid) (.var (.iter 0)) (.app2 .idxCons (.const p_idx) (.const 0))) = some vk ∧
        FP.ofVal .fp32 vk = some ((wFn (4 * k + p_idx) : ℝ) : ExtReal ℝ) := by
    intro p_idx hp k hk
    have hs : 4 * k + p_idx < sz.Nsplit := by omega
    exact ⟨_, eval_fd0_scale cf hcx hcy hcz ht hk hp hbase hruns, by simp [FP.ofVal, wFn, hs, r]⟩
  have hmain_f : 4 ≤ sz.Nsplit →
      exactVal env M₀ (.app2 (.carried 353 3 reg) (.var .tid) t_43) =
        some (.num .fp32 (((∑ s ∈ Finset.range (4 * (sz.Nsplit / 4)), wFn s * vFn s : ℝ) : ExtReal ℝ))) := by
    intro hge4
    have hN_pos : 1 ≤ sz.Nsplit / 4 := by omega
    have htr_loop : ∀ k < sz.Nsplit / 4, t_43.evalVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ = some (.int ((sz.Nsplit / 4 : Nat) : ℤ)) := by
      intro k _
      have h := (hcta_at (k : ℤ)).1 hge4
      rwa [exactVal, readExp_of_noMathOps (by decide : noMathOps t_43 = true)] at h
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
  have hinit_eq : initT = .app3 .selp t_42 (.const 0) (.app2 (.carried 353 3 reg) (.var .tid) t_43) := by
    rcases (show fIdx = 0 ∨ fIdx = 1 ∨ fIdx = 2 ∨ fIdx = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have hinit_ev : ∃ vi, exactVal env M₀ initT = some vi ∧
      FP.ofVal .fp32 vi = some (((∑ s ∈ Finset.range (4 * (sz.Nsplit / 4)), wFn s * vFn s : ℝ) : ExtReal ℝ)) ∧
      (4 ≤ sz.Nsplit → vi = .num .fp32 (((∑ s ∈ Finset.range (4 * (sz.Nsplit / 4)), wFn s * vFn s : ℝ) : ExtReal ℝ))) := by
    rw [hinit_eq]
    by_cases hlt4 : sz.Nsplit < 4
    · have h1 : exactVal env M₀ t_42 = some (.int 1) := by simpa [hlt4] using hcta_env.2.2.2.2.2.2.2.1
      rw [exactVal_selp_true h1, exactVal_const]
      have hq0 : sz.Nsplit / 4 = 0 := by omega
      exact ⟨.int 0, rfl, by simp [hq0, FP.ofVal_fp32_int_zero], fun h => by omega⟩
    · have h0 : exactVal env M₀ t_42 = some (.int 0) := by simpa [hlt4] using hcta_env.2.2.2.2.2.2.2.1
      rw [exactVal_selp_false h0 (by decide), hmain_f (by omega)]
      exact ⟨_, rfl, rfl, fun _ => rfl⟩
  by_cases hrem0 : sz.Nsplit % 4 = 0
  · have h1 : exactVal env M₀ t_246 = some (.int 1) := by simpa [hrem0] using hcta_env.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [exactVal_selp_true h1]
    have hge4 : 4 ≤ sz.Nsplit := by have := cf.hNsplit; omega
    obtain ⟨vi, hvi, _, hnum⟩ := hinit_ev
    rw [hvi, hnum hge4, show 4 * (sz.Nsplit / 4) = sz.Nsplit by omega, hsum_fin]
  · have h0 : exactVal env M₀ t_246 = some (.int 0) := by simpa [hrem0] using hcta_env.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [exactVal_selp_false h0 (by decide)]
    have hR_pos : 1 ≤ sz.Nsplit % 4 := by omega
    have htr_rem_loop : ∀ k < sz.Nsplit % 4, t_93.evalVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ = some (.int ((sz.Nsplit % 4 : Nat) : ℤ)) := by
      intro k _
      have h := (hcta_at (k : ℤ)).2.1
      rwa [exactVal, readExp_of_noMathOps (by decide : noMathOps t_93 = true)] at h
    have hw_rem : ∀ k < sz.Nsplit % 4, ∃ vk, exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ t_90 = some vk ∧
        FP.ofVal .fp32 vk = some ((wFn (4 * (sz.Nsplit / 4) + k) : ℝ) : ExtReal ℝ) := fun k hk =>
      ⟨_, eval_sc_rem cf hcx hcy hcz ht hk hbase hruns, by simp [FP.ofVal, wFn, show 4 * (sz.Nsplit / 4) + k < sz.Nsplit by omega, r]⟩
    have hinit_at0 : ∃ vi, exactVal (envAt env 0 (t : ℤ) 0) M₀ initT = some vi ∧
        FP.ofVal .fp32 vi = some (((∑ s ∈ Finset.range (4 * (sz.Nsplit / 4)), wFn s * vFn s : ℝ) : ExtReal ℝ)) := by
      rw [henv_eq]; obtain ⟨vi, h1, h2, _⟩ := hinit_ev; exact ⟨vi, h1, h2⟩
    have hrem_f : exactVal env M₀ (.app2 (.carried 399 3 reg) (.var .tid) t_93) =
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
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t_11 == some ((t0 / 32 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t_244 == some ((4 * (t0 % 32) : Nat) : ℤ)) = true := by decide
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
  have hrow32 : exactVal envW M₀ t_239 = some (.int ((4 * cid.x + t / 32 : Nat) : ℤ)) := by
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
  have hb_ex : exactVal envW M₀ t_241 = some (.int 0) := exactVal_cvt_w32_to_w64 (dstS := false) hdiv1 (by decide) (by decide)
  have hh_ex : exactVal envW M₀ t_242 = some (.int 0) := exactVal_cvt_w32_to_w64 (dstS := false) hdiv2 (by decide) (by decide)
  have hlq64 : exactVal envW M₀ t_103 = some (.int (sz.Lq : ℤ)) := exactVal_cvt_w32_to_w64 (dstS := false) h180_ev (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
  have hh64 : exactVal envW M₀ t_105 = some (.int 1) := exactVal_cvt_w32_to_w64 (dstS := false) h96_ev (by decide) (by decide)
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
  have hr_ex : exactVal envW M₀ t_243 = some (.int ((4 * cid.x + t / 32 : Nat) : ℤ)) := by
    have h := exactVal_add_w64_mod (bas := .s) hzz4 htw64 (by omega) (by have := cf.hLq_128; omega)
    dsimp only [t_243]
    simpa only [zero_add, show ((4 * cid.x : Nat) : ℤ) + ((t / 32 : Nat) : ℤ) = ((4 * cid.x + t / 32 : Nat) : ℤ) by push_cast; ring] using h
  have e0 := evalInt_of_exactVal_noMath (by decide) hb_ex
  have e1 := evalInt_of_exactVal_noMath (by decide) hr_ex
  have e2 := evalInt_of_exactVal_noMath (by decide) hh_ex
  have ec0 := evalInt_of_exactVal_noMath (by decide) hcol0_ex
  cases isW3 with
  | false =>
    change List.mapM (evalInt envW M₀) [t_241, t_243, t_242, t_244] = _
    rw [List.mapM_cons, e0, List.mapM_cons, e1, List.mapM_cons, e2, List.mapM_cons, ec0]; rfl
  | true =>
    have hcol2_ex : exactVal envW M₀ (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const 2) t_244) =
        some (.int ((4 * (t % 32) + 2 : Nat) : ℤ)) := by
      have h := exactVal_add_w64_mod (bas := .s) (exactVal_const envW M₀ 2) hcol0_ex (by omega) (by omega)
      simpa only [show (2 : ℤ) + ((4 * (t % 32) : Nat) : ℤ) = ((4 * (t % 32) + 2 : Nat) : ℤ) by push_cast; ring] using h
    have ec2 := evalInt_of_exactVal_noMath (by decide) hcol2_ex
    change List.mapM (evalInt envW M₀) [t_241, t_243, t_242, _] = _
    rw [List.mapM_cons, e0, List.mapM_cons, e1, List.mapM_cons, e2, List.mapM_cons, ec2]; rfl

/-- Unconditional functional correctness of `output.o` (`w_2`, `w_3`) under `SafeCombineAll`
alone — holds for ALL `1 < Nsplit ≤ 4` and ALL rows (including all-`-∞` rows). -/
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
`flash_fwd_splitkv_combine_kernel` (sm100, `sm100_e2cbadafb2`, `Log_max_splits = 2`, `M = 4`) over `ℝ`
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
    have ht_ok : t < 16 ∧ t % 4 = 0 := by
      have hgd_ex : exactVal envW M₀ (.app2 (.pbin .and) t_97 t_98) = some (.int 1) := by
        change HoldsIn envW M₀ (.app2 (.pbin .and) t_97 t_98) at hguard
        rwa [exactVal, readExp_of_noMathOps (by decide)]
      have htid_g := (exactVal_pbin_and_eq_one hgd_ex).1
      have hchk_g : ((List.range 128).all fun t0 =>
          evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t_97 ==
            some (if t0 < 16 ∧ t0 % 4 = 0 then 1 else 0)) = true := by decide
      have hev_g := exactVal_of_evalPureIntOver (M₀ := M₀) hv_w (fun _ _ h => by cases h)
        (beq_iff_eq.mp (List.all_eq_true.mp hchk_g t (List.mem_range.mpr ht)))
      rw [htid_g] at hev_g; split_ifs at hev_g with h <;> simp_all
    have hr : 4 * cid.x + t / 4 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    let r : Fin sz.Lq := ⟨4 * cid.x + t / 4, hr⟩
    let keep : Finset (Fin sz.Nsplit) := Finset.univ.filter (fun j => i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r ≠ ⊥)
    have hne : keep.Nonempty := by
      obtain ⟨s0, hs0_lt, v0, x0, hld0, hfp0⟩ := hsafe_fv.2 (4 * cid.x + t / 4) hr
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
    have hidx_w0 : idx = [0, 0, ((4 * cid.x + t / 4 : Nat) : ℤ)] := by
      have h464_w : exactVal envW M₀ (.var (.param 464 .w8)) = some (.int 0) := by
        rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_464]
      have h465_w : exactVal envW M₀ (.var (.param 465 .w8)) = some (.int 0) := by
        rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_465]
      have h465_0 : exactVal envW M₀ t_99 = some (.int 1) :=
        exactVal_setp_s64 (c := .eq) h465_w (exactVal_const _ _ 0) (by decide) (by decide) (by decide) (by decide)
      have h464_0 : exactVal envW M₀ t_100 = some (.int 1) :=
        exactVal_setp_s64 (c := .eq) h464_w (exactVal_const _ _ 0) (by decide) (by decide) (by decide) (by decide)
      have h465_and_464 : exactVal envW M₀ t_101 = some (.int 1) :=
        exactVal_pbin_and_11 h465_0 h464_0
      have hchk_r : ((List.range 16).all fun t0 =>
          evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) (t_8) == some ((t0 / 4 : Nat) : ℤ)) = true := by decide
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
      have hrow64 : exactVal envW M₀ t_102 = some (.int ((4 * cid.x + t / 4 : Nat) : ℤ)) := by
        have h := exactVal_add_w64_mod (bas := .s) hcx4 hr_tid (by omega) (by have := cf.hLq_128; omega)
        dsimp only [t_102]
        simpa only [show ((4 * cid.x : Nat) : ℤ) + ((t / 4 : Nat) : ℤ) = ((4 * cid.x + t / 4 : Nat) : ℤ) by push_cast; ring] using h
      have hlq64 : exactVal envW M₀ t_103 = some (.int (sz.Lq : ℤ)) := exactVal_cvt_w32_to_w64 (dstS := false) h180_ev (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
      have hh64 : exactVal envW M₀ t_105 = some (.int 1) := exactVal_cvt_w32_to_w64 (dstS := false) h96_ev (by decide) (by decide)
      have hdiv : exactVal envW M₀ t_104 = some (.int 0) :=
        exactVal_ibin_s64 (op := .div) hrow64 hlq64 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := 0) (by
          simp only [IBin.eval, show (sz.Lq : ℤ) ≠ 0 by omega, show (sz.Lq : ℤ) ≠ -1 by omega, false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
          rw [Int.tdiv_eq_ediv_of_nonneg (Nat.cast_nonneg _), Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by omega)]; rfl)
      have hrem : exactVal envW M₀ t_109 = some (.int ((4 * cid.x + t / 4 : Nat) : ℤ)) :=
        exactVal_ibin_s64 (op := .rem) hrow64 hlq64 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := ((4 * cid.x + t / 4 : Nat) : ℤ)) (by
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
      have hi2 : evalInt envW M₀ w_0.elem.indices[2] = some ((4 * cid.x + t / 4 : Nat) : ℤ) := evalInt_of_exactVal_noMath (by decide) (by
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
    have h0 : exactVal envW M₀ (.app1 .pnot t_98) = some (.int 0) :=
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

end FA_2.flash_fwd_splitkv_combine_kernel.sm100_e2cbadafb2.Functional
