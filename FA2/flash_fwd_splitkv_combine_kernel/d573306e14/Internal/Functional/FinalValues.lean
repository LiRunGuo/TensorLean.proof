import FA2.flash_fwd_splitkv_combine_kernel.d573306e14.Internal.Structural.Structural
import FA2.flash_fwd_splitkv_combine_kernel.d573306e14.Internal.Numerics.Summary
import Reconstruct.FinalValue

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) Functional Correctness (`AllFinalValuesUnder`) proof for
`flash_fwd_splitkv_combine_kernel` (sm90, `d573306e14`, `Log_max_splits = 1`, `M = 2`), over `ℝ`.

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
open _ZN5flash32flash_fwd_splitkv_combine_kernelI23Flash_fwd_kernel_traitsILi128ELi64ELi128ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi4ES3_EELi4ELi1ELb1EEEvNS_16Flash_fwd_paramsE
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template
  (flash_fwd_splitkv_combine_kernel_spec flash_fwd_splitkv_combine_kernel_In flash_fwd_splitkv_combine_kernel_Out)

namespace FA_2.flash_fwd_splitkv_combine_kernel.d573306e14.Functional

/-- Functional safe domain for `flash_fwd_splitkv_combine_kernel` (`d573306e14`, `Log_max_splits = 1`):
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

/-! ## 1. Pure Structural `SymTerm` Equality & Integer Arithmetic Helpers -/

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

/-! ## 2. Minimal Launch Precondition Facts (`CoreFacts`) under `SafeCombineAll` -/

private structure CoreFacts (L : Launch ℝ) (sz : Sizes) : Prop where
  hB        : sz.B = 1
  hH        : sz.H = 1
  hD        : sz.D = 128
  hLq_pos   : 0 < sz.Lq
  hLq_mod4  : sz.Lq % 4 = 0
  hLq_128   : (sz.Lq : ℤ) * 128 < 2 ^ 31
  hNsplit   : 1 < sz.Nsplit ∧ sz.Nsplit ≤ 2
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
  have hN_b : 1 < sz.Nsplit ∧ sz.Nsplit ≤ 2 := by omega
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

/-! ## 3. Shared CTA-Level Pure-Integer Evaluation (`t_26`, `t_27`, `t_28`, `t_55`, `t_56`, `t_62`, `t_72`, `t_74`) -/

private theorem eval_cta_ints
    {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes} {cuts : CutVal} {env : Var → Option (Val ℝ)}
    {cid : Dim3} {t : Nat}
    (cf : CoreFacts L sz) (hcx : cid.x < L.nctaid.x)
    (hagree : ∀ v : Var, isCallTableVar v = false → isThreadLocalSreg v = false →
      v ≠ .tid → (∀ d, v ≠ .iter d) → env v = cutThreadEnv cuts L cid t v) :
    exactVal env M₀ Numerics.t_26 = some (.int (sz.Lq : ℤ)) ∧
    exactVal env M₀ Numerics.t_27 = some (.int ((4 * cid.x : Nat) : ℤ)) ∧
    exactVal env M₀ Numerics.t_28 = some (.int ((sz.Lq - 4 * cid.x : Nat) : ℤ)) ∧
    exactVal env M₀ Numerics.t_55 = some (.int (sz.Lq : ℤ)) ∧
    exactVal env M₀ Numerics.t_56 = some (.int ((4 * cid.x : Nat) : ℤ)) ∧
    exactVal env M₀ Numerics.t_62 = some (.int (sz.Nsplit : ℤ)) ∧
    exactVal env M₀ Numerics.t_72 = some (.int 1) ∧
    exactVal env M₀ Numerics.t_74 = some (.int 0) := by
  have hcx4_lt : 4 * cid.x + 3 < sz.Lq := by
    have := cf.hgx; have := cf.hLq_mod4; omega
  have hLq_lt31 : (sz.Lq : ℤ) < 2 ^ 31 := by have := cf.hLq_128; omega
  have hcx_lt31 : (cid.x : ℤ) < 2 ^ 31 := by omega
  have h96  : exactVal env M₀ (.var (.param 96  .w32)) = some (.int 1) := by
    rw [exactVal_var, hagree _ rfl rfl (by decide) (fun _ h => by cases h)]
    simp [cutThreadEnv, withCutVal, threadEnv, cf.hload_96]
  have h176 : exactVal env M₀ (.var (.param 176 .w32)) = some (.int 1) := by
    rw [exactVal_var, hagree _ rfl rfl (by decide) (fun _ h => by cases h)]
    simp [cutThreadEnv, withCutVal, threadEnv, cf.hload_176]
  have h180 : exactVal env M₀ (.var (.param 180 .w32)) = some (.int (sz.Lq : ℤ)) := by
    rw [exactVal_var, hagree _ rfl rfl (by decide) (fun _ h => by cases h)]
    simp [cutThreadEnv, withCutVal, threadEnv, cf.hload_180]
  have h444 : exactVal env M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)) := by
    rw [exactVal_var, hagree _ rfl rfl (by decide) (fun _ h => by cases h)]
    simp [cutThreadEnv, withCutVal, threadEnv, cf.hload_444]
  have h464 : exactVal env M₀ (.var (.param 464 .w8)) = some (.int 0) := by
    rw [exactVal_var, hagree _ rfl rfl (by decide) (fun _ h => by cases h)]
    simp [cutThreadEnv, withCutVal, threadEnv, cf.hload_464]
  have hcx_ev : exactVal env M₀ (.var (.sreg .ctaidX)) = some (.int (cid.x : ℤ)) := by
    rw [exactVal_var, hagree _ rfl rfl (by decide) (fun _ h => by cases h)]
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
  have ht26 : exactVal env M₀ Numerics.t_26 = some (.int (sz.Lq : ℤ)) :=
    exactVal_cvt_s32_to_s64 hm2 (Nat.cast_nonneg _) hLq_lt31
  have hsh : exactVal env M₀ (.app2 (.shl { basic := .b, width := .w32 }) (.var (.sreg .ctaidX)) (.const 2)) =
      some (.int ((4 * cid.x : Nat) : ℤ)) := by
    have h := exactVal_shl_b32 (k := 2) hcx_ev (Nat.cast_nonneg _) (by decide) (by decide) (by simp; omega)
    simpa only [show (cid.x : ℤ) * 2 ^ (2 : ℤ).toNat = ((4 * cid.x : Nat) : ℤ) by push_cast; ring] using h
  have ht27 : exactVal env M₀ Numerics.t_27 = some (.int ((4 * cid.x : Nat) : ℤ)) :=
    exactVal_cvt_s32_to_s64 hsh (Nat.cast_nonneg _) (by omega)
  have ht28 : exactVal env M₀ Numerics.t_28 = some (.int ((sz.Lq - 4 * cid.x : Nat) : ℤ)) := by
    refine exactVal_ibin_s64 ht26 ht27 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    have hsub : (sz.Lq : ℤ) - ((4 * cid.x : Nat) : ℤ) = ((sz.Lq - 4 * cid.x : Nat) : ℤ) := by omega
    rw [hsub, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  have ht55 : exactVal env M₀ Numerics.t_55 = some (.int (sz.Lq : ℤ)) :=
    exactVal_cvt_w64_to_w32 ht26 (Nat.cast_nonneg _) (by omega)
  have ht56 : exactVal env M₀ Numerics.t_56 = some (.int ((4 * cid.x : Nat) : ℤ)) :=
    exactVal_cvt_w64_to_w32 ht27 (Nat.cast_nonneg _) (by omega)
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
  have ht62 : exactVal env M₀ Numerics.t_62 = some (.int (sz.Nsplit : ℤ)) := by
    refine exactVal_ibin_s64 hmax (exactVal_const _ _ _) (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
      (by decide) (by decide) ?_
    simp only [IBin.eval, Option.map_some, Option.some.injEq]
    have ha : ((sz.Nsplit - 1 : Nat) : ℤ) + 1 = (sz.Nsplit : ℤ) := by have := cf.hNsplit; omega
    rw [ha, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)]
  have h464_16 : exactVal env M₀ (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 464 .w8))) = some (.int 0) :=
    exactVal_app1_int rfl h464 rfl
  have ht72 : exactVal env M₀ Numerics.t_72 = some (.int 1) :=
    exactVal_app2_int rfl h464_16 (exactVal_const _ _ _) rfl
  have ht74 : exactVal env M₀ Numerics.t_74 = some (.int 0) := by
    have h := exactVal_setp_s32 (c := .lt) h444 (exactVal_const _ _ 1)
      (Nat.cast_nonneg _) (by have := cf.hNsplit; omega) (by decide) (by decide)
    simp only [Cmp.eval, decide_eq_true_eq, show ¬ ((sz.Nsplit : ℤ) < 1) by have := cf.hNsplit; omega, ↓reduceIte] at h
    exact h
  exact ⟨ht26, ht27, ht28, ht55, ht56, ht62, ht72, ht74⟩

/-! ## 4. Exact Global `softmax_lseaccum` Read (`rd_2`, site 139) & Shared-Memory `sLSE` Read (`rd_4`, site 165) -/

private def rowLse {sz : Sizes} (i : (memSpec (𝕜 := ℝ)).In sz) (hB : sz.B = 1) (hH : sz.H = 1)
    (r : Fin sz.Lq) (s : Nat) : WithBot ℝ :=
  if hs : s < sz.Nsplit then i.softmax_lseaccum ⟨s, hs⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ r else ⊥

private def termUsesOnly (allowed : Var → Bool) : SymTerm → Bool
  | .const _ | .unknown => true
  | .var v => match v with | .readAt .. | .familyAt .. | .carriedAt .. | .wgElemAt .. => false | _ => allowed v
  | .app1 _ a => termUsesOnly allowed a
  | .app2 (.readOf g s p) a b => allowed (.readAt g s p 0 0) && termUsesOnly allowed a && termUsesOnly allowed b
  | .app2 (.carried s c i) a b => allowed (.carriedAt s c i 0 0) && termUsesOnly allowed a && termUsesOnly allowed b
  | .app2 (.readIn ..) _ _ | .app2 (.cutValue ..) _ _ | .app2 (.initElem ..) _ _ => false
  | .app2 _ a b => termUsesOnly allowed a && termUsesOnly allowed b
  | .app3 (.familyReadOf ..) _ _ _ | .app3 (.wgElemOf ..) _ _ _ | .app3 (.reduce ..) _ _ _ => false
  | .app3 _ a b c => termUsesOnly allowed a && termUsesOnly allowed b && termUsesOnly allowed c

private theorem evalVal_eq_of_termUsesOnly {e1 e2 : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    (allowed : Var → Bool)
    (hall : ∀ v, allowed v = true → e1 v = e2 v)
    (hr : ∀ g s p tv kv, allowed (.readAt g s p 0 0) = true → e1 (.readAt g s p tv kv) = e2 (.readAt g s p tv kv))
    (hc : ∀ s c i tv kv, allowed (.carriedAt s c i 0 0) = true → e1 (.carriedAt s c i tv kv) = e2 (.carriedAt s c i tv kv)) :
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
    | familyReadOf _ _ _ | wgElemOf _ _ _ | reduce _ _ => simp [termUsesOnly] at hok
    | selp | bfe _ | madLo _ | madWide _ | prmt | ffma _ _ | ffmaMix _ _ _ | substHoles _ _ =>
      simp only [termUsesOnly, Bool.and_eq_true] at hok
      simp only [SymTerm.evalVal, iha hok.1.1, ihb hok.1.2, ihc hok.2]

private theorem eval_rd2_lseaccum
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
    (ht' : t' < 128) (hsp_lt : t' / 4 < sz.Nsplit)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀) :
    have hr : 4 * cid.x + t' % 4 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    exactVal (envAt env 0 (t' : ℤ) kv) M₀ Numerics.rd_2.body =
      some (.num .fp32 (toExt (i.softmax_lseaccum ⟨t' / 4, hsp_lt⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ ⟨4 * cid.x + t' % 4, hr⟩))) := by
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
  have hcta_r := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t') (env := envR) cf hcx (fun _ _ _ _ _ => rfl)
  -- Check `t_25`, `t_29` on `envR` reflectively over `t' ∈ 0..127`:
  have hchk_t25_29 : ((List.range 128).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_25 == some ((t0 / 4 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_29 == some ((t0 % 4 : Nat) : ℤ)) = true := by decide
  have ht25_29 := List.all_eq_true.mp hchk_t25_29 t' (List.mem_range.mpr ht')
  simp only [Bool.and_eq_true] at ht25_29
  have ht25_r := exactVal_of_evalPureIntOver (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp ht25_29.1)
  have ht29_r := exactVal_of_evalPureIntOver (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp ht25_29.2)
  have h444_r : exactVal envR M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)) := by
    rw [exactVal_var]; simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_444]
  have hge_s : exactVal envR M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) Numerics.t_25 (.var (.param 444 .w32))) = some (.int 0) := by
    have h := exactVal_setp_s32 (c := .ge) ht25_r h444_r (Nat.cast_nonneg _) (by omega)
      (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
    simp only [Cmp.eval, decide_eq_true_eq, show ¬ ((sz.Nsplit : ℤ) ≤ ((t' / 4 : Nat) : ℤ)) by omega, ↓reduceIte] at h
    exact h
  have hle_r : exactVal envR M₀ (.app2 (.setp .le { basic := .s, width := .w64 }) Numerics.t_28 Numerics.t_29) = some (.int 0) := by
    have h := exactVal_setp_s64 (c := .le) hcta_r.2.2.1 ht29_r (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
      (Nat.cast_nonneg _) (by omega)
    simp only [Cmp.eval, decide_eq_true_eq, show ¬ (((sz.Lq - 4 * cid.x : Nat) : ℤ) ≤ ((t' % 4 : Nat) : ℤ)) by omega, ↓reduceIte] at h
    exact h
  have hgd_eq : r0.guard = .app2 (.pbin .and)
      (.app1 .pnot (.app2 (.setp .ge { basic := .s, width := .w32 }) Numerics.t_25 (.var (.param 444 .w32))))
      (.app1 .pnot (.app2 (.setp .le { basic := .s, width := .w64 }) Numerics.t_28 Numerics.t_29)) :=
    symEq_eq (by decide)
  have hguard : HoldsIn envR M₀ r0.guard := by
    rw [hgd_eq]
    have hg_ex : exactVal envR M₀ (.app2 (.pbin .and)
        (.app1 .pnot (.app2 (.setp .ge { basic := .s, width := .w32 }) Numerics.t_25 (.var (.param 444 .w32))))
        (.app1 .pnot (.app2 (.setp .le { basic := .s, width := .w64 }) Numerics.t_28 Numerics.t_29))) = some (.int 1) :=
      exactVal_app2_int rfl
        (exactVal_app1_int rfl hge_s rfl) (exactVal_app1_int rfl hle_r rfl) rfl
    rwa [exactVal, readExp_of_noMathOps (by decide)] at hg_ex
  have hlay : ((memSpec (𝕜 := ℝ)).spec sz).Layout = some _ := rfl
  have hmem_sz : ViewsInMemory ((memSpec (𝕜 := ℝ)).spec sz) params binding L M₀ := (hspec.2.2.2.2.2 sz s i hpre).1
  obtain ⟨view, hview, f_layout, hfl, idx, hidx, a, ha_ev, ha0, halt, hload_at⟩ :=
    load_span1_of_readEventLands (r := r0) (iter := 0) (hlift := rfl) Structural.view_forms hmem_sz hpre hread hgrid' rfl hguard hlay
  -- Evaluate `r0.lift`'s indices on `envR` = `[t'/4, 0, 0, 4*cid.x + t'%4]`:
  have hidx_eval : idx = [((t' / 4 : Nat) : ℤ), 0, 0, ((4 * cid.x + t' % 4 : Nat) : ℤ)] := by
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
    have hi0 := evalInt_of_exactVal_noMath (by decide) (exactVal_of_evalPureIntOver (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp hdiv_rem.1))
    have hrem4 := exactVal_of_evalPureIntOver (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp hdiv_rem.2)
    have hcx64 := exactVal_cvt_s32_to_s64 (dstS := false) hcx_ev (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
    have hcx4 : exactVal envR M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 4)) = some (.int ((4 * cid.x : Nat) : ℤ)) := by
      refine exactVal_ibin_s64 hcx64 (exactVal_const _ _ _) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (by decide) (by decide) ?_
      simp only [IBin.eval, Option.map_some, Option.some.injEq]
      rw [show (cid.x : ℤ) * 4 = ((4 * cid.x : Nat) : ℤ) by push_cast; ring, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)]
    have hrow64 : exactVal envR M₀ (.app2 (.ibin .add { basic := .s, width := .w64 })
        (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .rem { basic := .s, width := .w32 }) (.var .tid) (.const 4)))
        (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 4))) =
        some (.int ((4 * cid.x + t' % 4 : Nat) : ℤ)) := by
      refine exactVal_ibin_s64 hrem4 hcx4 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) ?_
      simp only [IBin.eval, Option.map_some, Option.some.injEq]
      rw [show ((t' % 4 : Nat) : ℤ) + ((4 * cid.x : Nat) : ℤ) = ((4 * cid.x + t' % 4 : Nat) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)]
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
    ⟨⟨t' / 4, hsp_lt⟩, ⟨0, by have := cf.hB; omega⟩, ⟨0, by have := cf.hH; omega⟩, ⟨4 * cid.x + t' % 4, hr⟩, ()⟩
  obtain ⟨target, wt, hev, hwt, hbytes, hld⟩ := hload_at e (by rw [hidx_eval]; dsimp only [e, Shape.Index.toInts]; rfl)
  have htarget_fp32 : ∀ (offExpr : Layout.Expr) (p : ℤ) (target : SrcType),
      eval binding params L M₀ (Layout.Expr.var "params.softmax_lseaccum_ptr" + offExpr) = some (.pointer p target) →
      target = .float .fp32 := by
    intro offExpr p target hev
    dsimp only [Spec.Lowering.eval] at hev
    cases h1 : srcVar binding params L "params.softmax_lseaccum_ptr" with
    | none => simp [h1] at hev
    | some v1 =>
      rw [h1] at hev
      cases h2 : eval binding params L M₀ offExpr with
      | none => simp [h2] at hev
      | some v2 =>
        rw [h2] at hev
        have hv1 : ∃ p0, v1 = .pointer p0 (.float .fp32) := by
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, cf.hint_168] at h1
          exact ⟨_, h1.symm⟩
        obtain ⟨p0, rfl⟩ := hv1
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
      some (.num .fp32 (toExt (i.softmax_lseaccum ⟨t' / 4, hsp_lt⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ ⟨4 * cid.x + t' % 4, hr⟩))) := by
    refine hld .fp32 _ htarget_eq ?_
    dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
      Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, e, cast_eq]
    exact Spec.Lowering.srcValue_extendedReal _
  -- Connect `Numerics.rd_2.body` (`initCell .w32 Numerics.t_30`) to `r0.addr`:
  have haddr_eq : r0.addr = Numerics.t_30 := symEq_eq (by decide)
  rw [haddr_eq] at ha_ev
  have hagree_t30 : Numerics.t_30.evalVal (envAt env 0 (t' : ℤ) kv) M₀ = Numerics.t_30.evalVal envR M₀ := by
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
      Numerics.t_30 (by decide)
  have ht30_e : exactVal (envAt env 0 (t' : ℤ) kv) M₀ Numerics.t_30 = some (.int a) := by
    rw [exactVal, readExp_of_noMathOps (by decide : noMathOps Numerics.t_30 = true), hagree_t30]
    change evalInt envR M₀ Numerics.t_30 = some a at ha_ev
    unfold evalInt at ha_ev
    cases h : Numerics.t_30.evalVal envR M₀ with
    | none => rw [h] at ha_ev; cases ha_ev
    | some v => rw [h] at ha_ev; cases v with | int z => cases ha_ev; rfl | num _ _ => cases ha_ev | pair _ _ => cases ha_ev
  change exactVal (envAt env 0 (t' : ℤ) kv) M₀ (.app1 (.initCell .w32) Numerics.t_30) = _
  rw [exactVal_initCell ht30_e ha0, hload_a]

private theorem eval_rd4_and_t32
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
    (htv : tv < 8)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀) :
    have hr : 4 * cid.x + tv / 2 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    ∃ v : Val ℝ, exactVal (envAt env 0 (tv : ℤ) kv) M₀ Numerics.t_32 = some v ∧
      FP.ofVal .fp32 v = some (toExt (rowLse i cf.hB cf.hH ⟨4 * cid.x + tv / 2, hr⟩ (tv % 2))) := by
  intro hr
  set envT := envAt env 0 (tv : ℤ) kv
  have htid_e : envT .tid = some (.int tv) := by simp [envT, envAt]
  have hiter_e : envT (.iter 0) = some (.int kv) := by simp [envT, envAt]
  have hv_e : ∀ v z, (if v == .tid then some (tv : ℤ) else none) = some z → envT v = some (.int z) := by
    intro v z hv'; split_ifs at hv' with hv; cases hv'; rw [beq_iff_eq.mp hv]; exact htid_e
  have hchk_rd4 : ((List.range 8).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_31 == some 0 &&
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_44 == some ((4 * (t0 % 2) + t0 / 2 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_46 == some ((t0 % 2 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_47 == some ((t0 / 2 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none)
        (.app2 (.pbin .or) Numerics.t_48 (.app2 (.pbin .and) (.app2 (.setp .eq { basic := .s, width := .w64 }) Numerics.t_44 (.var .tid)) Numerics.t_48)) == some 1) = true := by decide
  have hc4 := List.all_eq_true.mp hchk_rd4 tv (List.mem_range.mpr htv)
  simp only [Bool.and_eq_true] at hc4
  obtain ⟨⟨⟨⟨ht31_ev, ht44_ev⟩, ht46_ev⟩, ht47_ev⟩, ht48or_ev⟩ := hc4
  have ht31 := exactVal_of_evalPureIntOver (M₀ := M₀) hv_e (fun _ _ h => by cases h) (beq_iff_eq.mp ht31_ev)
  have ht44 := exactVal_of_evalPureIntOver (M₀ := M₀) hv_e (fun _ _ h => by cases h) (beq_iff_eq.mp ht44_ev)
  have ht46 := exactVal_of_evalPureIntOver (M₀ := M₀) hv_e (fun _ _ h => by cases h) (beq_iff_eq.mp ht46_ev)
  have ht47 := exactVal_of_evalPureIntOver (M₀ := M₀) hv_e (fun _ _ h => by cases h) (beq_iff_eq.mp ht47_ev)
  have ht48or := exactVal_of_evalPureIntOver (M₀ := M₀) hv_e (fun _ _ h => by cases h) (beq_iff_eq.mp ht48or_ev)
  have hcta := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envT) cf hcx (fun v hv _ hnt hni => by
    simp only [envT, envAt, hnt, hni 0, ↓reduceIte]
    rw [hbase v hv]
    simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
  have h444 : exactVal envT M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)) := by
    rw [exactVal_var]; simp only [envT, envAt, reduceCtorEq, ↓reduceIte]
    rw [hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_444]
  have ht32_step : exactVal envT M₀ Numerics.t_32 = exactVal envT M₀ Numerics.rd_4.body := by
    change exactVal envT M₀ (.app3 .selp Numerics.t_31 (.const 4286578688)
      (.app2 (.readOf 0 165 0) (.var .tid) (.var (.iter 0)))) = _
    rw [exactVal_selp_false ht31 (by decide)]
    exact exactVal_readOf (d := Numerics.rd_4) (tTerm := .var .tid) (kTerm := .var (.iter 0)) (tv := tv) (kv := kv) hruns
      ((EnvGlobalAgree.refl env).envAt 0 tv kv)
      (List.mem_of_getElem? (i := 4) rfl) (by rw [exactVal_var, htid_e]) (by rw [exactVal_var, hiter_e])
  rw [ht32_step]
  have ht53_eq : exactVal envT M₀ Numerics.rd_4.body = exactVal envT M₀ Numerics.t_51 :=
    exactVal_selp_true ht48or
  rw [ht53_eq]
  have hge_cond : exactVal envT M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) Numerics.t_46 (.var (.param 444 .w32))) =
      some (.int (if (tv % 2 : Nat) ≥ sz.Nsplit then 1 else 0)) := by
    have h := exactVal_setp_s32 (c := .ge) ht46 h444 (Nat.cast_nonneg _) (by omega)
      (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
    simp only [Cmp.eval, decide_eq_true_eq] at h
    have hiff : ((sz.Nsplit : ℤ) ≤ ((tv % 2 : Nat) : ℤ)) ↔ (tv % 2 ≥ sz.Nsplit) := by omega
    simpa only [hiff] using h
  by_cases hsp : tv % 2 < sz.Nsplit
  · have hge0 : exactVal envT M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) Numerics.t_46 (.var (.param 444 .w32))) = some (.int 0) := by
      simpa [show ¬ (tv % 2 ≥ sz.Nsplit) by omega] using hge_cond
    have ht47_64 : exactVal envT M₀ (.app1 (.cvt true .w32 true .w64 .w64) Numerics.t_47) = some (.int ((tv / 2 : Nat) : ℤ)) :=
      exactVal_cvt_s32_to_s64 ht47 (Nat.cast_nonneg _) (by omega)
    have hle0 : exactVal envT M₀ (.app2 (.setp .le { basic := .s, width := .w64 }) Numerics.t_28
        (.app1 (.cvt true .w32 true .w64 .w64) Numerics.t_47)) = some (.int 0) := by
      have h := exactVal_setp_s64 (c := .le) hcta.2.2.1 ht47_64 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
        (Nat.cast_nonneg _) (by omega)
      simp only [Cmp.eval, decide_eq_true_eq, show ¬ (((sz.Lq - 4 * cid.x : Nat) : ℤ) ≤ ((tv / 2 : Nat) : ℤ)) by omega, ↓reduceIte] at h
      exact h
    change ∃ v, exactVal envT M₀ (.app3 .selp _ (.const 4286578688) (.app3 .selp _ (.const 4286578688) Numerics.t_49)) = some v ∧ _
    rw [exactVal_selp_false hge0 (by decide), exactVal_selp_false hle0 (by decide)]
    have hrd2 := exactVal_readOf (d := Numerics.rd_2) (tTerm := Numerics.t_44) (kTerm := .var (.iter 0)) (tv := ((4 * (tv % 2) + tv / 2 : Nat) : ℤ)) (kv := kv)
      hruns ((EnvGlobalAgree.refl env).envAt 0 tv kv)
      (List.mem_of_getElem? (i := 2) rfl) ht44 (by rw [exactVal_var]; exact hiter_e)
    dsimp only [Numerics.rd_2] at hrd2
    change ∃ v, exactVal (envAt env 0 (tv : ℤ) kv) M₀ (.app2 (.readOf 0 139 0) Numerics.t_44 (.var (.iter 0))) = some v ∧ _
    rw [hrd2]
    have ht' : 4 * (tv % 2) + tv / 2 < 128 := by omega
    have hdiv : (4 * (tv % 2) + tv / 2) / 4 = tv % 2 := by omega
    have hmod : (4 * (tv % 2) + tv / 2) % 4 = tv / 2 := by omega
    have hev2 := eval_rd2_lseaccum (t' := 4 * (tv % 2) + tv / 2) (kv := kv) cf hsafe hL hM hspec hpre hcuts hcx hcy hcz
      ht' (by rw [hdiv]; exact hsp) hbase hruns
    dsimp only [Numerics.rd_2] at hev2
    rw [hev2]
    refine ⟨_, rfl, ?_⟩
    simp only [FP.ofVal, rowLse, hsp, ↓reduceDIte]
    refine congrArg (fun x => some (toExt x)) ?_
    exact congr (congrArg (fun a => i.softmax_lseaccum a ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩) (Fin.ext hdiv))
      (Fin.ext (by dsimp only; omega))
  · have hge1 : exactVal envT M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) Numerics.t_46 (.var (.param 444 .w32))) = some (.int 1) := by
      simpa [show tv % 2 ≥ sz.Nsplit by omega] using hge_cond
    change ∃ v, exactVal envT M₀ (.app3 .selp _ (.const 4286578688) _) = some v ∧ _
    rw [exactVal_selp_true hge1, exactVal_const]
    refine ⟨.int 4286578688, rfl, ?_⟩
    rw [FP.ofVal_fp32_neginf]
    simp [rowLse, hsp]

/-! ## 5. Exact LSE (`t_39`) & Softmax Scale (`t_40`, `rd_3`, `rd_0`) Evaluation -/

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

private theorem eval_t39_and_t40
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
    (htv : tv < 8)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀) :
    have hr : 4 * cid.x + tv / 2 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
    let r : Fin sz.Lq := ⟨4 * cid.x + tv / 2, hr⟩
    let keep : Finset (Fin sz.Nsplit) := Finset.univ.filter (fun j => i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r ≠ ⊥)
    let f (j : Fin sz.Nsplit) : WithBot ℝ := i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r
    (exactVal (envAt env 0 (tv : ℤ) kv) M₀ Numerics.t_39 =
      if keep.Nonempty then some (.num .fp32 ((Real.log (∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (f j))) : ℝ) : ExtReal ℝ))
      else some (.int 2139095040)) ∧
    (∀ hsp : tv % 2 < sz.Nsplit,
      exactVal (envAt env 0 (tv : ℤ) kv) M₀ Numerics.t_40 =
        some (.num .fp32 ((softmaxWeight i cf.hB cf.hH r ⟨tv % 2, hsp⟩ : ℝ) : ExtReal ℝ))) := by
  intro hr r keep f
  have hN2 : sz.Nsplit = 2 := by have := cf.hNsplit; omega
  -- Helper: evaluate `t_33` at any `u < 8` to `u ^^^ 1`, and evaluate `t_35` & `t_36` at any `u < 8` with `u / 2 = tv / 2`!
  have hchk_t33 : ((List.range 8).all fun u =>
      evalPureIntOver (fun v => if v == .tid then some (u : ℤ) else none) (fun _ => none) Numerics.t_33 == some (((u ^^^ 1 : Nat) : ℤ))) = true := by decide
  have hxor_lt : ∀ u : Nat, u < 8 → u ^^^ 1 < 8 ∧ (u ^^^ 1) / 2 = u / 2 ∧ (u ^^^ 1) % 2 = 1 - u % 2 := by
    intro u hu; revert u; decide
  have ht33_at : ∀ (u : Nat) (hu : u < 8), exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_33 = some (.int ((u ^^^ 1 : Nat) : ℤ)) := by
    intro u hu
    have hv_u : ∀ v z, (if v == .tid then some (u : ℤ) else none) = some z → (envAt env 0 (u : ℤ) kv) v = some (.int z) := by
      intro v z hv'; split_ifs at hv' with hv; cases hv'; rw [beq_iff_eq.mp hv]; simp [envAt]
    exact exactVal_of_evalPureIntOver (M₀ := M₀) hv_u (fun _ _ h => by cases h)
      (beq_iff_eq.mp (List.all_eq_true.mp hchk_t33 u (List.mem_range.mpr hu)))
  have henv_setTid : ∀ u u' : ℤ, envSetTid (envAt env 0 u kv) u' = envAt env 0 u' kv := by
    intro u u'; funext v; simp only [envSetTid, envAt]; split_ifs <;> rfl
  have hleaf : ∀ (u : Nat) (hu : u < 8), u / 2 = tv / 2 →
      ∃ v : Val ℝ, exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_32 = some v ∧
        FP.ofVal .fp32 v = some (toExt (rowLse i cf.hB cf.hH r (u % 2))) := by
    intro u hu hdiv
    obtain ⟨v, hv, hfp⟩ := eval_rd4_and_t32 cf hsafe hL hM hspec hpre hcuts hcx hcy hcz hu hbase hruns
    refine ⟨v, hv, ?_⟩
    simpa [r, hdiv] using hfp
  -- Evaluate `t_35` (`max`) for any `u < 8` with `u / 2 = tv / 2`:
  have ht35_at : ∀ (u : Nat) (hu : u < 8), u / 2 = tv / 2 →
      exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_35 =
        some (.num .fp32 (max (toExt (rowLse i cf.hB cf.hH r 0)) (toExt (rowLse i cf.hB cf.hH r 1)))) := by
    intro u hu hdiv
    obtain ⟨v0, hv0, hfp0⟩ := hleaf u hu hdiv
    obtain ⟨hux, hux_div, hux_mod⟩ := hxor_lt u hu
    obtain ⟨v1, hv1, hfp1⟩ := hleaf (u ^^^ 1) hux (by rw [hux_div, hdiv])
    have ht34 : exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_34 = some v1 := by
      change exactVal _ M₀ (substTid Numerics.t_33 Numerics.t_32) = _
      rw [exactVal_substTid_noMath (by decide) (by decide) (by decide) (ht33_at u hu), henv_setTid]
      exact hv1
    have hmax := exactVal_fbin_max_f32 (m := fMod) rfl hv0 ht34 hfp0 hfp1
    change exactVal _ M₀ (.app2 (.fbin .max fMod .f32) Numerics.t_32 Numerics.t_34) = _
    rw [hmax]
    congr 2
    rw [hux_mod]
    have hmod2 : u % 2 = 0 ∨ u % 2 = 1 := by omega
    rcases hmod2 with h0 | h1
    · simp [h0]
    · simp [h1, max_comm]
  have hrl0 : rowLse i cf.hB cf.hH r 0 = f ⟨0, by omega⟩ := by simp [rowLse, f, hN2]
  have hrl1 : rowLse i cf.hB cf.hH r 1 = f ⟨1, by omega⟩ := by simp [rowLse, f, hN2]
  have hf_ext : ∀ a : WithBot ℝ, (toExt a = ⊥) ↔ a = ⊥ := by
    intro a; cases a <;> simp [toExt_bot, toExt_coe]
  -- Split on `keep.Nonempty` (Case A: at least one finite split; Case B: all `-∞`):
  by_cases hne : keep.Nonempty
  · -- Case A: at least one split in `{0, 1}` is finite!
    have hfin_exists : (∃ x0 : ℝ, f ⟨0, by omega⟩ = x0) ∨ (∃ x1 : ℝ, f ⟨1, by omega⟩ = x1) := by
      obtain ⟨j, hj⟩ := hne
      simp only [keep, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj2 : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
        rcases j with ⟨jv, hjv⟩
        have hcases : jv = 0 ∨ jv = 1 := by omega
        rcases hcases with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hj2 with rfl | rfl
      · cases hf0 : f ⟨0, by omega⟩ with | bot => exact absurd hf0 hj | coe x0 => exact Or.inl ⟨x0, rfl⟩
      · cases hf1 : f ⟨1, by omega⟩ with | bot => exact absurd hf1 hj | coe x1 => exact Or.inr ⟨x1, rfl⟩
    have hm_ex : ∃ m : ℝ, max (toExt (rowLse i cf.hB cf.hH r 0)) (toExt (rowLse i cf.hB cf.hH r 1)) = (m : ExtReal ℝ) := by
      rw [hrl0, hrl1]
      cases hf0 : f ⟨0, by omega⟩ with
      | bot =>
        rcases hfin_exists with ⟨x0, hx0⟩ | ⟨x1, hx1⟩
        · rw [hf0] at hx0; cases hx0
        · rw [hx1]; exact ⟨x1, by simp [toExt_bot, toExt_coe]⟩
      | coe x0 =>
        cases hf1 : f ⟨1, by omega⟩ with
        | bot => exact ⟨x0, by simp [toExt_bot, toExt_coe]⟩
        | coe x1 => exact ⟨max x0 x1, by simp [toExt_coe, WithTop.coe_max, WithBot.coe_max]⟩
    obtain ⟨m, hm_eq⟩ := hm_ex
    have ht36_at : ∀ (u : Nat) (hu : u < 8), u / 2 = tv / 2 →
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_36 = some (.num .fp32 (m : ExtReal ℝ)) := by
      intro u hu hdiv
      have ht35 := ht35_at u hu hdiv
      rw [hm_eq] at ht35
      have hcmp := exactVal_fsetp_f32 .eq false ht35 (exactVal_const _ _ 4286578688) rfl FP.ofVal_fp32_neginf
      simp only [Cmp.eval, decide_eq_true_eq, show ((m : ℝ) : ExtReal ℝ) ≠ ⊥ by simp, ↓reduceIte] at hcmp
      change exactVal _ M₀ (.app3 .selp _ (.const 0) Numerics.t_35) = _
      rw [exactVal_selp_false hcmp (by decide), ht35]
    -- Helper for one shifted-exp term `ex2 (mul (sub leaf msafe) log2e)`:
    have hexp_leaf : ∀ (leafTerm msTerm : SymTerm) (vl : Val ℝ) (sIdx : Nat) (hs2 : sIdx < 2),
        exactVal (envAt env 0 (tv : ℤ) kv) M₀ leafTerm = some vl →
        FP.ofVal .fp32 vl = some (toExt (rowLse i cf.hB cf.hH r sIdx)) →
        exactVal (envAt env 0 (tv : ℤ) kv) M₀ msTerm = some (.num .fp32 (m : ExtReal ℝ)) →
        exactVal (envAt env 0 (tv : ℤ) kv) M₀
          (.app1 (.fun1 .ex2 exMod .f32) (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) leafTerm msTerm) (.const 1069066811))) =
          some (.num .fp32 ((if f ⟨sIdx, by have := cf.hNsplit; omega⟩ = ⊥ then (0 : ℝ) else Real.exp (WithBot.unbotD 0 (f ⟨sIdx, by have := cf.hNsplit; omega⟩) - m) : ℝ) : ExtReal ℝ)) := by
      intro leafTerm msTerm vl sIdx hs2 hvl hfpl hms
      have hrl_eq : rowLse i cf.hB cf.hH r sIdx = f ⟨sIdx, by have := cf.hNsplit; omega⟩ := by
        have hlt : sIdx < sz.Nsplit := by omega
        simp only [rowLse, f, hlt, ↓reduceDIte]
      rw [hrl_eq] at hfpl
      cases hfs : f ⟨sIdx, by have := cf.hNsplit; omega⟩ with
      | bot =>
        rw [hfs, toExt_bot] at hfpl
        have hsub := exactVal_fbin_sub_f32_ext (m := fMod) rfl hvl hms hfpl rfl (FP.sub_bot_coe m)
        have hex := exactVal_exp_f32_mulR_bot (m := exMod) (m' := fMod) hsub rfl
        simpa [hfs, fp32Log2e] using hex
      | coe x =>
        rw [hfs, toExt_coe] at hfpl
        have hsub := exactVal_fbin_sub_f32 (m := fMod) rfl hvl hms hfpl rfl
        have hex := exactVal_exp_f32_mulR (m := exMod) (m' := fMod) hsub rfl
        simpa [hfs, Spec.exp, fp32Log2e] using hex
    obtain ⟨v0, hv0, hfp0⟩ := hleaf tv htv rfl
    obtain ⟨htvx, htvx_div, htvx_mod⟩ := hxor_lt tv htv
    obtain ⟨v1, hv1, hfp1⟩ := hleaf (tv ^^^ 1) htvx htvx_div
    have ht34 : exactVal (envAt env 0 (tv : ℤ) kv) M₀ Numerics.t_34 = some v1 := by
      change exactVal _ M₀ (substTid Numerics.t_33 Numerics.t_32) = _
      rw [exactVal_substTid_noMath (by decide) (by decide) (by decide) (ht33_at tv htv), henv_setTid]
      exact hv1
    have ht36 := ht36_at tv htv rfl
    have ht37 : exactVal (envAt env 0 (tv : ℤ) kv) M₀ Numerics.t_37 = some (.num .fp32 (m : ExtReal ℝ)) := by
      change exactVal _ M₀ (substTid Numerics.t_33 Numerics.t_36) = _
      rw [exactVal_substTid_noMath (by decide) (by decide) (by decide) (ht33_at tv htv), henv_setTid]
      exact ht36_at (tv ^^^ 1) htvx htvx_div
    have he0 := hexp_leaf Numerics.t_32 Numerics.t_36 v0 (tv % 2) (by omega) hv0 hfp0 ht36
    have he1 := hexp_leaf Numerics.t_34 Numerics.t_37 v1 ((tv ^^^ 1) % 2) (by omega) ht34 (by simpa [htvx_mod] using hfp1) ht37
    have hsum_eq :
        (if f ⟨tv % 2, by have := cf.hNsplit; omega⟩ = ⊥ then (0 : ℝ) else Real.exp (WithBot.unbotD 0 (f ⟨tv % 2, by have := cf.hNsplit; omega⟩) - m)) +
        (if f ⟨(tv ^^^ 1) % 2, by have := cf.hNsplit; omega⟩ = ⊥ then (0 : ℝ) else Real.exp (WithBot.unbotD 0 (f ⟨(tv ^^^ 1) % 2, by have := cf.hNsplit; omega⟩) - m)) =
        ∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (f j) - m) := by
      rw [Finset.sum_filter]
      have hfin2 : (∑ j : Fin sz.Nsplit, if f j ≠ ⊥ then Real.exp (WithBot.unbotD 0 (f j) - m) else 0) =
          (if f ⟨0, by omega⟩ = ⊥ then 0 else Real.exp (WithBot.unbotD 0 (f ⟨0, by omega⟩) - m)) +
          (if f ⟨1, by omega⟩ = ⊥ then 0 else Real.exp (WithBot.unbotD 0 (f ⟨1, by omega⟩) - m)) := by
        have hu : (Finset.univ : Finset (Fin sz.Nsplit)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          rcases j with ⟨jv, hjv⟩; have hc : jv = 0 ∨ jv = 1 := by omega
          rcases hc with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        rw [hu, Finset.sum_pair (by intro h; injection h with h; omega)]
        have h0 : (if f ⟨0, by omega⟩ ≠ ⊥ then Real.exp (WithBot.unbotD 0 (f ⟨0, by omega⟩) - m) else 0) =
            if f ⟨0, by omega⟩ = ⊥ then 0 else Real.exp (WithBot.unbotD 0 (f ⟨0, by omega⟩) - m) := by
          by_cases h : f ⟨0, by omega⟩ = ⊥ <;> simp [h]
        have h1 : (if f ⟨1, by omega⟩ ≠ ⊥ then Real.exp (WithBot.unbotD 0 (f ⟨1, by omega⟩) - m) else 0) =
            if f ⟨1, by omega⟩ = ⊥ then 0 else Real.exp (WithBot.unbotD 0 (f ⟨1, by omega⟩) - m) := by
          by_cases h : f ⟨1, by omega⟩ = ⊥ <;> simp [h]
        rw [h0, h1]
      rw [hfin2]
      have hmod2 : tv % 2 = 0 ∨ tv % 2 = 1 := by omega
      rcases hmod2 with h0 | h1
      · have ha : (⟨tv % 2, by have := cf.hNsplit; omega⟩ : Fin sz.Nsplit) = ⟨0, by omega⟩ := Fin.ext h0
        have hb : (⟨(tv ^^^ 1) % 2, by have := cf.hNsplit; omega⟩ : Fin sz.Nsplit) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [ha, hb]
      · have ha : (⟨tv % 2, by have := cf.hNsplit; omega⟩ : Fin sz.Nsplit) = ⟨1, by omega⟩ := Fin.ext h1
        have hb : (⟨(tv ^^^ 1) % 2, by have := cf.hNsplit; omega⟩ : Fin sz.Nsplit) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [ha, hb, add_comm]
    have ht38 : exactVal (envAt env 0 (tv : ℤ) kv) M₀ Numerics.t_38 =
        some (.num .fp32 ((∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (f j) - m) : ℝ) : ExtReal ℝ)) := by
      change exactVal _ M₀ (.app2 (.fbin .add fMod .f32) _ _) = _
      have hadd := exactVal_fbin_add_f32 (m := fMod) rfl he0 he1 rfl rfl
      rw [hsum_eq] at hadd; exact hadd
    obtain ⟨hS_pos, hlog_eq, hscale_eq⟩ := logsumexp_shifted_eq f keep rfl hne m
    have ht39 : exactVal (envAt env 0 (tv : ℤ) kv) M₀ Numerics.t_39 =
        some (.num .fp32 ((Real.log (∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (f j))) : ℝ) : ExtReal ℝ)) := by
      have hcmp := exactVal_fsetp_f32 .eq true ht38 (exactVal_const _ _ 0) rfl FP.ofVal_fp32_int_zero
      have hne0 : (((∑ j ∈ keep, Real.exp (WithBot.unbotD 0 (f j) - m) : ℝ) : ExtReal ℝ)) ≠ ((0 : ℝ) : ExtReal ℝ) := by
        intro h; have := WithBot.coe_eq_coe.mp (WithTop.coe_eq_coe.mp h); linarith
      simp only [Cmp.eval, decide_eq_true_eq, hne0, ↓reduceIte] at hcmp
      change exactVal _ M₀ (.app3 .selp _ (.const 2139095040)
        (.app3 (.ffma fMod .f32) (.app1 (.fun1 .lg2 exMod .f32) Numerics.t_38) (.const 1060205080) Numerics.t_36)) = _
      rw [exactVal_selp_false hcmp (by decide)]
      have hffma := exactVal_ffma_lg2_ln2_f32 (m := fMod) (m' := exMod) rfl hS_pos ht38 rfl ht36 rfl
      simpa [Spec.log, fp32Ln2, hlog_eq] using hffma
    refine ⟨by simp [hne, ht39], fun hsp => ?_⟩
    have hrl_s : rowLse i cf.hB cf.hH r (tv % 2) = f ⟨tv % 2, hsp⟩ := by simp only [rowLse, f, hsp, ↓reduceDIte]
    rw [hrl_s] at hfp0
    change exactVal _ M₀ (.app1 (.fun1 .ex2 exMod .f32)
      (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) Numerics.t_32 Numerics.t_39) (.const 1069066811))) = _
    cases hfs : f ⟨tv % 2, hsp⟩ with
    | bot =>
      rw [hfs, toExt_bot] at hfp0
      have hsub := exactVal_fbin_sub_f32_ext (m := fMod) rfl hv0 ht39 hfp0 rfl (FP.sub_bot_coe _)
      have hex := exactVal_exp_f32_mulR_bot (m := exMod) (m' := fMod) hsub rfl
      simpa [softmaxWeight, f, hfs, fp32Log2e] using hex
    | coe x =>
      rw [hfs, toExt_coe] at hfp0
      have hsub := exactVal_fbin_sub_f32 (m := fMod) rfl hv0 ht39 hfp0 rfl
      have hex := exactVal_exp_f32_mulR (m := exMod) (m' := fMod) hsub rfl
      have hsc := hscale_eq ⟨tv % 2, hsp⟩ (by rw [hfs]; simp)
      rw [hfs, hlog_eq] at hsc
      simp only [WithBot.unbotD_coe] at hsc
      simpa [softmaxWeight, f, hfs, Spec.exp, fp32Log2e, hsc] using hex
  · -- Case B: all splits in row `r` are `-∞`!
    have hall_bot : ∀ j : Fin sz.Nsplit, f j = ⊥ := by
      intro j; by_contra hne_j
      exact hne ⟨j, by simp [keep, f, hne_j]⟩
    have hmax_bot : max (toExt (rowLse i cf.hB cf.hH r 0)) (toExt (rowLse i cf.hB cf.hH r 1)) = ⊥ := by
      rw [hrl0, hrl1, hall_bot ⟨0, by omega⟩, hall_bot ⟨1, by omega⟩]; simp [toExt_bot]
    have ht36_at : ∀ (u : Nat) (hu : u < 8), u / 2 = tv / 2 →
        exactVal (envAt env 0 (u : ℤ) kv) M₀ Numerics.t_36 = some (.int 0) := by
      intro u hu hdiv
      have ht35 := ht35_at u hu hdiv
      rw [hmax_bot] at ht35
      have hcmp := exactVal_fsetp_f32 .eq false ht35 (exactVal_const _ _ 4286578688) rfl FP.ofVal_fp32_neginf
      simp only [Cmp.eval, decide_eq_true_eq, ↓reduceIte] at hcmp
      change exactVal _ M₀ (.app3 .selp _ (.const 0) Numerics.t_35) = _
      rw [exactVal_selp_true hcmp, exactVal_const]
    obtain ⟨v0, hv0, hfp0⟩ := hleaf tv htv rfl
    obtain ⟨htvx, htvx_div, htvx_mod⟩ := hxor_lt tv htv
    obtain ⟨v1, hv1, hfp1⟩ := hleaf (tv ^^^ 1) htvx htvx_div
    have hbot0 : FP.ofVal .fp32 v0 = some (⊥ : ExtReal ℝ) := by
      have : rowLse i cf.hB cf.hH r (tv % 2) = ⊥ := by
        have hlt : tv % 2 < sz.Nsplit := by omega
        simp only [rowLse, hlt, ↓reduceDIte]; exact hall_bot ⟨tv % 2, hlt⟩
      simpa [this, toExt_bot] using hfp0
    have hbot1 : FP.ofVal .fp32 v1 = some (⊥ : ExtReal ℝ) := by
      have : rowLse i cf.hB cf.hH r ((tv ^^^ 1) % 2) = ⊥ := by
        have hlt : (tv ^^^ 1) % 2 < sz.Nsplit := by omega
        simp only [rowLse, hlt, ↓reduceDIte]; exact hall_bot ⟨(tv ^^^ 1) % 2, hlt⟩
      simpa only [this, toExt_bot] using hfp1
    have ht34 : exactVal (envAt env 0 (tv : ℤ) kv) M₀ Numerics.t_34 = some v1 := by
      change exactVal _ M₀ (substTid Numerics.t_33 Numerics.t_32) = _
      rw [exactVal_substTid_noMath (by decide) (by decide) (by decide) (ht33_at tv htv), henv_setTid]
      exact hv1
    have ht36 := ht36_at tv htv rfl
    have ht37 : exactVal (envAt env 0 (tv : ℤ) kv) M₀ Numerics.t_37 = some (.int 0) := by
      change exactVal _ M₀ (substTid Numerics.t_33 Numerics.t_36) = _
      rw [exactVal_substTid_noMath (by decide) (by decide) (by decide) (ht33_at tv htv), henv_setTid]
      exact ht36_at (tv ^^^ 1) htvx htvx_div
    have he0 : exactVal (envAt env 0 (tv : ℤ) kv) M₀
        (.app1 (.fun1 .ex2 exMod .f32) (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) Numerics.t_32 Numerics.t_36) (.const 1069066811))) =
        some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) := by
      simpa [fp32Log2e] using exactVal_exp_f32_mulR_bot (m := exMod) (m' := fMod)
        (exactVal_fbin_sub_f32_ext (m := fMod) rfl hv0 ht36 hbot0 FP.ofVal_fp32_int_zero (FP.sub_bot_coe 0)) rfl
    have he1 : exactVal (envAt env 0 (tv : ℤ) kv) M₀
        (.app1 (.fun1 .ex2 exMod .f32) (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) Numerics.t_34 Numerics.t_37) (.const 1069066811))) =
        some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) := by
      simpa [fp32Log2e] using exactVal_exp_f32_mulR_bot (m := exMod) (m' := fMod)
        (exactVal_fbin_sub_f32_ext (m := fMod) rfl ht34 ht37 hbot1 FP.ofVal_fp32_int_zero (FP.sub_bot_coe 0)) rfl
    have ht38 : exactVal (envAt env 0 (tv : ℤ) kv) M₀ Numerics.t_38 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) := by
      change exactVal _ M₀ (.app2 (.fbin .add fMod .f32) _ _) = _
      have hadd := exactVal_fbin_add_f32 (m := fMod) rfl he0 he1 rfl rfl
      simpa only [add_zero] using hadd
    have ht39 : exactVal (envAt env 0 (tv : ℤ) kv) M₀ Numerics.t_39 = some (.int 2139095040) := by
      have hcmp := exactVal_fsetp_f32 .eq true ht38 (exactVal_const _ _ 0) rfl FP.ofVal_fp32_int_zero
      simp only [Cmp.eval, decide_eq_true_eq, ↓reduceIte] at hcmp
      change exactVal _ M₀ (.app3 .selp _ (.const 2139095040) _) = _
      rw [exactVal_selp_true hcmp, exactVal_const]
    refine ⟨by simp [hne, ht39], fun hsp => ?_⟩
    change exactVal _ M₀ (.app1 (.fun1 .ex2 exMod .f32)
      (.app2 (.fbin .mul fMod .f32) (.app2 (.fbin .sub fMod .f32) Numerics.t_32 Numerics.t_39) (.const 1069066811))) = _
    have hsub := exactVal_fbin_sub_f32_ext (m := fMod) rfl hv0 ht39 hbot0 FP.ofVal_fp32_posinf FP.sub_bot_top
    have hex := exactVal_exp_f32_mulR_bot (m := exMod) (m' := fMod) hsub rfl
    have hfb : f ⟨tv % 2, hsp⟩ = ⊥ := hall_bot ⟨tv % 2, hsp⟩
    simpa [softmaxWeight, f, hfb, fp32Log2e] using hex

set_option maxHeartbeats 2000000 in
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
    exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ Numerics.t_54 =
      some (.num .fp32 ((softmaxWeight i cf.hB cf.hH ⟨4 * cid.x + t / 32, hr⟩ ⟨k, hk⟩ : ℝ) : ExtReal ℝ)) := by
  intro hr
  set envK := envAt env 0 (t : ℤ) (k : ℤ)
  have hN2 : sz.Nsplit = 2 := by have := cf.hNsplit; omega
  have hk2 : k < 2 := by omega
  have hrd0 := exactVal_readOf (d := Numerics.rd_0) (tTerm := .var .tid) (kTerm := .var (.iter 0)) (tv := (t : ℤ)) (kv := (k : ℤ))
    hruns ((EnvGlobalAgree.refl env).envAt 0 t k)
    (List.mem_of_getElem? (i := 0) rfl)
    (by rw [exactVal_var]; simp [envK, envAt])
    (by rw [exactVal_var]; simp [envK, envAt])
  dsimp only [Numerics.rd_0] at hrd0
  change exactVal envK M₀ (.app2 (.readOf 0 428 0) (.var .tid) (.var (.iter 0))) = _
  rw [hrd0]
  -- DAG-stepped pure-int evaluation (only 4 × 2 = 8 `(w, k)` cases, ZERO exponential tree blowup!):
  have hv_k : ∀ v z, (if v == .tid then some (t : ℤ) else if v == .iter 0 then some (k : ℤ) else none) = some z →
      envK v = some (.int z) := by
    intro v z hv'
    split_ifs at hv' with h1 h2
    · cases hv'; rw [beq_iff_eq.mp h1]; simp [envK, envAt]
    · cases hv'; rw [beq_iff_eq.mp h2]; simp [envK, envAt]
  have hchk_t2 : ((List.range 128).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_2 == some ((t0 / 32 : Nat) : ℤ)) = true := by decide
  have ht2 := exactVal_of_evalPureIntOver (env := envK) (M₀ := M₀)
    (fun v z hv' => by split_ifs at hv' with h1; cases hv'; rw [beq_iff_eq.mp h1]; simp [envK, envAt])
    (fun _ _ h => by cases h)
    (beq_iff_eq.mp (List.all_eq_true.mp hchk_t2 t (List.mem_range.mpr ht)))
  have hw_lt : t / 32 < 4 := by omega
  let ovW (w0 : Nat) (x : SymTerm) : Option ℤ := if symEq x Numerics.t_2 then some (w0 : ℤ) else none
  let vk (k0 : Nat) (v : Var) : Option ℤ := if v == .iter 0 then some (k0 : ℤ) else none
  have hchk_step1 : ((List.range 4).all fun w0 => (List.range 2).all fun k0 =>
      evalPureIntOver (vk k0) (ovW w0) Numerics.t_3 == some ((4 * w0 + 20 * k0 : Nat) : ℤ)) = true := by decide
  have hovW_ok : ∀ x z, ovW (t / 32) x = some z → exactVal envK M₀ x = some (.int z) := by
    intro x z hx; dsimp only [ovW] at hx; split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact ht2
  have hvk_ok : ∀ v z, vk k v = some z → envK v = some (.int z) := by
    intro v z hv'; dsimp only [vk] at hv'; split_ifs at hv' with h1; cases hv'; rw [beq_iff_eq.mp h1]; simp [envK, envAt]
  have ht3 := exactVal_of_evalPureIntOver (M₀ := M₀) hvk_ok hovW_ok
    (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk_step1 (t / 32) (List.mem_range.mpr hw_lt)) k (List.mem_range.mpr hk2)))
  let ov3 (w0 k0 : Nat) (x : SymTerm) : Option ℤ := if symEq x Numerics.t_3 then some ((4 * w0 + 20 * k0 : Nat) : ℤ) else none
  have hov3_ok : ∀ x z, ov3 (t / 32) k x = some z → exactVal envK M₀ x = some (.int z) := by
    intro x z hx; dsimp only [ov3] at hx; split_ifs at hx with hm; cases hx; rw [symEq_eq hm]; exact ht3
  have hchk_step2 : ((List.range 4).all fun w0 => (List.range 2).all fun k0 =>
      evalPureIntOver (fun _ => none) (ov3 w0 k0) Numerics.t_7 == some ((w0 + 4 * k0 : Nat) : ℤ) &&
      evalPureIntOver (fun _ => none) (ov3 w0 k0) Numerics.t_12 == some ((2 * w0 + k0 : Nat) : ℤ)) = true := by decide
  have hc2 := List.all_eq_true.mp (List.all_eq_true.mp hchk_step2 (t / 32) (List.mem_range.mpr hw_lt)) k (List.mem_range.mpr hk2)
  simp only [Bool.and_eq_true] at hc2
  have ht7 := exactVal_of_evalPureIntOver (M₀ := M₀) (fun _ _ h => by cases h) hov3_ok (beq_iff_eq.mp hc2.1)
  have ht12 := exactVal_of_evalPureIntOver (M₀ := M₀) (fun _ _ h => by cases h) hov3_ok (beq_iff_eq.mp hc2.2)
  let ov712 (w0 k0 : Nat) (x : SymTerm) : Option ℤ :=
    if symEq x Numerics.t_3 then some ((4 * w0 + 20 * k0 : Nat) : ℤ)
    else if symEq x Numerics.t_7 then some ((w0 + 4 * k0 : Nat) : ℤ)
    else if symEq x Numerics.t_12 then some ((2 * w0 + k0 : Nat) : ℤ)
    else none
  have hov712_ok : ∀ x z, ov712 (t / 32) k x = some z → exactVal envK M₀ x = some (.int z) := by
    intro x z hx; dsimp only [ov712] at hx
    split_ifs at hx with h1 h2 h3
    · cases hx; rw [symEq_eq h1]; exact ht3
    · cases hx; rw [symEq_eq h2]; exact ht7
    · cases hx; rw [symEq_eq h3]; exact ht12
  have hchk_step3 : ((List.range 4).all fun w0 => (List.range 2).all fun k0 =>
      evalPureIntOver (fun _ => none) (ov712 w0 k0) Numerics.t_9 == some 1 &&
      evalPureIntOver (fun _ => none) (ov712 w0 k0) Numerics.t_14 == some (k0 : ℤ)) = true := by decide
  have hc3 := List.all_eq_true.mp (List.all_eq_true.mp hchk_step3 (t / 32) (List.mem_range.mpr hw_lt)) k (List.mem_range.mpr hk2)
  simp only [Bool.and_eq_true] at hc3
  have ht9 := exactVal_of_evalPureIntOver (M₀ := M₀) (fun _ _ h => by cases h) hov712_ok (beq_iff_eq.mp hc3.1)
  have ht14 := exactVal_of_evalPureIntOver (M₀ := M₀) (fun _ _ h => by cases h) hov712_ok (beq_iff_eq.mp hc3.2)
  have h444 : exactVal envK M₀ (.var (.param 444 .w32)) = some (.int (sz.Nsplit : ℤ)) := by
    rw [exactVal_var]; simp only [envK, envAt, reduceCtorEq, ↓reduceIte]
    rw [hbase _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_444]
  have hge0 : exactVal envK M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) Numerics.t_14 (.var (.param 444 .w32))) = some (.int 0) := by
    have h := exactVal_setp_s32 (c := .ge) ht14 h444 (Nat.cast_nonneg _) (by omega)
      (Nat.cast_nonneg _) (by have := cf.hNsplit; omega)
    simp only [Cmp.eval, decide_eq_true_eq, show ¬ ((sz.Nsplit : ℤ) ≤ (k : ℤ)) by omega, ↓reduceIte] at h
    exact h
  let ov15 (w0 k0 : Nat) (x : SymTerm) : Option ℤ :=
    if symEq x (.app2 (.setp .ge { basic := .s, width := .w32 }) Numerics.t_14 (.var (.param 444 .w32))) then some 0
    else if symEq x Numerics.t_14 then some (k0 : ℤ)
    else ov712 w0 k0 x
  have hov15_ok : ∀ x z, ov15 (t / 32) k x = some z → exactVal envK M₀ x = some (.int z) := by
    intro x z hx; dsimp only [ov15] at hx
    split_ifs at hx with h1 h2
    · cases hx; rw [symEq_eq h1]; exact hge0
    · cases hx; rw [symEq_eq h2]; exact ht14
    · exact hov712_ok x z hx
  have hchk_t15 : ((List.range 4).all fun w0 => (List.range 2).all fun k0 =>
      evalPureIntOver (fun _ => none) (ov15 w0 k0) Numerics.t_15 == some 1) = true := by decide
  have ht15 := exactVal_of_evalPureIntOver (M₀ := M₀) (fun _ _ h => by cases h) hov15_ok
    (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk_t15 (t / 32) (List.mem_range.mpr hw_lt)) k (List.mem_range.mpr hk2)))
  have htid_ex : exactVal envK M₀ (.var .tid) = some (.int (t : ℤ)) := by rw [exactVal_var]; simp [envK, envAt]
  have heq_t7 : exactVal envK M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) Numerics.t_7 (.var .tid)) =
      some (.int (if (t / 32 + 4 * k : Nat) = t then 1 else 0)) := by
    have h := exactVal_setp_s64 (c := .eq) ht7 htid_ex (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega)
    simp only [Cmp.eval, decide_eq_true_eq] at h
    have hiff : (((t / 32 + 4 * k : Nat) : ℤ) = (t : ℤ)) ↔ ((t / 32 + 4 * k : Nat) = t) := by omega
    simpa only [hiff] using h
  have heq_t12 : exactVal envK M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) Numerics.t_12 (.var .tid)) =
      some (.int (if (2 * (t / 32) + k : Nat) = t then 1 else 0)) := by
    have h := exactVal_setp_s64 (c := .eq) ht12 htid_ex (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega)
    simp only [Cmp.eval, decide_eq_true_eq] at h
    have hiff : (((2 * (t / 32) + k : Nat) : ℤ) = (t : ℤ)) ↔ ((2 * (t / 32) + k : Nat) = t) := by omega
    simpa only [hiff] using h
  have heq_712 : exactVal envK M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) Numerics.t_7 Numerics.t_12) =
      some (.int (if (t / 32 + 4 * k : Nat) = 2 * (t / 32) + k then 1 else 0)) := by
    have h := exactVal_setp_s64 (c := .eq) ht7 ht12 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega)
    simp only [Cmp.eval, decide_eq_true_eq] at h
    have hiff : (((t / 32 + 4 * k : Nat) : ℤ) = ((2 * (t / 32) + k : Nat) : ℤ)) ↔ ((t / 32 + 4 * k : Nat) = 2 * (t / 32) + k) := by omega
    simpa only [hiff] using h
  have ht10 : exactVal envK M₀ Numerics.t_10 = some (.int (if (t / 32 + 4 * k : Nat) = t then 1 else 0)) := by
    exact exactVal_app2_int rfl heq_t7 ht9 (by split_ifs <;> decide)
  have ht11 : exactVal envK M₀ Numerics.t_11 = some (.int 1) := by
    exact exactVal_app2_int rfl ht9 ht10 (by split_ifs <;> decide)
  have ht16 : exactVal envK M₀ Numerics.t_16 = some (.int (if (2 * (t / 32) + k : Nat) = t then 1 else 0)) := by
    exact exactVal_app2_int rfl heq_t12 ht15 (by split_ifs <;> decide)
  have ht17 : exactVal envK M₀ Numerics.t_17 = some (.int 1) := by
    exact exactVal_app2_int rfl ht15 ht16 (by split_ifs <;> decide)
  have ht18 : exactVal envK M₀ Numerics.t_18 = some (.int 0) :=
    exactVal_app2_int rfl ht11 (exactVal_app1_int rfl ht17 rfl) rfl
  have ht19 : exactVal envK M₀ Numerics.t_19 = some (.int 1) := by
    have h16n15 : exactVal envK M₀ (.app2 (.pbin .and) Numerics.t_16 (.app1 .pnot Numerics.t_15)) = some (.int 0) :=
      exactVal_app2_int rfl ht16 (exactVal_app1_int rfl ht15 rfl) (by split_ifs <;> decide)
    exact exactVal_app2_int rfl h16n15 ht15 rfl
  have ht20 : exactVal envK M₀ Numerics.t_20 = some (.int 1) := by
    have h10n9 : exactVal envK M₀ (.app2 (.pbin .and) Numerics.t_10 (.app1 .pnot Numerics.t_9)) = some (.int 0) :=
      exactVal_app2_int rfl ht10 (exactVal_app1_int rfl ht9 rfl) (by split_ifs <;> decide)
    have h_a : exactVal envK M₀ (.app2 (.pbin .and) (.app2 (.pbin .and) Numerics.t_10 (.app1 .pnot Numerics.t_9)) Numerics.t_19) = some (.int 0) :=
      exactVal_app2_int rfl h10n9 ht19 rfl
    have h_b : exactVal envK M₀ (.app2 (.pbin .and) Numerics.t_9 Numerics.t_19) = some (.int 1) :=
      exactVal_app2_int rfl ht9 ht19 rfl
    have h_ab : exactVal envK M₀ _ = some (.int 1) := exactVal_app2_int (f := .pbin .or) rfl h_a h_b rfl
    have h_abc : exactVal envK M₀ _ = some (.int 1) := exactVal_app2_int (f := .pbin .or) rfl h_ab heq_712 (by split_ifs <;> decide)
    have h_inner : exactVal envK M₀ _ = some (.int 1) := exactVal_app2_int (f := .pbin .or) rfl (exactVal_app1_int (f := .pnot) rfl ht11 rfl) h_abc rfl
    exact exactVal_app2_int rfl ht17 h_inner rfl
  change exactVal envK M₀ (.app3 .selp Numerics.t_18 _ (.app3 .selp Numerics.t_20 Numerics.t_21 _)) = _
  rw [exactVal_selp_false ht18 (by decide), exactVal_selp_true ht20]
  have hrd3 := exactVal_readOf (d := Numerics.rd_3) (tTerm := Numerics.t_12) (kTerm := .var (.iter 0)) (tv := ((2 * (t / 32) + k : Nat) : ℤ)) (kv := (k : ℤ))
    hruns ((EnvGlobalAgree.refl env).envAt 0 t k)
    (List.mem_of_getElem? (i := 3) rfl) ht12 (by rw [exactVal_var]; simp [envK, envAt])
  dsimp only [Numerics.rd_3] at hrd3
  change exactVal envK M₀ (.app2 (.readOf 0 380 0) Numerics.t_12 (.var (.iter 0))) = _
  rw [hrd3]
  have htv_lt : 2 * (t / 32) + k < 8 := by omega
  have hdiv : (2 * (t / 32) + k) / 2 = t / 32 := by omega
  have hmod : (2 * (t / 32) + k) % 2 = k := by omega
  have hev3 := (eval_t39_and_t40 (tv := 2 * (t / 32) + k) (kv := k) cf hsafe hL hM hspec hpre hcuts hcx hcy hcz htv_lt hbase hruns).2 (by omega)
  change exactVal _ M₀ Numerics.t_40 = _
  rw [hev3]
  refine congrArg (fun x : ℝ => some (Val.num .fp32 (x : ExtReal ℝ))) ?_
  congr 1
  · exact Fin.ext (by dsimp only; omega)
  · exact Fin.ext hmod

/-! ## 6. Exact Global `oaccum` Reads (`t_59`, `t_66`), FMA Folds (`fold_0..fold_3`), & `output.o` Writes (`w_2`, `w_3`) -/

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
    exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ (if hiPair then Numerics.t_66 else Numerics.t_59) =
      some (.pair
        (.num .fp32 (i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ ⟨4 * cid.x + t / 32, hr⟩ ⟨4 * (t % 32) + (if hiPair then 2 else 0), hc0⟩ : ExtReal ℝ))
        (.num .fp32 (i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ ⟨4 * cid.x + t / 32, hr⟩ ⟨4 * (t % 32) + (if hiPair then 2 else 0) + 1, hc1⟩ : ExtReal ℝ))) := by
  intro hr hc0 hc1
  have hgrid : InGrid L Structural.summary.ntid cid t := by
    refine ⟨hcx, hcy, hcz, ?_⟩; simpa [show Structural.summary.ntid = 128 from rfl] using ht
  set rIdx : Nat := if hiPair then 2 else 1
  have hr_lt : rIdx < Structural.summary.reads.length := by cases hiPair <;> decide
  set rEv := Structural.summary.reads[rIdx]'hr_lt
  have hread := Structural.read_events_land_under_safe L M₀ sz s i cuts hsafe hL hM hspec.2.2.1 hpre hcuts
    rEv (List.mem_of_getElem? (List.getElem?_eq_getElem hr_lt))
  set envR := cutIterEnv cuts L cid t rEv.loop k
  have hr_loop : ∃ tr th, rEv.loop = some { depth := 0, trips := tr, tripsHold := th, site := 419, entry := .app1 .pnot Numerics.t_74 } ∧
      tr = Numerics.t_62 := by
    cases hiPair <;> exact ⟨_, _, rfl, symEq_eq (by decide)⟩
  obtain ⟨tr, th, hloop_eq, htr_eq⟩ := hr_loop
  have hcta_th := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := cutThreadEnv cuts L cid t) cf hcx (fun _ _ _ _ _ => rfl)
  have hiter_ok : LoopSummary.InIteration rEv.loop (cutThreadEnv cuts L cid t) M₀ k := by
    rw [hloop_eq]
    refine ⟨(sz.Nsplit : ℤ), ?_, by omega⟩
    dsimp only; rw [htr_eq]
    exact evalInt_of_exactVal_noMath (by decide : noMathOps Numerics.t_62 = true) hcta_th.2.2.2.2.2.1
  have htid_r : envR .tid = some (.int t) := by
    simp [envR, cutIterEnv, hloop_eq, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hiter_r : envR (.iter 0) = some (.int k) := by
    simp [envR, cutIterEnv, hloop_eq, LoopSummary.envAt]
  have hcta_r := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envR) cf hcx (fun v _ _ hnt hni => by
    simp [envR, cutIterEnv, hloop_eq, LoopSummary.envAt, hni 0])
  have hv_r : ∀ v z, (if v == .tid then some (t : ℤ) else none) = some z → envR v = some (.int z) := by
    intro v z hv'; split_ifs at hv' with hv; cases hv'; rw [beq_iff_eq.mp hv]; exact htid_r
  have hchk_t2 : ((List.range 128).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_2 == some ((t0 / 32 : Nat) : ℤ)) = true := by decide
  have ht2_r := exactVal_of_evalPureIntOver (M₀ := M₀) hv_r (fun _ _ h => by cases h)
    (beq_iff_eq.mp (List.all_eq_true.mp hchk_t2 t (List.mem_range.mpr ht)))
  have ht57_r : exactVal envR M₀ Numerics.t_57 = some (.int 0) := by
    have hsub : exactVal envR M₀ (.app2 (.ibin .sub { basic := .s, width := .w32 }) Numerics.t_55 Numerics.t_56) =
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
  have hgd_eq : rEv.guard = .app2 (.pbin .and) (.app1 .pnot Numerics.t_74) (.app1 .pnot Numerics.t_57) := by
    cases hiPair
    · exact symEq_eq (by decide : symEq (Structural.summary.reads[1]'(by decide)).guard (.app2 (.pbin .and) (.app1 .pnot Numerics.t_74) (.app1 .pnot Numerics.t_57)) = true)
    · exact symEq_eq (by decide : symEq (Structural.summary.reads[2]'(by decide)).guard (.app2 (.pbin .and) (.app1 .pnot Numerics.t_74) (.app1 .pnot Numerics.t_57)) = true)
  have hguard : HoldsIn envR M₀ rEv.guard := by
    rw [hgd_eq]
    have hg_ex : exactVal envR M₀ (.app2 (.pbin .and) (.app1 .pnot Numerics.t_74) (.app1 .pnot Numerics.t_57)) = some (.int 1) :=
      exactVal_app2_int rfl
        (exactVal_app1_int rfl hcta_r.2.2.2.2.2.2.2 rfl) (exactVal_app1_int rfl ht57_r rfl) rfl
    rwa [exactVal, readExp_of_noMathOps (by decide)] at hg_ex
  have hlay : ((memSpec (𝕜 := ℝ)).spec sz).Layout = some _ := rfl
  have hmem_sz : ViewsInMemory ((memSpec (𝕜 := ℝ)).spec sz) params binding L M₀ := (hspec.2.2.2.2.2 sz s i hpre).1
  have hlift2 : ∃ el, rEv.lift = .elems el 2 := by cases hiPair <;> exact ⟨_, rfl⟩
  obtain ⟨el, hrl⟩ := hlift2
  have hr_bytes : Width.w64.bytes = rEv.bytes := by
    cases hiPair
    · exact (by decide : Width.w64.bytes = (Structural.summary.reads[1]'(by decide)).bytes)
    · exact (by decide : Width.w64.bytes = (Structural.summary.reads[2]'(by decide)).bytes)
  obtain ⟨view, hview, f_layout, hfl, idx, hidx, a, ha_ev, ha0, halt, hpair⟩ :=
    load_span2_of_readEventLands (r := rEv) (elem := el) (rW := .w64) (iter := k) hrl hr_bytes
      Structural.view_forms hcells hmem_sz hpre hread hgrid hiter_ok hguard hlay
  -- Evaluate `el.indicesAt envR M₀ = [k, 0, 0, 4*cid.x + t/32, 4*(t%32) + off]`:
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
        let t107 : SymTerm := .app2 (.shr { basic := .s, width := .w32 }) (.var .tid) (.const 31)
        let t108 : SymTerm := .app2 (.ibin .add { basic := .s, width := .w32 }) (.var .tid) (.app2 (.shr { basic := .u, width := .w32 }) t107 (.const 27))
        let t114 : SymTerm := .app2 (.ibin .and { basic := .b, width := .w32 }) t108 (.const 1073741792)
        let t119 : SymTerm := .app2 (.ibin .div { basic := .s, width := .w32 }) (.var .tid) (.const 32)
        let t123 : SymTerm := .app1 (.cvt true .w32 false .w64 .w64) t119
        let t125 : SymTerm := .app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.var .tid)) (.const 4)
        let t126 : SymTerm := .app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) t114) (.const 4)
        let t148 : SymTerm := .app2 (.ibin .mulLo { basic := .s, width := .w64 }) t123 (.const 128)
        evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t148 == some ((128 * (t0 / 32) : Nat) : ℤ) &&
        evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t125 == some ((4 * t0 : Nat) : ℤ) &&
        evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t126 == some ((128 * (t0 / 32) : Nat) : ℤ)) = true := by decide
    have hco := List.all_eq_true.mp hchk_o t (List.mem_range.mpr ht)
    simp only [Bool.and_eq_true] at hco
    have ht148 := exactVal_of_evalPureIntOver (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp hco.1.1)
    have ht125 := exactVal_of_evalPureIntOver (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp hco.1.2)
    have ht126 := exactVal_of_evalPureIntOver (M₀ := M₀) hv_r (fun _ _ h => by cases h) (beq_iff_eq.mp hco.2)
    cases hiPair with
    | false =>
      injection hrl with he; subst he
      have ha1 := exactVal_ibin_s64 (op := .add) h512 ht148 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega)
        (r := ((512 * cid.x + 128 * (t / 32) : Nat) : ℤ)) (by
          simp only [IBin.eval, Option.map_some, Option.some.injEq]
          rw [show ((512 * cid.x : Nat) : ℤ) + ((128 * (t / 32) : Nat) : ℤ) = ((512 * cid.x + 128 * (t / 32) : Nat) : ℤ) by push_cast; ring,
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
      have ha2 := exactVal_ibin_s64 (op := .add) ha1 ht125 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega)
        (r := ((512 * cid.x + 128 * (t / 32) + 4 * t : Nat) : ℤ)) (by
          simp only [IBin.eval, Option.map_some, Option.some.injEq]
          rw [show ((512 * cid.x + 128 * (t / 32) : Nat) : ℤ) + ((4 * t : Nat) : ℤ) = ((512 * cid.x + 128 * (t / 32) + 4 * t : Nat) : ℤ) by push_cast; ring,
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
      have hfl_ex := exactVal_ibin_s64 (op := .sub) ha2 ht126 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega)
        (r := ((128 * (4 * cid.x + t / 32) + 4 * (t % 32) : Nat) : ℤ)) (by
          simp only [IBin.eval, Option.map_some, Option.some.injEq]
          have heq : ((512 * cid.x + 128 * (t / 32) + 4 * t : Nat) : ℤ) - ((128 * (t / 32) : Nat) : ℤ) =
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
      have ha1 := exactVal_ibin_s64 (op := .add) ha0' ht148 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega)
        (r := ((2 + 512 * cid.x + 128 * (t / 32) : Nat) : ℤ)) (by
          simp only [IBin.eval, Option.map_some, Option.some.injEq]
          rw [show ((2 + 512 * cid.x : Nat) : ℤ) + ((128 * (t / 32) : Nat) : ℤ) = ((2 + 512 * cid.x + 128 * (t / 32) : Nat) : ℤ) by push_cast; ring,
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
      have ha2 := exactVal_ibin_s64 (op := .add) ha1 ht125 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega)
        (r := ((2 + 512 * cid.x + 128 * (t / 32) + 4 * t : Nat) : ℤ)) (by
          simp only [IBin.eval, Option.map_some, Option.some.injEq]
          rw [show ((2 + 512 * cid.x + 128 * (t / 32) : Nat) : ℤ) + ((4 * t : Nat) : ℤ) = ((2 + 512 * cid.x + 128 * (t / 32) + 4 * t : Nat) : ℤ) by push_cast; ring,
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
      have hfl_ex := exactVal_ibin_s64 (op := .sub) ha2 ht126 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (Nat.cast_nonneg _) (by omega)
        (r := ((128 * (4 * cid.x + t / 32) + (4 * (t % 32) + 2) : Nat) : ℤ)) (by
          simp only [IBin.eval, Option.map_some, Option.some.injEq]
          have heq : ((2 + 512 * cid.x + 128 * (t / 32) + 4 * t : Nat) : ℤ) - ((128 * (t / 32) : Nat) : ℤ) =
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
  -- Certify `f0 = .fp32 ∧ f1 = .fp32` directly from `params.oaccum_ptr` (`target = .float .fp32`):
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
  -- Connect `rEv.addr` to `t_58` / `t_65` on `envAt env 0 t k`:
  have haddr_eq : rEv.addr = if hiPair then Numerics.t_65 else Numerics.t_58 := by
    cases hiPair
    · exact symEq_eq (by decide : symEq (Structural.summary.reads[1]'(by decide)).addr Numerics.t_58 = true)
    · exact symEq_eq (by decide : symEq (Structural.summary.reads[2]'(by decide)).addr Numerics.t_65 = true)
  rw [haddr_eq] at ha_ev
  have hagree_ev : EnvCtaAgree envR (envAt env 0 (t : ℤ) (k : ℤ)) := by
    have h := envCtaAgree_envAt_cutIterEnv (l := { depth := 0, trips := tr, tripsHold := th, site := 419, entry := .app1 .pnot Numerics.t_74 })
      (t' := t) (k' := k) rfl hbase
    simpa [envR, hloop_eq] using h
  have haddr_ex : exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ (if hiPair then Numerics.t_65 else Numerics.t_58) = some (.int a) := by
    have hnm : noMathOps (if hiPair then Numerics.t_65 else Numerics.t_58) = true := by cases hiPair <;> decide
    have hnc : hasCallTerm (if hiPair then Numerics.t_65 else Numerics.t_58) = false := by cases hiPair <;> decide
    rw [exactVal, readExp_of_noMathOps hnm, hagree_ev.evalVal_eq hnc]
    unfold evalInt at ha_ev
    cases h : (if hiPair then Numerics.t_65 else Numerics.t_58).evalVal envR M₀ with
    | none => rw [h] at ha_ev; cases ha_ev
    | some v => rw [h] at ha_ev; cases v with | int z => cases ha_ev; rfl | num _ _ => cases ha_ev | pair _ _ => cases ha_ev
  have hbody_eq : (if hiPair then Numerics.t_66 else Numerics.t_59) = .app1 (.initCell .w64) (if hiPair then Numerics.t_65 else Numerics.t_58) := by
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
    exactVal env M₀ (if isW3 then Numerics.t_84 else Numerics.t_79) =
      some (.pair
        (.num .bf16 (((∑ k : Fin sz.Nsplit, softmaxWeight i cf.hB cf.hH r k * i.oaccum k ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c0 : ℝ) : ExtReal ℝ)))
        (.num .bf16 (((∑ k : Fin sz.Nsplit, softmaxWeight i cf.hB cf.hH r k * i.oaccum k ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c1 : ℝ) : ExtReal ℝ)))) := by
  intro hr hc0 hc1 r c0 c1
  have hcta_env := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := env) cf hcx (fun v hv _ hnt hni => by
    rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
  have htrips_loop : ∀ k < sz.Nsplit, Numerics.t_62.evalVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ = some (.int (sz.Nsplit : ℤ)) := by
    intro k _
    have hcta_k := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envAt env 0 (t : ℤ) (k : ℤ)) cf hcx (fun v hv _ hnt hni => by
      simp only [envAt, hnt, hni 0, ↓reduceIte]
      rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
    have h := hcta_k.2.2.2.2.2.1
    rwa [exactVal, readExp_of_noMathOps (by decide : noMathOps Numerics.t_62 = true)] at h
  have ht57_k : ∀ k < sz.Nsplit, exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ Numerics.t_57 = some (.int 0) := by
    intro k _
    set envK := envAt env 0 (t : ℤ) (k : ℤ)
    have hcta_k := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envK) cf hcx (fun v hv _ hnt hni => by
      simp only [envK, envAt, hnt, hni 0, ↓reduceIte]
      rw [hbase v hv]; simp only [writeBaseEnv, envAt, hnt, hni 0, ↓reduceIte])
    have hv_k : ∀ v z, (if v == .tid then some (t : ℤ) else none) = some z → envK v = some (.int z) := by
      intro v z hv'; split_ifs at hv' with hv; cases hv'; rw [beq_iff_eq.mp hv]; simp [envK, envAt]
    have hchk_t2 : ((List.range 128).all fun t0 =>
        evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_2 == some ((t0 / 32 : Nat) : ℤ)) = true := by decide
    have ht2_k := exactVal_of_evalPureIntOver (M₀ := M₀) hv_k (fun _ _ h => by cases h)
      (beq_iff_eq.mp (List.all_eq_true.mp hchk_t2 t (List.mem_range.mpr ht)))
    have hsub : exactVal envK M₀ (.app2 (.ibin .sub { basic := .s, width := .w32 }) Numerics.t_55 Numerics.t_56) =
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
  have hwTerm : ∀ k < sz.Nsplit, ∃ vk, exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ Numerics.t_54 = some vk ∧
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
        have hv : exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ Numerics.t_61 =
            some (.num .fp32 (i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c1 : ExtReal ℝ)) := by
          change exactVal _ M₀ (.app3 .selp Numerics.t_57 (.const 0) (.app1 (.hi .b64) Numerics.t_59)) = _
          rw [exactVal_selp_false (ht57_k k hk) (by decide), exactVal_hi_b64 hp]
          exact congrArg (fun x : ℝ => some (Val.num .fp32 (x : ExtReal ℝ)))
            (congrArg (i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r) (Fin.ext (by simp [c1])))
        exact ⟨_, hv, by simp [FP.ofVal, vFn1, hk, r, c1]⟩)
    have hf1 := exactVal_fmaFold_fp32 (f := Numerics.fold_1) (m := fMod) (wFn := wFn) (vFn := vFn0)
      hruns (EnvGlobalAgree.refl env) (List.mem_of_getElem? (i := 1) rfl) rfl rfl rfl rfl rfl rfl
      hN_pos htid_env hcta_env.2.2.2.2.2.1 htrips_loop hwTerm (fun k hk => by
        have hp := eval_oaccum_pair (hiPair := false) cf hsafe hL hM hcells hspec hpre hcuts hcx hcy hcz ht hk hbase
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hp
        have hv : exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ Numerics.t_64 =
            some (.num .fp32 (i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c0 : ExtReal ℝ)) := by
          change exactVal _ M₀ (.app3 .selp Numerics.t_57 (.const 0) (.app1 (.lo .b64) Numerics.t_59)) = _
          rw [exactVal_selp_false (ht57_k k hk) (by decide), exactVal_lo_b64 hp]
          exact congrArg (fun x : ℝ => some (Val.num .fp32 (x : ExtReal ℝ)))
            (congrArg (i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r) (Fin.ext (by simp [c0])))
        exact ⟨_, hv, by simp [FP.ofVal, vFn0, hk, r, c0]⟩)
    have ht76 : exactVal env M₀ Numerics.t_76 = some (.num .fp32 ((∑ k ∈ Finset.range sz.Nsplit, wFn k * vFn1 k : ℝ) : ExtReal ℝ)) := by
      change exactVal env M₀ (.app3 .selp Numerics.t_74 (.const 0) Numerics.t_75) = _
      rw [exactVal_selp_false hcta_env.2.2.2.2.2.2.2 (by decide)]; exact hf0
    have ht78 : exactVal env M₀ Numerics.t_78 = some (.num .fp32 ((∑ k ∈ Finset.range sz.Nsplit, wFn k * vFn0 k : ℝ) : ExtReal ℝ)) := by
      change exactVal env M₀ (.app3 .selp Numerics.t_74 (.const 0) Numerics.t_77) = _
      rw [exactVal_selp_false hcta_env.2.2.2.2.2.2.2 (by decide)]; exact hf1
    have hpk := exactVal_cvtPack_bf16x2 ht76 ht78 rfl rfl
    change exactVal env M₀ (.app2 (.cvtPack .bf16x2) Numerics.t_76 Numerics.t_78) = _
    rw [hpk, hsum_fin vFn0 (fun k => i.oaccum k ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c0) (fun k hk => by simp [vFn0, hk]),
        hsum_fin vFn1 (fun k => i.oaccum k ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c1) (fun k hk => by simp [vFn1, hk])]
  | true =>
    have hf2 := exactVal_fmaFold_fp32 (f := Numerics.fold_2) (m := fMod) (wFn := wFn) (vFn := vFn1)
      hruns (EnvGlobalAgree.refl env) (List.mem_of_getElem? (i := 2) rfl) rfl rfl rfl rfl rfl rfl
      hN_pos htid_env hcta_env.2.2.2.2.2.1 htrips_loop hwTerm (fun k hk => by
        have hp := eval_oaccum_pair (hiPair := true) cf hsafe hL hM hcells hspec hpre hcuts hcx hcy hcz ht hk hbase
        simp only [↓reduceIte] at hp
        have hv : exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ Numerics.t_68 =
            some (.num .fp32 (i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c1 : ExtReal ℝ)) := by
          change exactVal _ M₀ (.app3 .selp Numerics.t_57 (.const 0) (.app1 (.hi .b64) Numerics.t_66)) = _
          rw [exactVal_selp_false (ht57_k k hk) (by decide), exactVal_hi_b64 hp]
          exact congrArg (fun x : ℝ => some (Val.num .fp32 (x : ExtReal ℝ)))
            (congrArg (i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r) (Fin.ext (by simp [c1])))
        exact ⟨_, hv, by simp [FP.ofVal, vFn1, hk, r, c1]⟩)
    have hf3 := exactVal_fmaFold_fp32 (f := Numerics.fold_3) (m := fMod) (wFn := wFn) (vFn := vFn0)
      hruns (EnvGlobalAgree.refl env) (List.mem_of_getElem? (i := 3) rfl) rfl rfl rfl rfl rfl rfl
      hN_pos htid_env hcta_env.2.2.2.2.2.1 htrips_loop hwTerm (fun k hk => by
        have hp := eval_oaccum_pair (hiPair := true) cf hsafe hL hM hcells hspec hpre hcuts hcx hcy hcz ht hk hbase
        simp only [↓reduceIte] at hp
        have hv : exactVal (envAt env 0 (t : ℤ) (k : ℤ)) M₀ Numerics.t_70 =
            some (.num .fp32 (i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r c0 : ExtReal ℝ)) := by
          change exactVal _ M₀ (.app3 .selp Numerics.t_57 (.const 0) (.app1 (.lo .b64) Numerics.t_66)) = _
          rw [exactVal_selp_false (ht57_k k hk) (by decide), exactVal_lo_b64 hp]
          exact congrArg (fun x : ℝ => some (Val.num .fp32 (x : ExtReal ℝ)))
            (congrArg (i.oaccum ⟨k, hk⟩ ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r) (Fin.ext (by simp [c0])))
        exact ⟨_, hv, by simp [FP.ofVal, vFn0, hk, r, c0]⟩)
    have ht81 : exactVal env M₀ Numerics.t_81 = some (.num .fp32 ((∑ k ∈ Finset.range sz.Nsplit, wFn k * vFn1 k : ℝ) : ExtReal ℝ)) := by
      change exactVal env M₀ (.app3 .selp Numerics.t_74 (.const 0) Numerics.t_80) = _
      rw [exactVal_selp_false hcta_env.2.2.2.2.2.2.2 (by decide)]; exact hf2
    have ht83 : exactVal env M₀ Numerics.t_83 = some (.num .fp32 ((∑ k ∈ Finset.range sz.Nsplit, wFn k * vFn0 k : ℝ) : ExtReal ℝ)) := by
      change exactVal env M₀ (.app3 .selp Numerics.t_74 (.const 0) Numerics.t_82) = _
      rw [exactVal_selp_false hcta_env.2.2.2.2.2.2.2 (by decide)]; exact hf3
    have hpk := exactVal_cvtPack_bf16x2 ht81 ht83 rfl rfl
    change exactVal env M₀ (.app2 (.cvtPack .bf16x2) Numerics.t_81 Numerics.t_83) = _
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
      let t107 : SymTerm := .app2 (.shr { basic := .s, width := .w32 }) (.var .tid) (.const 31)
      let t108 : SymTerm := .app2 (.ibin .add { basic := .s, width := .w32 }) (.var .tid) (.app2 (.shr { basic := .u, width := .w32 }) t107 (.const 27))
      let t114 : SymTerm := .app2 (.ibin .and { basic := .b, width := .w32 }) t108 (.const 1073741792)
      let t119 : SymTerm := .app2 (.ibin .div { basic := .s, width := .w32 }) (.var .tid) (.const 32)
      let t123 : SymTerm := .app1 (.cvt true .w32 false .w64 .w64) t119
      let t125 : SymTerm := .app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.var .tid)) (.const 4)
      let t126 : SymTerm := .app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) t114) (.const 4)
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t119 == some ((t0 / 32 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t123 == some ((t0 / 32 : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) (.app2 (.ibin .sub { basic := .s, width := .w64 }) t125 t126) == some ((4 * (t0 % 32) : Nat) : ℤ) &&
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) (.app2 (.ibin .sub { basic := .s, width := .w64 }) (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const 2) t125) t126) == some ((4 * (t0 % 32) + 2 : Nat) : ℤ)) = true := by decide
  have hc := List.all_eq_true.mp hchk_wo t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨ht119_ev, ht123_ev⟩, hcol0_ev⟩, hcol2_ev⟩ := hc
  have ht119 := exactVal_of_evalPureIntOver (M₀ := M₀) hv_w (fun _ _ h => by cases h) (beq_iff_eq.mp ht119_ev)
  have ht123 := exactVal_of_evalPureIntOver (M₀ := M₀) hv_w (fun _ _ h => by cases h) (beq_iff_eq.mp ht123_ev)
  have hcol0 := evalInt_of_exactVal_noMath (by decide) (exactVal_of_evalPureIntOver (M₀ := M₀) hv_w (fun _ _ h => by cases h) (beq_iff_eq.mp hcol0_ev))
  have hcol2 := evalInt_of_exactVal_noMath (by decide) (exactVal_of_evalPureIntOver (M₀ := M₀) hv_w (fun _ _ h => by cases h) (beq_iff_eq.mp hcol2_ev))
  have hcta := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envW) cf hcx (fun _ _ _ _ _ => rfl)
  have ht106 : exactVal envW M₀ Numerics.t_56 = some (.int ((4 * cid.x : Nat) : ℤ)) := hcta.2.2.2.2.1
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
  dsimp only [Numerics.t_56, Numerics.t_27] at e0 e1 e2
  cases isW3 with
  | false =>
    change List.mapM (evalInt envW M₀) [_, _, _, _] = _
    rw [List.mapM_cons, e0, List.mapM_cons, e1, List.mapM_cons, e2, List.mapM_cons, hcol0]; rfl
  | true =>
    change List.mapM (evalInt envW M₀) [_, _, _, _] = _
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
          (if isW3 then Numerics.t_84 else Numerics.t_79) := by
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
`flash_fwd_splitkv_combine_kernel` (`d573306e14`, `Log_max_splits = 1`) over `ℝ`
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
      -- Extract `t < 8 ∧ t % 2 = 0` from `w_0.guard`:
      set envW := cutIterEnv cuts L cid t none 0
      have htid_w : envW .tid = some (.int t) := by simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
      have hv_w : ∀ v z, (if v == .tid then some (t : ℤ) else none) = some z → envW v = some (.int z) := by
        intro v z hv'; split_ifs at hv' with hv; cases hv'; rw [beq_iff_eq.mp hv]; exact htid_w
      have ht_ok : t < 8 ∧ t % 2 = 0 := by
        have hgd_ex : exactVal envW M₀ (.app2 (.pbin .and) Numerics.t_71 Numerics.t_72) = some (.int 1) := by
          have heq : (Structural.summary.writes[0]'(by decide)).guard = .app2 (.pbin .and) Numerics.t_71 Numerics.t_72 :=
            symEq_eq (by decide)
          rw [heq] at hguard
          rwa [exactVal, readExp_of_noMathOps (by decide)]
        have ht71 := (exactVal_pbin_and_eq_one hgd_ex).1
        have hchk_t71 : ((List.range 128).all fun t0 =>
            evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) Numerics.t_71 ==
              some (if t0 < 8 ∧ t0 % 2 = 0 then 1 else 0)) = true := by decide
        have hev71 := exactVal_of_evalPureIntOver (M₀ := M₀) hv_w (fun _ _ h => by cases h)
          (beq_iff_eq.mp (List.all_eq_true.mp hchk_t71 t (List.mem_range.mpr ht)))
        rw [ht71] at hev71; split_ifs at hev71 with h <;> simp_all
      have hr : 4 * cid.x + t / 2 < sz.Lq := by have := cf.hgx; have := cf.hLq_mod4; omega
      -- Show `keep.Nonempty` from `hsafe_fv.2` (`SafeCombineFinalValues`):
      let r : Fin sz.Lq := ⟨4 * cid.x + t / 2, hr⟩
      let keep : Finset (Fin sz.Nsplit) := Finset.univ.filter (fun j => i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ r ≠ ⊥)
      have hne : keep.Nonempty := by
        obtain ⟨s0, hs0_lt, v0, x0, hld0, hfp0⟩ := hsafe_fv.2 (4 * cid.x + t / 2) hr
        refine ⟨⟨s0, hs0_lt⟩, ?_⟩
        simp only [keep, Finset.mem_filter, Finset.mem_univ, true_and]
        have hev0 : eval binding params L M₀ ((Layout.Expr.var "params.softmax_lseaccum_ptr") +
            ((((((s0 : ℕ) : Layout.Expr) * Layout.Expr.var "params.b" + (0 : ℕ)) * Layout.Expr.var "params.h" + (0 : ℕ)) *
              Layout.Expr.var "params.seqlen_q") + ((4 * cid.x + t / 2 : ℕ) : Layout.Expr))) =
            some (.pointer (paramInt L 168 .w64 + ((s0 * sz.Lq + (4 * cid.x + t / 2) : Nat) : ℤ) * 4) (.float .fp32)) := by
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
        have hnn : 0 ≤ paramInt L 168 .w64 + ((s0 * sz.Lq + (4 * cid.x + t / 2) : Nat) : ℤ) * 4 := by
          have hvm := (hspec.2.2.2.2.2 sz s i hpre).1 _ hlay
          dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
          injection hlay with hlay_eq; subst hlay_eq
          exact (hvm.1 _ (List.mem_cons_of_mem _ List.mem_cons_self) _ rfl
            ⟨⟨s0, hs0_lt⟩, ⟨0, by have := cf.hB; omega⟩, ⟨0, by have := cf.hH; omega⟩, r, ()⟩ _ _ .w32 hev0 rfl).1
        simp only [Option.bind_some, Spec.Lowering.read, SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.fp32,
          show ¬ (paramInt L 168 .w64 + ((s0 * sz.Lq + (4 * cid.x + t / 2) : Nat) : ℤ) * 4 < 0) by omega,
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
      -- Evaluate `w_0.ptxValue = Numerics.t_39`:
      have hbase0 : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env := hbase
      have ht39 := (eval_t39_and_t40 (tv := t) (kv := 0) cf hsafe_fv.1 hL hM hspec hpre hcuts hcx hcy hcz ht_ok.1 hbase0 hruns).1
      have hne' : (Finset.univ.filter (fun j : Fin sz.Nsplit => i.softmax_lseaccum j ⟨0, by have := cf.hB; omega⟩ ⟨0, by have := cf.hH; omega⟩ ⟨4 * cid.x + t / 2, hr⟩ ≠ ⊥)).Nonempty := hne
      simp only [hne', ↓reduceIte] at ht39
      have henv_eq : envAt env 0 (t : ℤ) 0 = env := by
        funext v; simp only [envAt]
        by_cases h1 : v = .tid
        · subst h1; rw [hbase0 _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
        · simp only [h1, ↓reduceIte]
          by_cases h2 : v = .iter 0
          · subst h2; rw [hbase0 _ rfl]; simp [writeBaseEnv, envAt]
          · simp [h2]
      rw [henv_eq] at ht39
      -- Evaluate `w_0.elem.indicesAt envW M₀ = [0, 0, 4*cid.x + t/2]`:
      have hidx_w0 : idx = [0, 0, ((4 * cid.x + t / 2 : Nat) : ℤ)] := by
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
        have hchk_t3 : ((List.range 8).all fun t0 =>
            let t3 : SymTerm := .app2 (.shr { basic := .s, width := .w32 })
              (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var .tid) (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 31))) (.const 1)
            evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) (.app1 (.cvt true .w32 false .w64 .w64) t3) == some ((t0 / 2 : Nat) : ℤ)) = true := by decide
        have ht3_64 := exactVal_of_evalPureIntOver (M₀ := M₀) hv_w (fun _ _ h => by cases h)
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
          (r := ((4 * cid.x + t / 2 : Nat) : ℤ)) (by
            simp only [IBin.eval, Option.map_some, Option.some.injEq]
            rw [show ((4 * cid.x : Nat) : ℤ) + ((t / 2 : Nat) : ℤ) = ((4 * cid.x + t / 2 : Nat) : ℤ) by push_cast; ring,
              Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)])
        have ht11 := exactVal_cvt_s32_to_s64 (dstS := false) h180_ev (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
        have ht13 := exactVal_cvt_s32_to_s64 (dstS := false) h96_ev (by decide) (by decide)
        have ht12 := exactVal_ibin_s64 (op := .div) ht10 ht11 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
          (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := 0) (by
            simp only [IBin.eval, show (sz.Lq : ℤ) ≠ 0 by omega, show (sz.Lq : ℤ) ≠ -1 by omega,
              false_or, and_false, ↓reduceIte, Option.map_some, Option.some.injEq]
            rw [Int.tdiv_eq_ediv_of_nonneg (Nat.cast_nonneg _), Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by omega)]; rfl)
        have ht19 := exactVal_ibin_s64 (op := .rem) ht10 ht11 (Nat.cast_nonneg _) (by have := cf.hLq_128; omega)
          (Nat.cast_nonneg _) (by have := cf.hLq_128; omega) (r := ((4 * cid.x + t / 2 : Nat) : ℤ)) (by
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
      refine ⟨_, ht39, ?_⟩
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
      have hcta := eval_cta_ints (M₀ := M₀) (cuts := cuts) (t := t) (env := envW) cf hgrid.1 (fun _ _ _ _ _ => rfl)
      have hnt72_0 : exactVal envW M₀ (.app1 .pnot Numerics.t_72) = some (.int 0) :=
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
  · -- oaccum
    dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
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
  · -- softmax_lseaccum
    dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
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
  -- Helper: evaluate each of the 4 view element addresses for `szNegInf` under `LNegInf`:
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
  -- Bounds of all 4 view cells:
  -- input[0] oaccum: [4096, 8192), w = .w32 (4)
  -- input[1] lseaccum: [16384, 16416), w = .w32 (4)
  -- output[0] o: [32768, 33792), w = .w16 (2), injective on (0, i, 0, d) -> 32768 + (128*i + d)*2
  -- output[1] lse: [65536, 65552), w = .w32 (4), injective on (0, 0, i) -> 65536 + i*4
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
  -- Helper: every view expression of `flash_fwd_splitkv_combine_kernel` has `cellsRead = []`:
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
  -- Prove all 7 conjuncts of `MemSpec.pre` in exact `MemSpec.lean:355-358` order:
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `ViewsInMemory`
    intro lay hlay; dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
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
  · -- 2. `OutputsApart`
    intro lay hlay k o ho e p w ⟨fl, hfl, target, hev, hw⟩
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
  · -- 3. `TypeRanges`: `hpre'` forces `i'.oaccum = 0` (`Or.inl rfl`) and `i'.softmax_lseaccum = ⊥` (vacuous!)
    intro lay hlay v hv fl hfl e p F hev x hx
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
  · -- 4. `TensorMapsLaid` (vacuous: `box = none` and `tensorDescs = []`)
    intro lay hlay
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
  · -- 5. `CellsReadInMemory` (vacuous: `cellsRead = []`)
    intro lay hlay
    dsimp only [MemSpec.of, memSpec, szNegInf] at hlay
    exact ⟨fun v hv e c hc => absurd hc (hcells_in_nil lay hlay v hv e c),
           fun o ho e c hc => absurd hc (hcells_out_nil lay hlay o ho e c)⟩
  · -- 6. `BuffersPlaced` (vacuous: no buffer dims or allocations)
    intro lay hlay j v hv p w hbc
    dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp at hv
    all_goals (subst hv; exact absurd hbc (hno_buf _ p w rfl (fun nm hnm => by cases hnm <;> decide)))
  · -- 7. `OutputBuffersPlaced` (vacuous: no buffer dims or allocations)
    intro lay hlay k o ho
    dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    rcases k with _ | _ | k <;> simp at ho
    all_goals (subst ho; exact ⟨fun p w hbc => absurd hbc (hno_buf _ p w rfl (fun nm hnm => by cases hnm <;> decide)),
      fun c c' p p' w hbc => absurd hbc (hno_buf_at _ c p w rfl (fun nm hnm => by cases hnm <;> decide))⟩)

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

private theorem exactVal_congr_noMath_app1 (f : Fn1) {e1 e2 : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a : SymTerm} (hnm : readsMath (.app1 f a) = false)
    (ha : exactVal e1 M₀ a = exactVal e2 M₀ a) :
    exactVal e1 M₀ (.app1 f a) = exactVal e2 M₀ (.app1 f a) := by
  unfold exactVal at ha ⊢
  rw [readExp_of_readsMath_false hnm]
  simp only [readExpChildren, SymTerm.evalVal, ha]

private theorem exactVal_congr_noMath_app2 (f : Fn2) {e1 e2 : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b : SymTerm} (hnm : readsMath (.app2 f a b) = false)
    (hnc : isCallFn2 f = false)
    (hni : ∀ t w, f ≠ .initElem t w) (hncv : ∀ s w, f ≠ .cutValue s w)
    (ha : exactVal e1 M₀ a = exactVal e2 M₀ a) (hb : exactVal e1 M₀ b = exactVal e2 M₀ b) :
    exactVal e1 M₀ (.app2 f a b) = exactVal e2 M₀ (.app2 f a b) := by
  unfold exactVal at ha hb ⊢
  rw [readExp_of_readsMath_false hnm]
  simp only [readExpChildren, SymTerm.evalVal, ha, hb]
  cases a.readExp.evalVal e2 M₀ with | none => rfl | some va =>
    cases b.readExp.evalVal e2 M₀ with | none => rfl | some vb =>
      match f with
      | .readOf .. | .readIn .. | .carried .. => simp [isCallFn2] at hnc
      | .initElem t w => exact absurd rfl (hni t w)
      | .cutValue s w => exact absurd rfl (hncv s w)
      | .ibin .. | .shl .. | .shr .. | .mulWide .. | .setp .. | .pbin .. | .pack ..
      | .addx2 .. | .fbin .. | .fsetp .. | .cvtPack .. | .cvtToF8x2 .. | .mmaAcc | .mmaSum
      | .real .. | .realCmp .. | .idxCons | .zbin .. | .zcmp .. | .tripsOf .. =>
        cases va <;> cases vb <;> rfl

private theorem exactVal_congr_selp {e1 e2 : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {c a b : SymTerm}
    (hc : exactVal e1 M₀ c = exactVal e2 M₀ c)
    (ha : exactVal e1 M₀ a = exactVal e2 M₀ a) (hb : exactVal e1 M₀ b = exactVal e2 M₀ b) :
    exactVal e1 M₀ (.app3 .selp c a b) = exactVal e2 M₀ (.app3 .selp c a b) := by
  unfold exactVal at hc ha hb ⊢
  rw [readExp_of_readsMath_false rfl]
  simp only [readExpChildren, SymTerm.evalVal, hc, ha, hb]

set_option maxHeartbeats 4000000 in
/-- Formal disproof of unconditional `AllFinalValuesUnder` under `Structural.SafeCombineAll` alone
(over `ℝ`): when all splits of a query row have `softmax_lseaccum = -∞` (`B = 1, H = 1, Lq = 4,
Nsplit = 2`), thread `0` in CTA `⟨0, 0, 0⟩` writes `0x7f800000` (`+∞`) to `output.softmax_lse`,
contradicting `Tensor.logsumexp` which specifies `-∞`. -/
theorem not_lse_final_values_all_neginf :
    ¬ AllFinalValuesUnder (memSpec (𝕜 := ℝ)) Structural.summary Numerics.summary Structural.SafeCombineAll := by
  intro hAFV
  let baseEnv : Var → Option (Val ℝ) := writeBaseEnv zeroCutVal LNegInf ⟨0, 0, 0⟩ 0 none 0
  let env1 : Var → Option (Val ℝ) := fun v =>
    match v with
    | .readAt 0 139 0 tv kv => exactVal (envAt baseEnv 0 tv kv) MNegInf Numerics.rd_2.body
    | _ => baseEnv v
  let env2 : Var → Option (Val ℝ) := fun v =>
    match v with
    | .readAt 0 146 0 tv kv => exactVal (envAt env1 0 tv kv) MNegInf Numerics.rd_1.body
    | .readAt 0 165 0 tv kv => exactVal (envAt env1 0 tv kv) MNegInf Numerics.rd_4.body
    | _ => env1 v
  let env3 : Var → Option (Val ℝ) := fun v =>
    match v with
    | .readAt 0 380 0 tv kv => exactVal (envAt env2 0 tv kv) MNegInf Numerics.rd_3.body
    | _ => env2 v
  let env4 : Var → Option (Val ℝ) := fun v =>
    match v with
    | .readAt 0 428 0 tv kv => exactVal (envAt env3 0 tv kv) MNegInf Numerics.rd_0.body
    | _ => env3 v
  let env : Var → Option (Val ℝ) := fun v =>
    match v with
    | .carriedAt 419 3 82 tv kv => if 0 ≤ kv then foldVal_NegInf env4 Numerics.fold_0 tv kv.toNat else none
    | .carriedAt 419 3 83 tv kv => if 0 ≤ kv then foldVal_NegInf env4 Numerics.fold_1 tv kv.toNat else none
    | .carriedAt 419 3 80 tv kv => if 0 ≤ kv then foldVal_NegInf env4 Numerics.fold_2 tv kv.toNat else none
    | .carriedAt 419 3 81 tv kv => if 0 ≤ kv then foldVal_NegInf env4 Numerics.fold_3 tv kv.toNat else none
    | _ => env4 v
  -- Check `EnvBaseAgree baseEnv env`:
  have hbase : EnvBaseAgree baseEnv env := by
    intro v hv; cases v <;> simp [isCallTableVar] at hv <;> rfl
  have hruns : Numerics.summary.ExactDefsRun env MNegInf := by
    have h_rd_layer : ∀ (a : Var → Bool) (e1 e2 : Var → Option (Val ℝ)) (x : SymTerm) (tv kv : ℤ),
        (∀ v, a v = true → envAt e1 0 tv kv v = envAt e2 0 tv kv v) →
        (∀ g s p tv' kv', a (.readAt g s p 0 0) = true → envAt e1 0 tv kv (.readAt g s p tv' kv') = envAt e2 0 tv kv (.readAt g s p tv' kv')) →
        (∀ s c i tv' kv', a (.carriedAt s c i 0 0) = true → envAt e1 0 tv kv (.carriedAt s c i tv' kv') = envAt e2 0 tv kv (.carriedAt s c i tv' kv')) →
        termUsesOnly a x.readExp = true →
        exactVal (envAt e1 0 tv kv) MNegInf x = exactVal (envAt e2 0 tv kv) MNegInf x :=
      fun a e1 e2 x tv kv h1 h2 h3 hok => evalVal_eq_of_termUsesOnly a h1 h2 h3 x.readExp hok
    refine ⟨?_, (fun _ hd => by cases hd), ?_, (fun _ hd => by cases hd)⟩
    · intro d hd tv kv
      simp only [Numerics.summary, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · -- rd_0 (site 428): DAG-stepped over `t_0..t_23` (O(24), ZERO exponential blowup!)
        have hnc_agree : EnvCtaAgree (envAt env3 0 tv kv) (envAt env 0 tv kv) := by
          intro v hv _; simp only [envAt]
          split_ifs
          · rfl
          · rfl
          · cases v <;> simp [isCallTableVar] at hv <;> rfl
        have hnc_ev : ∀ x : SymTerm, noMathOps x = true → hasCallTerm x = false →
            exactVal (envAt env3 0 tv kv) MNegInf x = exactVal (envAt env 0 tv kv) MNegInf x := by
          intro x hnm hnc; rw [exactVal, exactVal, readExp_of_noMathOps hnm]; exact (hnc_agree.evalVal_eq hnc).symm
        have ht3 := hnc_ev Numerics.t_3 (by decide) (by decide)
        have ht7 := hnc_ev Numerics.t_7 (by decide) (by decide)
        have ht9 := hnc_ev Numerics.t_9 (by decide) (by decide)
        have ht10 : exactVal (envAt env3 0 tv kv) MNegInf Numerics.t_10 = exactVal (envAt env 0 tv kv) MNegInf Numerics.t_10 :=
          exactVal_congr_noMath_app2 (.pbin .and) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            (exactVal_congr_noMath_app2 (.setp .eq { basic := .s, width := .w64 }) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h) ht7 (hnc_ev (.var .tid) rfl rfl)) ht9
        have ht11 : exactVal (envAt env3 0 tv kv) MNegInf Numerics.t_11 = exactVal (envAt env 0 tv kv) MNegInf Numerics.t_11 :=
          exactVal_congr_noMath_app2 (.pbin .or) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h) ht9 ht10
        have ht12 := hnc_ev Numerics.t_12 (by decide) (by decide)
        have ht15 := hnc_ev Numerics.t_15 (by decide) (by decide)
        have ht16 : exactVal (envAt env3 0 tv kv) MNegInf Numerics.t_16 = exactVal (envAt env 0 tv kv) MNegInf Numerics.t_16 :=
          exactVal_congr_noMath_app2 (.pbin .and) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            (exactVal_congr_noMath_app2 (.setp .eq { basic := .s, width := .w64 }) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h) ht12 (hnc_ev (.var .tid) rfl rfl)) ht15
        have ht17 : exactVal (envAt env3 0 tv kv) MNegInf Numerics.t_17 = exactVal (envAt env 0 tv kv) MNegInf Numerics.t_17 :=
          exactVal_congr_noMath_app2 (.pbin .or) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h) ht15 ht16
        have ht18 : exactVal (envAt env3 0 tv kv) MNegInf Numerics.t_18 = exactVal (envAt env 0 tv kv) MNegInf Numerics.t_18 :=
          exactVal_congr_noMath_app2 (.pbin .and) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h) ht11 (exactVal_congr_noMath_app1 .pnot rfl ht17)
        have ht19 : exactVal (envAt env3 0 tv kv) MNegInf Numerics.t_19 = exactVal (envAt env 0 tv kv) MNegInf Numerics.t_19 :=
          exactVal_congr_noMath_app2 (.pbin .or) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            (exactVal_congr_noMath_app2 (.pbin .and) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h) ht16 (exactVal_congr_noMath_app1 .pnot rfl ht15)) ht15
        have ht20 : exactVal (envAt env3 0 tv kv) MNegInf Numerics.t_20 = exactVal (envAt env 0 tv kv) MNegInf Numerics.t_20 :=
          exactVal_congr_noMath_app2 (.pbin .and) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h) ht17
            (exactVal_congr_noMath_app2 (.pbin .or) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h)
              (exactVal_congr_noMath_app1 .pnot rfl ht11)
              (exactVal_congr_noMath_app2 (.pbin .or) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h)
                (exactVal_congr_noMath_app2 (.pbin .or) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h)
                  (exactVal_congr_noMath_app2 (.pbin .and) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h)
                    (exactVal_congr_noMath_app2 (.pbin .and) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h) ht10 (exactVal_congr_noMath_app1 .pnot rfl ht9)) ht19)
                  (exactVal_congr_noMath_app2 (.pbin .and) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h) ht9 ht19))
                (exactVal_congr_noMath_app2 (.setp .eq { basic := .s, width := .w64 }) rfl rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h) ht7 ht12)))
        have hiter := hnc_ev (.var (.iter 0)) rfl rfl
        have hrd146 : exactVal (envAt env3 0 tv kv) MNegInf (.app2 (.readOf 0 146 0) Numerics.t_7 (.var (.iter 0))) =
            exactVal (envAt env 0 tv kv) MNegInf (.app2 (.readOf 0 146 0) Numerics.t_7 (.var (.iter 0))) := by
          unfold exactVal at ht7 hiter ⊢
          rw [readExp_of_readsMath_false rfl]
          simp only [readExpChildren, SymTerm.evalVal, ht7, hiter]
          cases Numerics.t_7.readExp.evalVal (envAt env 0 tv kv) MNegInf with | none => rfl | some va =>
            cases (SymTerm.var (.iter 0)).readExp.evalVal (envAt env 0 tv kv) MNegInf with | none => rfl | some vb =>
              cases va <;> cases vb <;> rfl
        have ht21 : exactVal (envAt env3 0 tv kv) MNegInf Numerics.t_21 = exactVal (envAt env 0 tv kv) MNegInf Numerics.t_21 := by
          unfold exactVal at ht12 hiter ⊢
          change (SymTerm.app2 (.readOf 0 380 0) Numerics.t_12 (.var (.iter 0))).readExp.evalVal (envAt env3 0 tv kv) MNegInf =
            (SymTerm.app2 (.readOf 0 380 0) Numerics.t_12 (.var (.iter 0))).readExp.evalVal (envAt env 0 tv kv) MNegInf
          rw [readExp_of_readsMath_false rfl]
          simp only [readExpChildren, SymTerm.evalVal, ht12, hiter]
          cases Numerics.t_12.readExp.evalVal (envAt env 0 tv kv) MNegInf with | none => rfl | some va =>
            cases (SymTerm.var (.iter 0)).readExp.evalVal (envAt env 0 tv kv) MNegInf with | none => rfl | some vb =>
              cases va <;> cases vb <;> rfl
        have ht22 : exactVal (envAt env3 0 tv kv) MNegInf Numerics.t_22 = exactVal (envAt env 0 tv kv) MNegInf Numerics.t_22 :=
          exactVal_congr_selp ht20 ht21 (exactVal_congr_noMath_app1 (.initShared .w32) rfl ht3)
        exact exactVal_congr_selp ht18 hrd146 ht22
      · -- rd_1 (site 146): references site 139 (in env1 = env)
        exact h_rd_layer (fun v => match v with | .readAt g s p _ _ => (g == 0 && s == 139 && p == 0) | .carriedAt .. | .familyAt .. | .wgElemAt .. => false | _ => true)
          env1 env Numerics.rd_1.body tv kv
          (fun v hv => by
            cases v with
            | readAt g s p tv' kv' =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hv
              rcases hv with ⟨⟨rfl, rfl⟩, rfl⟩; simp [envAt, env, env4, env3, env2]
            | carriedAt _ _ _ _ _ => simp at hv
            | familyAt _ _ _ _ _ => simp at hv
            | wgElemAt _ _ _ _ _ => simp at hv
            | _ => simp [envAt, env, env4, env3, env2, env1])
          (fun g s p tv' kv' hv => by
            simp only [Bool.and_eq_true, beq_iff_eq] at hv
            rcases hv with ⟨⟨rfl, rfl⟩, rfl⟩; simp [envAt, env, env4, env3, env2])
          (fun _ _ _ _ _ hv => by simp at hv) (by decide)
      · -- rd_2 (site 139): no call refs
        exact h_rd_layer (fun v => match v with | .readAt .. | .carriedAt .. | .familyAt .. | .wgElemAt .. => false | _ => true)
          baseEnv env Numerics.rd_2.body tv kv
          (fun v hv => by cases v <;> simp at hv ⊢ <;> simp [envAt, env, env4, env3, env2, env1])
          (fun _ _ _ _ _ hv => by simp at hv) (fun _ _ _ _ _ hv => by simp at hv) (by decide)
      · -- rd_3 (site 380): references site 165 (in env2 = env)
        exact h_rd_layer (fun v => match v with | .readAt g s p _ _ => (g == 0 && s == 165 && p == 0) | .carriedAt .. | .familyAt .. | .wgElemAt .. => false | _ => true)
          env2 env Numerics.rd_3.body tv kv
          (fun v hv => by
            cases v with
            | readAt g s p tv' kv' =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hv
              rcases hv with ⟨⟨rfl, rfl⟩, rfl⟩; simp [envAt, env, env4, env3]
            | carriedAt _ _ _ _ _ => simp at hv
            | familyAt _ _ _ _ _ => simp at hv
            | wgElemAt _ _ _ _ _ => simp at hv
            | _ => simp [envAt, env, env4, env3, env2, env1])
          (fun g s p tv' kv' hv => by
            simp only [Bool.and_eq_true, beq_iff_eq] at hv
            rcases hv with ⟨⟨rfl, rfl⟩, rfl⟩; simp [envAt, env, env4, env3])
          (fun _ _ _ _ _ hv => by simp at hv) (by decide)
      · -- rd_4 (site 165): references site 139 (in env1 = env)
        exact h_rd_layer (fun v => match v with | .readAt g s p _ _ => (g == 0 && s == 139 && p == 0) | .carriedAt .. | .familyAt .. | .wgElemAt .. => false | _ => true)
          env1 env Numerics.rd_4.body tv kv
          (fun v hv => by
            cases v with
            | readAt g s p tv' kv' =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hv
              rcases hv with ⟨⟨rfl, rfl⟩, rfl⟩; simp [envAt, env, env4, env3, env2]
            | carriedAt _ _ _ _ _ => simp at hv
            | familyAt _ _ _ _ _ => simp at hv
            | wgElemAt _ _ _ _ _ => simp at hv
            | _ => simp [envAt, env, env4, env3, env2, env1])
          (fun g s p tv' kv' hv => by
            simp only [Bool.and_eq_true, beq_iff_eq] at hv
            rcases hv with ⟨⟨rfl, rfl⟩, rfl⟩; simp [envAt, env, env4, env3, env2])
          (fun _ _ _ _ _ hv => by simp at hv) (by decide)
    · -- `folds`: `fold_0..fold_3`
      intro f hf _ tv
      have hfold_step : ∀ (f' : FoldSummary) (r2 : Nat),
          f'.site = 419 → f'.reg = (3, r2) → f'.depth = 0 → f'.init = .const 0 →
          (∀ v, env (.carriedAt 419 3 r2 tv v) = if 0 ≤ v then foldVal_NegInf env4 f' tv v.toNat else none) →
          (∀ k : ℕ,
            let envPrev : Var → Option (Val ℝ) := fun v =>
              match v with
              | .carriedAt s' c' i' tv' kv' =>
                if s' == f'.site && c' == f'.reg.1 && i' == f'.reg.2 && tv' == tv && kv' == (k : ℤ)
                then foldVal_NegInf env4 f' tv k else env4 v
              | _ => env4 v
            exactVal (envAt envPrev 0 tv (k : ℤ)) MNegInf f'.update =
              exactVal (envAt env 0 tv (k : ℤ)) MNegInf f'.update) →
          env (.carriedAt f'.site f'.reg.1 f'.reg.2 tv 0) = exactVal (envAt env f'.depth tv 0) MNegInf f'.init ∧
          ∀ k : ℤ, 0 ≤ k →
            (∀ n, (f'.trips.bind fun c => c.evalVal (envAt env f'.depth tv k) MNegInf) = some (.int n) → k < n) →
            env (.carriedAt f'.site f'.reg.1 f'.reg.2 tv (k + 1)) =
              exactVal (envAt env f'.depth tv k) MNegInf f'.update := by
        intro f' r2 hs hr hd hi henv hupd_eq
        rw [hs, hr, hd, hi]
        refine ⟨by rw [henv 0]; simp [foldVal_NegInf, hi, exactVal_const], fun k hk _ => ?_⟩
        have hkn : (k + 1).toNat = k.toNat + 1 := by omega
        have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
        have hnn1 : 0 ≤ k + 1 := by omega
        rw [henv (k + 1)]; simp only [hnn1, ↓reduceIte, hkn]
        dsimp only [foldVal_NegInf]
        rw [hupd_eq k.toNat, hk_eq]
      simp only [Numerics.summary, List.mem_cons, List.not_mem_nil, or_false] at hf
      have hupd_eq_gen : ∀ (f' : FoldSummary) (r2 : Nat) (k : ℕ),
          f'.site = 419 → f'.reg = (3, r2) → f'.depth = 0 →
          (∀ kv', env (.carriedAt 419 3 r2 tv kv') = if 0 ≤ kv' then foldVal_NegInf env4 f' tv kv'.toNat else none) →
          f'.update.readExp = .app3 (.ffma fMod .f32) (.app2 (.readOf 0 428 0) (.var .tid) (.var (.iter 0)))
            (match f'.update with | .app3 _ _ vT _ => vT | _ => .unknown)
            (.app2 (.carried 419 3 r2) (.var .tid) (.var (.iter 0))) →
          (let vT := match f'.update with | .app3 _ _ vT _ => vT | _ => .unknown
           hasCallTerm vT = false ∧ noMathOps vT = true) →
          exactVal (envAt (fun v => match v with
            | .carriedAt s' c' i' tv' kv' =>
              if s' == f'.site && c' == f'.reg.1 && i' == f'.reg.2 && tv' == tv && kv' == (k : ℤ)
              then foldVal_NegInf env4 f' tv k else env4 v
            | _ => env4 v) 0 tv (k : ℤ)) MNegInf f'.update =
          exactVal (envAt env 0 tv (k : ℤ)) MNegInf f'.update := by
        intro f' r2 k hs hr hd henv hre ⟨hvT_nc, hvT_nm⟩
        set eP : Var → Option (Val ℝ) := fun v => match v with
          | .carriedAt s' c' i' tv' kv' =>
            if s' == f'.site && c' == f'.reg.1 && i' == f'.reg.2 && tv' == tv && kv' == (k : ℤ)
            then foldVal_NegInf env4 f' tv k else env4 v
          | _ => env4 v
        unfold exactVal; rw [hre]
        have h1 : (SymTerm.app2 (.readOf 0 428 0) (.var .tid) (.var (.iter 0))).evalVal (envAt eP 0 tv (k : ℤ)) MNegInf =
            (SymTerm.app2 (.readOf 0 428 0) (.var .tid) (.var (.iter 0))).evalVal (envAt env 0 tv (k : ℤ)) MNegInf := by
          simp [SymTerm.evalVal, envAt, Fn2.evalVal, eP, env]
        have h2 : (match f'.update with | .app3 _ _ vT _ => vT | _ => .unknown).evalVal (envAt eP 0 tv (k : ℤ)) MNegInf =
            (match f'.update with | .app3 _ _ vT _ => vT | _ => .unknown).evalVal (envAt env 0 tv (k : ℤ)) MNegInf := by
          refine EnvCtaAgree.evalVal_eq ?_ hvT_nc
          intro v hv _; simp only [envAt]
          split_ifs
          · rfl
          · rfl
          · cases v <;> simp [isCallTableVar] at hv <;> rfl
        have h3 : (SymTerm.app2 (.carried 419 3 r2) (.var .tid) (.var (.iter 0))).evalVal (envAt eP 0 tv (k : ℤ)) MNegInf =
            (SymTerm.app2 (.carried 419 3 r2) (.var .tid) (.var (.iter 0))).evalVal (envAt env 0 tv (k : ℤ)) MNegInf := by
          simp only [SymTerm.evalVal, envAt, ↓reduceIte, reduceCtorEq, Option.bind_some]
          change eP (.carriedAt 419 3 r2 tv (k : ℤ)) = env (.carriedAt 419 3 r2 tv (k : ℤ))
          rw [henv (k : ℤ)]; simp only [Nat.cast_nonneg, ↓reduceIte]
          simp [eP, hs, hr]
        change (do let a ← (SymTerm.app2 (.readOf 0 428 0) (.var .tid) (.var (.iter 0))).evalVal (envAt eP 0 tv (k : ℤ)) MNegInf
                   let b ← (match f'.update with | .app3 _ _ vT _ => vT | _ => .unknown).evalVal (envAt eP 0 tv (k : ℤ)) MNegInf
                   let c ← (SymTerm.app2 (.carried 419 3 r2) (.var .tid) (.var (.iter 0))).evalVal (envAt eP 0 tv (k : ℤ)) MNegInf
                   (Fn3.ffma fMod .f32).evalVal a b c) =
               (do let a ← (SymTerm.app2 (.readOf 0 428 0) (.var .tid) (.var (.iter 0))).evalVal (envAt env 0 tv (k : ℤ)) MNegInf
                   let b ← (match f'.update with | .app3 _ _ vT _ => vT | _ => .unknown).evalVal (envAt env 0 tv (k : ℤ)) MNegInf
                   let c ← (SymTerm.app2 (.carried 419 3 r2) (.var .tid) (.var (.iter 0))).evalVal (envAt env 0 tv (k : ℤ)) MNegInf
                   (Fn3.ffma fMod .f32).evalVal a b c)
        rw [h1, h2, h3]
      rcases hf with rfl | rfl | rfl | rfl
      · exact hfold_step Numerics.fold_0 82 rfl rfl rfl rfl (fun _ => rfl) (fun k => hupd_eq_gen Numerics.fold_0 82 k rfl rfl rfl (fun _ => rfl) (symEq_eq (by decide)) (by decide))
      · exact hfold_step Numerics.fold_1 83 rfl rfl rfl rfl (fun _ => rfl) (fun k => hupd_eq_gen Numerics.fold_1 83 k rfl rfl rfl (fun _ => rfl) (symEq_eq (by decide)) (by decide))
      · exact hfold_step Numerics.fold_2 80 rfl rfl rfl rfl (fun _ => rfl) (fun k => hupd_eq_gen Numerics.fold_2 80 k rfl rfl rfl (fun _ => rfl) (symEq_eq (by decide)) (by decide))
      · exact hfold_step Numerics.fold_3 81 rfl rfl rfl rfl (fun _ => rfl) (fun k => hupd_eq_gen Numerics.fold_3 81 k rfl rfl rfl (fun _ => rfl) (symEq_eq (by decide)) (by decide))
  -- Apply `hAFV.write_values` to `w_0` (`j = 0`) at `cid = ⟨0, 0, 0⟩`, `t = 0`, `iter = 0`:
  have hgrid : InGrid LNegInf Structural.summary.ntid ⟨0, 0, 0⟩ 0 := ⟨by decide, by decide, by decide, by decide⟩
  have hcuts : Structural.summary.CutValSatisfies LNegInf MNegInf zeroCutVal := by
    intro c hc; simp [Structural.summary] at hc
  have cf := extract_coreFacts safeCombineAll_LNegInf launchFits_LNegInf pre_NegInf (by decide)
  have hguard0 : HoldsIn (cutIterEnv zeroCutVal LNegInf ⟨0, 0, 0⟩ 0 none 0) MNegInf (Structural.summary.writes[0]'(by decide)).guard := by
    have heq : (Structural.summary.writes[0]'(by decide)).guard = .app2 (.pbin .and) Numerics.t_71 Numerics.t_72 := symEq_eq (by decide)
    rw [heq]
    set envW := cutIterEnv zeroCutVal LNegInf ⟨0, 0, 0⟩ 0 none 0
    have ht71 : exactVal envW MNegInf Numerics.t_71 = some (.int 1) := by
      refine exactVal_of_evalPureIntOver (vval := fun v => if v == .tid then some 0 else none) (over := fun _ => none)
        (fun v z hv => by split_ifs at hv with h; cases hv; rw [beq_iff_eq.mp h]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv])
        (fun _ _ h => by cases h) (by decide)
    have hcta := eval_cta_ints (M₀ := MNegInf) (cuts := zeroCutVal) (t := 0) (env := envW) cf (by decide) (fun _ _ _ _ _ => rfl)
    have hg_ex : exactVal envW MNegInf (.app2 (.pbin .and) Numerics.t_71 Numerics.t_72) = some (.int 1) :=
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
      (exactVal_of_evalPureIntOver (M₀ := MNegInf) hv_all (fun _ _ h => by cases h)
        (by decide : evalPureIntOver vAll (fun _ => none) ((Structural.summary.writes[0]'(by decide)).elem.indices[0]'(by decide)) = some 0))
    have he1 := evalInt_of_exactVal_noMath (t := (Structural.summary.writes[0]'(by decide)).elem.indices[1]'(by decide)) (by decide)
      (exactVal_of_evalPureIntOver (M₀ := MNegInf) hv_all (fun _ _ h => by cases h)
        (by decide : evalPureIntOver vAll (fun _ => none) ((Structural.summary.writes[0]'(by decide)).elem.indices[1]'(by decide)) = some 0))
    have he2 := evalInt_of_exactVal_noMath (t := (Structural.summary.writes[0]'(by decide)).elem.indices[2]'(by decide)) (by decide)
      (exactVal_of_evalPureIntOver (M₀ := MNegInf) hv_all (fun _ _ h => by cases h)
        (by decide : evalPureIntOver vAll (fun _ => none) ((Structural.summary.writes[0]'(by decide)).elem.indices[2]'(by decide)) = some 0))
    have hlst : (Structural.summary.writes[0]'(by decide)).elem.indices =
        [(Structural.summary.writes[0]'(by decide)).elem.indices[0]'(by decide),
         (Structural.summary.writes[0]'(by decide)).elem.indices[1]'(by decide),
         (Structural.summary.writes[0]'(by decide)).elem.indices[2]'(by decide)] := rfl
    change List.mapM (evalInt envW MNegInf) (Structural.summary.writes[0]'(by decide)).elem.indices = some [0, 0, 0]
    rw [hlst, List.mapM_cons, he0, List.mapM_cons, he1, List.mapM_cons, he2]; rfl
  obtain ⟨v, hv, hcheck⟩ := hAFV.write_values 0 (by decide) LNegInf MNegInf szNegInf sNegInf iNegInf zeroCutVal env
    safeCombineAll_LNegInf launchFits_LNegInf memIntFits_MNegInf cellsDisjoint_MNegInf
    memSpec_pre_NegInf pre_NegInf hcuts ⟨0, 0, 0⟩ 0 0 hgrid rfl hguard0 hbase hruns
    _ rfl _ (by dsimp [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec]; rfl) [0, 0, 0] hidx0
  -- On `iNegInf` (all `softmax_lseaccum = ⊥`), `eval_t39_and_t40` proves `exactVal env MNegInf t_39 = some (.int 2139095040)` (`+∞`)!
  have ht39_top := (eval_t39_and_t40 (tv := 0) (kv := 0) cf safeCombineAll_LNegInf launchFits_LNegInf
    memIntFits_MNegInf memSpec_pre_NegInf pre_NegInf hcuts (by decide) (by decide) (by decide) (by decide) hbase hruns).1
  have hkeep_empty : ¬ (Finset.univ.filter (fun j : Fin szNegInf.Nsplit => iNegInf.softmax_lseaccum j ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ ⊥)).Nonempty := by
    rintro ⟨j, hj⟩; simp [iNegInf] at hj
  simp only [hkeep_empty, ↓reduceIte] at ht39_top
  have henv_eq : envAt env 0 ((0 : ℕ) : ℤ) 0 = env := by
    funext w; simp only [envAt]
    by_cases h1 : w = .tid
    · subst h1; rw [hbase .tid rfl]; simp [baseEnv, writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : w = .iter 0
      · subst h2; rw [hbase (.iter 0) rfl]; simp [baseEnv, writeBaseEnv, envAt]
      · simp [h2]
  rw [henv_eq] at ht39_top
  change exactVal env MNegInf Numerics.t_39 = some v at hv
  rw [ht39_top, Option.some.injEq] at hv; subst hv
  -- Check `hcheck` at `k = 0`, `e = ⟨0, 0, 0, ()⟩`: `target.decode (.int 2139095040) = some (.real ⊤)` vs spec `some (.real ⊥)`!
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

end FA_2.flash_fwd_splitkv_combine_kernel.d573306e14.Functional
