import FA3.FlashAttnBwdPreprocess.sm90_86c56b7081.Internal.Functional.Summary
import Reconstruct.FinalValue

/-! Standalone, decoupled, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`,
zero SMT, zero `sorryAx`, zero `native_decide`, zero `Structural/`, zero `Numerics/`)
Functional Correctness (`AllFinalValuesMathUnder`) proof for FA-3 `FlashAttnBwdPreprocess`
(sm90, `86c56b7081`, `kBlockM = 80`, `kHeadDim = 128`, `Clear_dQaccum = 1`, `Varlen = 0`), over `ℝ`.

Proves all 27 writes (`w_0..w_4` `dsoftmax_sum`, `w_5` `softmax_lse_log2`,
`w_6..w_25` `dq_accum` zero-clear, `w_26` `dq_semaphore` zero-clear)
under `SafePreprocess` (`sz.Lq + 80 < 2 ^ 31`, ensuring 32-bit `seqlen_q + 79` does not wrap).
Note: `softmax_lse_log2` uses `exactValMath` (reading standalone `fp32Log2e = 0x3fb8aa3b` as
`1 / log 2`, matching `Check.KernelToSpec.decodedConstant?`); the other 26 writes hold
identically under raw `exactVal`. -/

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
open _ZN7cutlass13device_kernelIN5flash22FlashAttnBwdPreprocessIN4cute5tupleIJNS3_1CILi80EEENS5_ILi128EEEEEENS_10bfloat16_tEfNS_4arch4Sm90ELb1ELb0EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_preprocess_kernel
  (FlashAttnBwdPreprocess_spec FlashAttnBwdPreprocess_In FlashAttnBwdPreprocess_State)

namespace FA_3.FlashAttnBwdPreprocess.«86c56b7081».Functional

/-- Non-wrapping launch size domain: `seqlen_q + 80 < 2 ^ 31` so 32-bit `seqlen_q + 79`
does not wrap signed `i32` (always satisfied by the host allocation `R * 128 < 2 ^ 31`). -/
def SafePreprocess (_L : Launch ℝ) (_M₀ : Mem ℝ) (sz : Sizes) : Prop :=
  sz.Lq + 80 < 2 ^ 31

section Proof

/-! ## 1. Pure Integer, Bitwise, `exactVal`, & `exactValMath` Helpers -/

private abbrev toExt (x : WithBot ℝ) : ExtReal ℝ := WithBot.map (fun y : ℝ => (y : WithTop ℝ)) x
private abbrev sb64 (L : Launch ℝ) (off : Nat) : ℤ := signedBits .w64 (paramInt L off .w64)

private theorem sb64_mod (L : Launch ℝ) (off : Nat) : sb64 L off % 2 ^ 64 = paramInt L off .w64 % 2 ^ 64 := by
  unfold sb64 signedBits; simp only [Width.bits]
  by_cases h : paramInt L off .w64 < 2 ^ (64 - 1)
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact Int.sub_emod_right ..

private theorem toSigned_of_lt {w : Width} {x : ℤ} (h : x < 2 ^ (w.bits - 1)) :
    toSigned w x = x := by
  unfold toSigned; simp [show ¬ (2 ^ (w.bits - 1) ≤ x) by omega]

private theorem signedBits_w32_of_lt {x : ℤ} (hlt : x < 2 ^ 31) :
    signedBits .w32 x = x := by
  unfold signedBits; simp only [Width.bits, show x < 2 ^ (32 - 1) by omega, ↓reduceIte]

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

private theorem toSigned_w32_mod (x : ℤ) : toSigned .w32 x % 2 ^ 32 = x % 2 ^ 32 := by
  unfold toSigned; simp only [Width.bits]
  by_cases h : 2 ^ (32 - 1) ≤ x
  · simp only [h, ↓reduceIte]; exact Int.sub_emod_right ..
  · simp only [h, ↓reduceIte]

private theorem toSigned_w64_mod (x : ℤ) : toSigned .w64 x % 2 ^ 64 = x % 2 ^ 64 := by
  unfold toSigned; simp only [Width.bits]
  by_cases h : 2 ^ (64 - 1) ≤ x
  · simp only [h, ↓reduceIte]; exact Int.sub_emod_right ..
  · simp only [h, ↓reduceIte]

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
    (hc : exactVal env M₀ c = some (.int z)) :
    exactVal env M₀ (.app3 (.madLo { basic := .s, width := .w32 }) a b c) =
      some (.int ((x * y + z) % 2 ^ 32)) := by
  unfold exactVal at ha hb hc ⊢
  rw [readExp_of_readsMath_false (t := .app3 (.madLo { basic := .s, width := .w32 }) a b c) rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, hb, hc, Option.bind_some,
    Fn3.evalVal, Fn3.isData, Bool.false_eq_true, ↓reduceIte, Fn3.eval, Width.bits, Option.map_some]

private theorem exactVal_pnot {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a : SymTerm} {x : ℤ} (ha : exactVal env M₀ a = some (.int x)) (hx : x = 0 ∨ x = 1) :
    exactVal env M₀ (.app1 .pnot a) = some (.int (if x = 0 then 1 else 0)) := by
  refine exactVal_app1_int rfl ha ?_
  rcases hx with rfl | rfl <;> decide

private theorem exactVal_pbin_and {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b : SymTerm} {xa xb : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) (hb : exactVal env M₀ b = some (.int xb))
    (hxa : xa = 0 ∨ xa = 1) (hxb : xb = 0 ∨ xb = 1) :
    exactVal env M₀ (.app2 (.pbin .and) a b) = some (.int (if xa = 1 ∧ xb = 1 then 1 else 0)) := by
  refine exactVal_app2_int rfl ha hb ?_
  rcases hxa with rfl | rfl <;> rcases hxb with rfl | rfl <;> decide

private theorem exactVal_pbin_or {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b : SymTerm} {xa xb : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) (hb : exactVal env M₀ b = some (.int xb))
    (hxa : xa = 0 ∨ xa = 1) (hxb : xb = 0 ∨ xb = 1) :
    exactVal env M₀ (.app2 (.pbin .or) a b) = some (.int (if xa = 1 ∨ xb = 1 then 1 else 0)) := by
  refine exactVal_app2_int rfl ha hb ?_
  rcases hxa with rfl | rfl <;> rcases hxb with rfl | rfl <;> decide

private theorem exactVal_and_b32_c {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a : SymTerm} {xa m : Nat}
    (ha : exactVal env M₀ a = some (.int xa)) (hxa : xa < 2 ^ 32) (hm : m < 2 ^ 32) :
    exactVal env M₀ (.app2 (.ibin .and { basic := .b, width := .w32 }) a (.const m)) =
      some (.int ((xa &&& m : Nat) : ℤ)) := by
  refine exactVal_app2_int rfl ha (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Option.map]
  simp only [Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
  have h1 : (xa : ℤ) % 2 ^ 32 = (xa : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hxa)
  have h2 : (m : ℤ) % 2 ^ 32 = (m : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hm)
  rw [h1, h2, Int.toNat_natCast, Int.toNat_natCast]
  have h3 : (xa &&& m : Nat) < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left hxa
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast h3)

private theorem exactVal_add_w64_mod {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {bas : Basic} {a b : SymTerm} {xa xb : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) (hb : exactVal env M₀ b = some (.int xb)) :
    exactVal env M₀ (.app2 (.ibin .add { basic := bas, width := .w64 }) a b) =
      some (.int ((xa + xb) % 2 ^ 64)) := by
  refine exactVal_app2_int rfl ha hb ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]
  cases bas <;> (simp only [reduceCtorEq, ↓reduceIte, Width.bits]; try rfl)
  congr 1; rw [Int.add_emod, toSigned_w64_mod, toSigned_w64_mod, ← Int.add_emod]

private theorem exactVal_mulLo_s64_mod {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {a b : SymTerm} {xa xb : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) (hb : exactVal env M₀ b = some (.int xb)) :
    exactVal env M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) a b) =
      some (.int ((xa * xb) % 2 ^ 64)) := by
  refine exactVal_app2_int rfl ha hb ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [↓reduceIte, Width.bits]
  congr 1; rw [Int.mul_emod, toSigned_w64_mod, toSigned_w64_mod, ← Int.mul_emod]

private theorem exactVal_shl_w64_1 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {bas : Basic} {a : SymTerm} {xa : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) :
    exactVal env M₀ (.app2 (.shl { basic := bas, width := .w64 }) a (.const 1)) =
      some (.int ((2 * xa) % 2 ^ 64)) := by
  refine exactVal_app2_int rfl ha (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, Width.bits]; norm_num; congr 1; ring

private theorem exactVal_shl_w64_2 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {bas : Basic} {a : SymTerm} {xa : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) :
    exactVal env M₀ (.app2 (.shl { basic := bas, width := .w64 }) a (.const 2)) =
      some (.int ((4 * xa) % 2 ^ 64)) := by
  refine exactVal_app2_int rfl ha (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, Width.bits]; norm_num; congr 1; ring

private theorem exactVal_cvt_w32_to_w64 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {s1 s2 : Bool} {a : SymTerm} {xa : ℤ}
    (h0 : 0 ≤ xa) (hlt : xa < 2 ^ 31)
    (ha : exactVal env M₀ a = some (.int xa)) :
    exactVal env M₀ (.app1 (.cvt s1 .w32 s2 .w64 .w64) a) = some (.int xa) := by
  refine exactVal_app1_int rfl ha ?_
  dsimp only [Fn1.eval]
  have h32 : xa % 2 ^ Width.w32.bits = xa := by simp [Width.bits]; omega
  have h64 : xa % 2 ^ Width.w64.bits = xa := by simp [Width.bits]; omega
  have hts : toSigned .w32 xa = xa := toSigned_of_lt (by simp [Width.bits]; omega)
  cases s1 <;> cases s2 <;> simp only [Bool.false_eq_true, ↓reduceIte, h32, h64, hts, ne_eq, not_true_eq_false, and_false, false_and]

private theorem exactVal_setp_s32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {c : Cmp}
    {a b : SymTerm} {xa xb : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) (hb : exactVal env M₀ b = some (.int xb))
    (ha0 : 0 ≤ xa) (ha31 : xa < 2 ^ 31) (hb0 : -(2 ^ 31) ≤ xb) (hb31 : xb < 2 ^ 31) :
    exactVal env M₀ (.app2 (.setp c { basic := .s, width := .w32 }) a b) =
      some (.int (if c.eval xa xb then 1 else 0)) := by
  refine exactVal_app2_int rfl ha hb ?_
  dsimp only [Fn2.eval, ITy.read]; simp only [↓reduceIte]
  rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
  have : toSigned .w32 xb = xb := by unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
  rw [this]

private theorem exactVal_setp_s32_mod {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {c : Cmp}
    {a b : SymTerm} {xa xb : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) (hb : exactVal env M₀ b = some (.int (xb % 2 ^ 32)))
    (ha0 : 0 ≤ xa) (ha31 : xa < 2 ^ 31) (hb0 : -(2 ^ 31) ≤ xb) (hb31 : xb < 2 ^ 31) :
    exactVal env M₀ (.app2 (.setp c { basic := .s, width := .w32 }) a b) =
      some (.int (if c.eval xa xb then 1 else 0)) := by
  refine exactVal_app2_int rfl ha hb ?_
  dsimp only [Fn2.eval, ITy.read]; simp only [↓reduceIte]
  rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
  have htsb : toSigned .w32 (xb % 2 ^ 32) = xb := by
    unfold toSigned; simp only [Width.bits]
    by_cases hnn : 0 ≤ xb
    · rw [Int.emod_eq_of_lt hnn (by omega)]; split_ifs <;> omega
    · have hm : xb % 2 ^ 32 = xb + 2 ^ 32 := by
        have h1 : xb % 2 ^ 32 = (xb + 2 ^ 32) % 2 ^ 32 := by rw [Int.add_emod_right]
        rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hm]; split_ifs <;> omega
  rw [htsb]

private def symEq : SymTerm → SymTerm → Bool
  | .const x, .const y => x == y
  | .var x, .var y => x == y
  | .app1 f a, .app1 g b => f == g && symEq a b
  | .app2 f a1 a2, .app2 g b1 b2 => f == g && symEq a1 b1 && symEq a2 b2
  | .app3 f a1 a2 a3, .app3 g b1 b2 b3 => f == g && symEq a1 b1 && symEq a2 b2 && symEq a3 b3
  | .unknown, .unknown => true
  | _, _ => false

private theorem symEq_eq : ∀ {a b : SymTerm}, symEq a b = true → a = b
  | .const _, .const _, h => by simp [symEq] at h; rw [h]
  | .var _, .var _, h => by simp [symEq] at h; rw [h]
  | .app1 _ _, .app1 _ _, h => by simp only [symEq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, symEq_eq h.2]
  | .app2 _ _ _, .app2 _ _ _, h => by simp only [symEq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1, symEq_eq h.1.2, symEq_eq h.2]
  | .app3 _ _ _ _, .app3 _ _ _ _, h => by simp only [symEq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1.1.1, symEq_eq h.1.1.2, symEq_eq h.1.2, symEq_eq h.2]
  | .unknown, .unknown, _ => rfl
  | .const _, .var _, h | .const _, .app1 .., h | .const _, .app2 .., h | .const _, .app3 .., h | .const _, .unknown, h
  | .var _, .const _, h | .var _, .app1 .., h | .var _, .app2 .., h | .var _, .app3 .., h | .var _, .unknown, h
  | .app1 .., .const _, h | .app1 .., .var _, h | .app1 .., .app2 .., h | .app1 .., .app3 .., h | .app1 .., .unknown, h
  | .app2 .., .const _, h | .app2 .., .var _, h | .app2 .., .app1 .., h | .app2 .., .app3 .., h | .app2 .., .unknown, h
  | .app3 .., .const _, h | .app3 .., .var _, h | .app3 .., .app1 .., h | .app3 .., .app2 .., h | .app3 .., .unknown, h
  | .unknown, .const _, h | .unknown, .var _, h | .unknown, .app1 .., h | .unknown, .app2 .., h | .unknown, .app3 .., h => by
    simp [symEq] at h

private theorem ofBits_fp32_two : FP.ofBits (𝕜 := ℝ) .fp32 1073741824 = some ((2 : ℝ) : ExtReal ℝ) := by
  unfold FP.ofBits FloatBits.decode FloatBits.width FP.negInf FP.posInf
  norm_num [Spec.Numerics.FloatFormat.fp32]

private theorem exactVal_log_two (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (m : FMods) :
    (SymTerm.app1 (.fun1 .log m .f32) (.const 1073741824)).evalVal env M₀ =
      some (.num .fp32 ((Real.log 2 : ℝ) : ExtReal ℝ)) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some,
    PtxSem.Symbolic.Reconstruct.Bridge.Fn1.evalVal_fun1 M₀ .log m .f32 rfl,
    FP.scalar, FTy.packed, FTy.fmt, Bool.false_eq_true, ↓reduceIte,
    FP.ofVal, ofBits_fp32_two, FP.un, Spec.log, show (0 : ℝ) < 2 by norm_num, Option.map_some]

private theorem evalVal_div_log2 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {x : SymTerm} {m : FMods} (hsat : m.sat = false)
    {vx : Val ℝ} {xr : ExtReal ℝ}
    (hx : x.evalVal env M₀ = some vx) (hxr : FP.ofVal .fp32 vx = some xr) :
    (SymTerm.app2 (.fbin .div m .f32) x (.app1 (.fun1 .log m .f32) (.const 1073741824))).evalVal env M₀ =
      (FP.div xr ((Real.log 2 : ℝ) : ExtReal ℝ)).map (.num .fp32) := by
  have hlog : (SymTerm.app1 (.fun1 .log m .f32) (.const 1073741824)).evalVal env M₀ =
      some (.num .fp32 ((Real.log 2 : ℝ) : ExtReal ℝ)) := exactVal_log_two env M₀ m
  change (x.evalVal env M₀).bind (fun vx' =>
    ((SymTerm.app1 (.fun1 .log m .f32) (.const 1073741824)).evalVal env M₀).bind (fun vy' =>
      Fn2.evalVal env M₀ (.fbin .div m .f32) vx' vy')) = _
  rw [hx, hlog, Option.bind_some, Option.bind_some,
    PtxSem.Symbolic.Reconstruct.Bridge.Fn2.evalVal_fbin_nosat env M₀ .div m hsat .f32 rfl]
  simp only [FP.scalar, FTy.packed, FTy.fmt, Bool.false_eq_true, ↓reduceIte, hxr, Option.bind_some]
  simp only [FP.ofVal, ↓reduceIte, Option.bind_some, FP.bin]

private theorem evalVal_selp_one {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {c a b : SymTerm} {va : Val ℝ}
    (hc : c.evalVal env M₀ = some (.int 1)) (ha : a.evalVal env M₀ = some va) :
    (SymTerm.app3 .selp c a b).evalVal env M₀ = some va := by
  change (c.evalVal env M₀).bind (fun vc =>
    if vc = .int 1 then a.evalVal env M₀ else b.evalVal env M₀) = some va
  rw [hc, Option.bind_some, if_pos rfl, ha]

private theorem evalVal_selp_zero {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {c a b : SymTerm} {vb : Val ℝ}
    (hc : c.evalVal env M₀ = some (.int 0)) (hb : b.evalVal env M₀ = some vb) :
    (SymTerm.app3 .selp c a b).evalVal env M₀ = some vb := by
  change (c.evalVal env M₀).bind (fun vc =>
    if vc = .int 1 then a.evalVal env M₀ else b.evalVal env M₀) = some vb
  rw [hc, Option.bind_some, if_neg (by decide), hb]

/-! ## 2. `CoreFacts` & Spec Input Extraction (`O`, `dO`, `softmax_lse`) -/

private structure CoreFacts (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes)
    (i : FlashAttnBwdPreprocess_In ℝ sz.B sz.H sz.Dv sz.Lq) : Prop where
  hL_ntid   : L.ntid = some ⟨256, 1, 1⟩
  hgx       : L.nctaid.x = sz.NM
  hgy       : L.nctaid.y = sz.H
  hgz       : L.nctaid.z = sz.B
  hNM_eq    : sz.NM = (sz.Lq + 79) / 80
  hR_eq     : sz.R = sz.NM * 80
  hD_eq     : sz.D = 128
  hDv_pos   : 0 < sz.Dv
  hDv_le    : sz.Dv ≤ 128
  hDv_mod8  : sz.Dv % 8 = 0
  hLq_safe  : sz.Lq + 80 < 2 ^ 31
  hB_lt     : sz.B < 2 ^ 16
  hH_lt     : sz.H < 2 ^ 16
  hclear    : i.Clear_dQaccum = true
  hseqq     : ∀ b : Fin sz.B, i.seqlen_q b = sz.Lq
  hload_8   : MemRead.load L.param 8 .w32 = some (.int (sz.Lq : ℤ))
  hload_12  : MemRead.load L.param 12 .w32 = some (.int (sz.Dv : ℤ))
  hload_208 : MemRead.load L.param 208 .w32 = some (.int (sz.B : ℤ))
  hload_0   : MemRead.load L.param 0 .w64 = some (.int (paramInt L 0 .w64))
  hload_24  : MemRead.load L.param 24 .w64 = some (.int (paramInt L 24 .w64))
  hload_32  : MemRead.load L.param 32 .w64 = some (.int (paramInt L 32 .w64))
  hload_40  : MemRead.load L.param 40 .w64 = some (.int (paramInt L 40 .w64))
  hload_48  : MemRead.load L.param 48 .w64 = some (.int (paramInt L 48 .w64))
  hload_56  : MemRead.load L.param 56 .w64 = some (.int (paramInt L 56 .w64))
  hload_64  : MemRead.load L.param 64 .w64 = some (.int (paramInt L 64 .w64))
  hload_72  : MemRead.load L.param 72 .w64 = some (.int (paramInt L 72 .w64))
  hload_120 : MemRead.load L.param 120 .w64 = some (.int (paramInt L 120 .w64))
  hload_128 : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hload_136 : MemRead.load L.param 136 .w64 = some (.int (paramInt L 136 .w64))
  hload_216 : MemRead.load L.param 216 .w64 = some (.int (paramInt L 216 .w64))
  hp0_mod16 : paramInt L 0 .w64 % 16 = 0
  hp48_mod16 : paramInt L 48 .w64 % 16 = 0
  hsb24_mod8 : sb64 L 24 % 8 = 0
  hsb32_mod8 : sb64 L 32 % 8 = 0
  hsb40_mod8 : sb64 L 40 % 8 = 0
  hsb56_mod8 : sb64 L 56 % 8 = 0
  hsb64_mod8 : sb64 L 64 % 8 = 0
  hsb72_mod8 : sb64 L 72 % 8 = 0
  h216_0    : 0 ≤ paramInt L 216 .w64
  h216_64   : paramInt L 216 .w64 < 2 ^ 64
  h_o_load  : ∀ (b : Fin sz.B) (row : Fin sz.Lq) (h : Fin sz.H) (d : Fin sz.Dv),
    let addr := paramInt L 0 .w64 + 2 * ((b : ℤ) * sb64 L 40 + (row : ℤ) * sb64 L 24 + (h : ℤ) * sb64 L 32 + (d : ℤ))
    0 ≤ addr ∧ addr + 2 ≤ 2 ^ 64 ∧
    MemRead.load M₀ addr.toNat .w16 = some (.num .bf16 (i.o b row h d : ExtReal ℝ))
  h_do_load : ∀ (b : Fin sz.B) (row : Fin sz.Lq) (h : Fin sz.H) (d : Fin sz.Dv),
    let addr := paramInt L 48 .w64 + 2 * ((b : ℤ) * sb64 L 72 + (row : ℤ) * sb64 L 56 + (h : ℤ) * sb64 L 64 + (d : ℤ))
    0 ≤ addr ∧ addr + 2 ≤ 2 ^ 64 ∧
    MemRead.load M₀ addr.toNat .w16 = some (.num .bf16 (i.dout b row h d : ExtReal ℝ))
  h_lse_load : ∀ (b : Fin sz.B) (h : Fin sz.H) (row : Fin sz.Lq),
    let addr := paramInt L 120 .w64 + 4 * ((row : ℤ) + (h : ℤ) * sb64 L 128 + (b : ℤ) * sb64 L 136)
    0 ≤ addr ∧ addr + 4 ≤ 2 ^ 64 ∧
    ∃ vl : Val ℝ, MemRead.load M₀ addr.toNat .w32 = some vl ∧ FP.ofVal .fp32 vl = some (toExt (i.softmax_lse b h row))

private theorem toStr_sO0 : ((Layout.Expr.var "shape_O").get (Layout.Expr.lit 0)).toString = "shape_O[0]" := rfl
private theorem toStr_sO1 : ((Layout.Expr.var "shape_O").get (Layout.Expr.lit 1)).toString = "shape_O[1]" := rfl
private theorem toStr_sO2 : ((Layout.Expr.var "shape_O").get (Layout.Expr.lit 2)).toString = "shape_O[2]" := rfl
private theorem toStr_sO3 : ((Layout.Expr.var "shape_O").get (Layout.Expr.lit 3)).toString = "shape_O[3]" := rfl
private theorem toStr_stO0 : ((Layout.Expr.var "stride_O").get (Layout.Expr.lit 0)).toString = "stride_O[0]" := rfl
private theorem toStr_stO2 : ((Layout.Expr.var "stride_O").get (Layout.Expr.lit 2)).toString = "stride_O[2]" := rfl
private theorem toStr_stO3 : ((Layout.Expr.var "stride_O").get (Layout.Expr.lit 3)).toString = "stride_O[3]" := rfl
private theorem toStr_stdO0 : ((Layout.Expr.var "stride_dO").get (Layout.Expr.lit 0)).toString = "stride_dO[0]" := rfl
private theorem toStr_stdO2 : ((Layout.Expr.var "stride_dO").get (Layout.Expr.lit 2)).toString = "stride_dO[2]" := rfl
private theorem toStr_stdO3 : ((Layout.Expr.var "stride_dO").get (Layout.Expr.lit 3)).toString = "stride_dO[3]" := rfl
private theorem toStr_stLSE1 : ((Layout.Expr.var "stride_LSE").get (Layout.Expr.lit 1)).toString = "stride_LSE[1]" := rfl
private theorem toStr_stLSE2 : ((Layout.Expr.var "stride_LSE").get (Layout.Expr.lit 2)).toString = "stride_LSE[2]" := rfl
private theorem toStr_sdq0 : ((Layout.Expr.var "shape_dQaccum").get (Layout.Expr.lit 0)).toString = "shape_dQaccum[0]" := rfl
private theorem toStr_sdq1 : ((Layout.Expr.var "shape_dQaccum").get (Layout.Expr.lit 1)).toString = "shape_dQaccum[1]" := rfl
private theorem toStr_sdq2 : ((Layout.Expr.var "shape_dQaccum").get (Layout.Expr.lit 2)).toString = "shape_dQaccum[2]" := rfl
private theorem toStr_sdq3 : ((Layout.Expr.var "shape_dQaccum").get (Layout.Expr.lit 3)).toString = "shape_dQaccum[3]" := rfl

set_option maxHeartbeats 1200000 in
private theorem extract_bf16_w16_o {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : FlashAttnBwdPreprocess_In ℝ sz.B sz.H sz.Dv sz.Lq}
    (hvim : ViewsInMemory ((memSpec (𝕜 := ℝ)).spec sz) params binding L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀)
    (hp224_m : MemRead.intAt? L.param 224 .w64 = some 0)
    (hp0_m : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64))
    (hp24_m : MemRead.intAt? L.param 24 .w64 = some (paramInt L 24 .w64))
    (hp32_m : MemRead.intAt? L.param 32 .w64 = some (paramInt L 32 .w64))
    (hp40_m : MemRead.intAt? L.param 40 .w64 = some (paramInt L 40 .w64))
    (b : Fin sz.B) (row : Fin sz.Lq) (h : Fin sz.H) (d : Fin sz.Dv) :
    let addr := paramInt L 0 .w64 + 2 * ((b : ℤ) * sb64 L 40 + (row : ℤ) * sb64 L 24 + (h : ℤ) * sb64 L 32 + (d : ℤ))
    0 ≤ addr ∧ addr + 2 ≤ 2 ^ 64 ∧
    MemRead.load M₀ addr.toNat .w16 = some (.num .bf16 (i.o b row h d : ExtReal ℝ)) := by
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, FlashAttnBwdPreprocess_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre hvim
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons] at hLow
  have hraw := hLow.1 ⟨b, row, h, d, ()⟩
  clear hLow
  have hmem_o := (hvim _ rfl).1 _ (List.mem_cons_self ..) _ rfl ⟨b, row, h, d, ()⟩
  clear hvim
  dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
    Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα] at hmem_o
  lowered_simp [toStr_stO0, toStr_stO2, toStr_stO3, binding, List.lookup,
    ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hp224_m, hp0_m, hp24_m, hp32_m, hp40_m,
    SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.bf16] at hmem_o
  have haddr_eq : paramInt L 0 .w64 + ((b : ℤ) * sb64 L 40 + (row : ℤ) * sb64 L 24 +
      (h : ℤ) * sb64 L 32 + (d : ℤ)) * 2 =
      paramInt L 0 .w64 + 2 * ((b : ℤ) * sb64 L 40 + (row : ℤ) * sb64 L 24 + (h : ℤ) * sb64 L 32 + (d : ℤ)) := by ring
  have hbnds := hmem_o _ (.float .bf16) .w16 rfl rfl
  simp only [Width.bytes] at hbnds
  rw [haddr_eq] at hbnds
  refine ⟨hbnds.1, hbnds.2, ?_⟩
  have hnn : ¬ (paramInt L 0 .w64 + 2 * ((b : ℤ) * sb64 L 40 + (row : ℤ) * sb64 L 24 + (h : ℤ) * sb64 L 32 + (d : ℤ)) < 0) := by omega
  simp only [Spec.Lowering.read, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
    Spec.Shape.at, Spec.Lowering.tensor_nil, cast_eq, Option.map_some, deref] at hraw
  lowered_simp [toStr_stO0, toStr_stO2, toStr_stO3, binding, List.lookup, Option.isSome_some, ↓reduceIte, true_and,
    ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hp224_m, hp0_m, hp24_m, hp32_m, hp40_m, haddr_eq, hnn,
    SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.bf16] at hraw
  exact hraw

set_option maxHeartbeats 1200000 in
private theorem extract_bf16_w16_dout {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : FlashAttnBwdPreprocess_In ℝ sz.B sz.H sz.Dv sz.Lq}
    (hvim : ViewsInMemory ((memSpec (𝕜 := ℝ)).spec sz) params binding L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀)
    (hp224_m : MemRead.intAt? L.param 224 .w64 = some 0)
    (hp48_m : MemRead.intAt? L.param 48 .w64 = some (paramInt L 48 .w64))
    (hp56_m : MemRead.intAt? L.param 56 .w64 = some (paramInt L 56 .w64))
    (hp64_m : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64))
    (hp72_m : MemRead.intAt? L.param 72 .w64 = some (paramInt L 72 .w64))
    (b : Fin sz.B) (row : Fin sz.Lq) (h : Fin sz.H) (d : Fin sz.Dv) :
    let addr := paramInt L 48 .w64 + 2 * ((b : ℤ) * sb64 L 72 + (row : ℤ) * sb64 L 56 + (h : ℤ) * sb64 L 64 + (d : ℤ))
    0 ≤ addr ∧ addr + 2 ≤ 2 ^ 64 ∧
    MemRead.load M₀ addr.toNat .w16 = some (.num .bf16 (i.dout b row h d : ExtReal ℝ)) := by
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, FlashAttnBwdPreprocess_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre hvim
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons] at hLow
  have hraw := hLow.2.1 ⟨b, row, h, d, ()⟩
  clear hLow
  have hmem_do := (hvim _ rfl).1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ rfl ⟨b, row, h, d, ()⟩
  clear hvim
  dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
    Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα] at hmem_do
  lowered_simp [toStr_stdO0, toStr_stdO2, toStr_stdO3, binding, List.lookup,
    ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hp224_m, hp48_m, hp56_m, hp64_m, hp72_m,
    SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.bf16] at hmem_do
  have haddr_eq : paramInt L 48 .w64 + ((b : ℤ) * sb64 L 72 + (row : ℤ) * sb64 L 56 +
      (h : ℤ) * sb64 L 64 + (d : ℤ)) * 2 =
      paramInt L 48 .w64 + 2 * ((b : ℤ) * sb64 L 72 + (row : ℤ) * sb64 L 56 + (h : ℤ) * sb64 L 64 + (d : ℤ)) := by ring
  have hbnds := hmem_do _ (.float .bf16) .w16 rfl rfl
  simp only [Width.bytes] at hbnds
  rw [haddr_eq] at hbnds
  refine ⟨hbnds.1, hbnds.2, ?_⟩
  have hnn : ¬ (paramInt L 48 .w64 + 2 * ((b : ℤ) * sb64 L 72 + (row : ℤ) * sb64 L 56 + (h : ℤ) * sb64 L 64 + (d : ℤ)) < 0) := by omega
  simp only [Spec.Lowering.read, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
    Spec.Shape.at, Spec.Lowering.tensor_nil, cast_eq, Option.map_some, deref] at hraw
  lowered_simp [toStr_stdO0, toStr_stdO2, toStr_stdO3, binding, List.lookup, Option.isSome_some, ↓reduceIte, true_and,
    ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hp224_m, hp48_m, hp56_m, hp64_m, hp72_m, haddr_eq, hnn,
    SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.bf16] at hraw
  exact hraw

set_option maxHeartbeats 1200000 in
private theorem extract_lse_w32 {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : FlashAttnBwdPreprocess_In ℝ sz.B sz.H sz.Dv sz.Lq}
    (hvim : ViewsInMemory ((memSpec (𝕜 := ℝ)).spec sz) params binding L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀)
    (hp224_m : MemRead.intAt? L.param 224 .w64 = some 0)
    (hp120_m : MemRead.intAt? L.param 120 .w64 = some (paramInt L 120 .w64))
    (hp128_m : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64))
    (hp136_m : MemRead.intAt? L.param 136 .w64 = some (paramInt L 136 .w64))
    (b : Fin sz.B) (h : Fin sz.H) (row : Fin sz.Lq) :
    let addr := paramInt L 120 .w64 + 4 * ((row : ℤ) + (h : ℤ) * sb64 L 128 + (b : ℤ) * sb64 L 136)
    0 ≤ addr ∧ addr + 4 ≤ 2 ^ 64 ∧
    ∃ vl : Val ℝ, MemRead.load M₀ addr.toNat .w32 = some vl ∧ FP.ofVal .fp32 vl = some (toExt (i.softmax_lse b h row)) := by
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, FlashAttnBwdPreprocess_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre hvim
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons] at hLow
  have hraw := hLow.2.2.1 ⟨b, h, row, ()⟩
  clear hLow
  have hmem_lse := (hvim _ rfl).1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _ rfl ⟨b, h, row, ()⟩
  clear hvim
  dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
    Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα] at hmem_lse
  lowered_simp [toStr_stLSE1, toStr_stLSE2, binding, List.lookup, Option.isSome_some, ↓reduceIte, true_and,
    ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hp224_m, hp120_m, hp128_m, hp136_m,
    SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.fp32] at hmem_lse
  have haddr_eq : paramInt L 120 .w64 + ((row : ℤ) + (h : ℤ) * sb64 L 128 + (b : ℤ) * sb64 L 136) * 4 =
      paramInt L 120 .w64 + 4 * ((row : ℤ) + (h : ℤ) * sb64 L 128 + (b : ℤ) * sb64 L 136) := by ring
  have hbnds := hmem_lse _ _ .w32 ⟨rfl, rfl⟩ rfl
  simp only [Width.bytes] at hbnds
  rw [haddr_eq] at hbnds
  refine ⟨hbnds.1, hbnds.2, ?_⟩
  have hnn : ¬ (paramInt L 120 .w64 + 4 * ((row : ℤ) + (h : ℤ) * sb64 L 128 + (b : ℤ) * sb64 L 136) < 0) := by omega
  simp only [Spec.Lowering.read, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
    Spec.Shape.at, Spec.Lowering.tensor_nil, cast_eq, Option.map_some, deref] at hraw
  lowered_simp [toStr_stLSE1, toStr_stLSE2, binding, List.lookup, Option.isSome_some, ↓reduceIte, true_and,
    ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hp224_m, hp120_m, hp128_m, hp136_m, haddr_eq, hnn,
    SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.fp32] at hraw
  refine ⟨.num .fp32 (WithBot.map (fun y : ℝ => (y : WithTop ℝ)) (i.softmax_lse b h row)), hraw, ?_⟩
  cases i.softmax_lse b h row <;> rfl

set_option maxHeartbeats 2500000 in
private theorem extract_coreFacts {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : FlashAttnBwdPreprocess_In ℝ sz.B sz.H sz.Dv sz.Lq}
    (hsafe : SafePreprocess L M₀ sz)
    (hL : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (hspec : (memSpec (𝕜 := ℝ)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀) :
    CoreFacts L M₀ sz i := by
  have hpre_orig := hpre
  have hvim : ViewsInMemory ((memSpec (𝕜 := ℝ)).spec sz) params binding L M₀ := (hspec.2.2.2.2.2 sz s i hpre).1
  have p8   := hL.intParam_facts (off := 8)   (w := .w32) (by decide) (by decide)
  have p12  := hL.intParam_facts (off := 12)  (w := .w32) (by decide) (by decide)
  have p208 := hL.intParam_facts (off := 208) (w := .w32) (by decide) (by decide)
  have p0   := hL.intParam_facts (off := 0)   (w := .w64) (by decide) (by decide)
  have p24  := hL.intParam_facts (off := 24)  (w := .w64) (by decide) (by decide)
  have p32  := hL.intParam_facts (off := 32)  (w := .w64) (by decide) (by decide)
  have p40  := hL.intParam_facts (off := 40)  (w := .w64) (by decide) (by decide)
  have p48  := hL.intParam_facts (off := 48)  (w := .w64) (by decide) (by decide)
  have p56  := hL.intParam_facts (off := 56)  (w := .w64) (by decide) (by decide)
  have p64  := hL.intParam_facts (off := 64)  (w := .w64) (by decide) (by decide)
  have p72  := hL.intParam_facts (off := 72)  (w := .w64) (by decide) (by decide)
  have p120 := hL.intParam_facts (off := 120) (w := .w64) (by decide) (by decide)
  have p128 := hL.intParam_facts (off := 128) (w := .w64) (by decide) (by decide)
  have p136 := hL.intParam_facts (off := 136) (w := .w64) (by decide) (by decide)
  have p216 := hL.intParam_facts (off := 216) (w := .w64) (by decide) (by decide)
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, FlashAttnBwdPreprocess_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.forall_mem_nil, and_true] at hLow
  obtain ⟨_, _, _, h_seqq_raw, _, _, _, _, _, _, h_cl_raw, h_varlen_raw,
    h_align_raw, h_dvpos_raw, h_dvle_raw, h_smod8_raw, _,
    h_B_raw, h_H_raw, h_Dv_raw, h_D_raw, h_Lq_raw, h_R_raw, h_NM_raw, h_dqsh_raw, h_grid_raw, _⟩ := hLow
  have hclear : i.Clear_dQaccum = true := by
    have h1 := h_cl_raw ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at h1
    cases hcl : i.Clear_dQaccum <;> simp [hcl] at h1 ⊢
  have hvarlen : MemRead.intAt? L.param 224 .w64 = some 0 ∧ MemRead.intAt? L.param 232 .w64 = some 0 := by
    have h1 := h_varlen_raw ()
    cases h224 : MemRead.intAt? L.param 224 .w64 with
    | none => lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h224] at h1
    | some v224 =>
      cases h232 : MemRead.intAt? L.param 232 .w64 with
      | none => lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h224, h232] at h1
      | some v232 =>
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h224, h232] at h1
        exact ⟨by congr 1; omega, by congr 1; omega⟩
  have hp224_m : MemRead.intAt? L.param 224 .w64 = some 0 := hvarlen.1
  have hp232_m : MemRead.intAt? L.param 232 .w64 = some 0 := hvarlen.2
  have hB_eq : paramInt L 208 .w32 = (sz.B : ℤ) := by
    have h1 := h_B_raw ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p208.2.1] at h1
    exact (signedBits_eq_of_nonneg p208.2.2.1 p208.2.2.2 (Nat.cast_nonneg _) h1).2
  have hH_raw_ev : ∃ v16, MemRead.intAt? L.param 16 .w32 = some v16 ∧ signedBits .w32 v16 = (sz.H : ℤ) := by
    have h1 := h_H_raw ()
    cases h16 : MemRead.intAt? L.param 16 .w32 with
    | none => lowered_simp [toStr_sO2, binding, List.lookup, Option.isSome_some, true_and, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h16] at h1
    | some v16 =>
      lowered_simp [toStr_sO2, binding, List.lookup, Option.isSome_some, true_and, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h16] at h1
      exact ⟨v16, rfl, h1⟩
  obtain ⟨v16, hp16_m, hs16⟩ := hH_raw_ev
  have hDv_eq : paramInt L 12 .w32 = (sz.Dv : ℤ) := by
    have h1 := h_Dv_raw ()
    lowered_simp [toStr_sO1, binding, List.lookup, Option.isSome_some, true_and, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p12.2.1] at h1
    exact (signedBits_eq_of_nonneg p12.2.2.1 p12.2.2.2 (Nat.cast_nonneg _) h1).2
  have hD_eq : sz.D = 128 := by
    have h1 := h_D_raw ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at h1
    omega
  have hLq_eq : paramInt L 8 .w32 = (sz.Lq : ℤ) := by
    have h1 := h_Lq_raw ()
    lowered_simp [toStr_sO0, binding, List.lookup, Option.isSome_some, true_and, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p8.2.1] at h1
    exact (signedBits_eq_of_nonneg p8.2.2.1 p8.2.2.2 (Nat.cast_nonneg _) h1).2
  have hs8 : signedBits .w32 (paramInt L 8 .w32) = (sz.Lq : ℤ) := by
    rw [hLq_eq]; exact signedBits_w32_of_lt (by unfold SafePreprocess at hsafe; omega)
  have hs12 : signedBits .w32 (paramInt L 12 .w32) = (sz.Dv : ℤ) := by
    have h1 := h_Dv_raw ()
    lowered_simp [toStr_sO1, binding, List.lookup, Option.isSome_some, true_and, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p12.2.1] at h1
    exact h1
  have hs208 : signedBits .w32 (paramInt L 208 .w32) = (sz.B : ℤ) := by
    have h1 := h_B_raw ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p208.2.1] at h1
    exact h1
  have hNM_eq : sz.NM = (sz.Lq + 79) / 80 := by
    have h1 := h_NM_raw ()
    lowered_simp [toStr_sO0, binding, List.lookup, Option.isSome_some, true_and, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p8.2.1, hs8] at h1
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at h1
    omega
  have hR_eq : sz.R = sz.NM * 80 := by
    have h1 := h_R_raw ()
    have h2 := h_dqsh_raw ()
    cases h176 : MemRead.intAt? L.param 176 .w32 with
    | none => lowered_simp [toStr_sdq0, binding, List.lookup, Option.isSome_some, true_and, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h176] at h1
    | some v176 =>
      lowered_simp [toStr_sdq0, binding, List.lookup, Option.isSome_some, true_and, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h176] at h1
      have hsh_raw : signedBits .w32 v176 = ((sz.Lq : ℤ) + 80 - 1).tdiv 80 * 80 * 128 := by
        cases h180 : MemRead.intAt? L.param 180 .w32 with
        | none =>
          lowered_simp [toStr_sdq0, toStr_sdq1, toStr_sdq2, toStr_sdq3, toStr_sO0, toStr_sO2, toStr_sO3,
            binding, List.lookup, Option.isSome_some, true_and, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
            h176, h180, hp16_m, p208.2.1, p8.2.1, hs8] at h2
        | some v180 =>
          cases h184 : MemRead.intAt? L.param 184 .w32 with
          | none =>
            lowered_simp [toStr_sdq0, toStr_sdq1, toStr_sdq2, toStr_sdq3, toStr_sO0, toStr_sO2, toStr_sO3,
              binding, List.lookup, Option.isSome_some, true_and, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
              h176, h180, h184, hp16_m, p208.2.1, p8.2.1, hs8] at h2
          | some v184 =>
            cases h20 : MemRead.intAt? L.param 20 .w32 with
            | none =>
              lowered_simp [toStr_sdq0, toStr_sdq1, toStr_sdq2, toStr_sdq3, toStr_sO0, toStr_sO2, toStr_sO3,
                binding, List.lookup, Option.isSome_some, true_and, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
                h176, h180, h184, h20, hp16_m, p208.2.1, p8.2.1, hs8] at h2
            | some v20 =>
              lowered_simp [toStr_sdq0, toStr_sdq1, toStr_sdq2, toStr_sdq3, toStr_sO0, toStr_sO2, toStr_sO3,
                binding, List.lookup, Option.isSome_some, true_and, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
                h176, h180, h184, h20, hp16_m, p208.2.1, p8.2.1, hs8] at h2
              exact h2.1
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at hsh_raw
      rw [hsh_raw, Int.tdiv_eq_ediv_of_nonneg (by omega)] at h1
      omega
  have hgrid : L.nctaid.x = sz.NM ∧ L.nctaid.y = sz.H ∧ L.nctaid.z = sz.B := by
    have hg0 := h_grid_raw ⟨⟨0, by decide⟩, ()⟩
    have hg1 := h_grid_raw ⟨⟨1, by decide⟩, ()⟩
    have hg2 := h_grid_raw ⟨⟨2, by decide⟩, ()⟩
    lowered_simp [toStr_sO0, binding, List.lookup, Option.isSome_some, true_and, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p8.2.1, hs8] at hg0
    lowered_simp [toStr_sO2, binding, List.lookup, Option.isSome_some, true_and, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp16_m, hs16] at hg1
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p208.2.1, hs208] at hg2
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at hg0
    omega
  have hDv_pos : 0 < sz.Dv := by
    have h1 := h_dvpos_raw ()
    lowered_simp [toStr_sO1, binding, List.lookup, Option.isSome_some, true_and, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p12.2.1, hs12] at h1
    omega
  have hDv_le : sz.Dv ≤ 128 := by
    have h1 := h_dvle_raw ()
    lowered_simp [toStr_sO1, binding, List.lookup, Option.isSome_some, true_and, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p12.2.1, hs12] at h1
    omega
  have halign : paramInt L 0 .w64 % 16 = 0 ∧ paramInt L 48 .w64 % 16 = 0 ∧ sz.Dv % 8 = 0 := by
    have h1 := h_align_raw ()
    lowered_simp [toStr_sO1, binding, List.lookup, Option.isSome_some, true_and, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      p0.2.1, p48.2.1, p12.2.1, hs12] at h1
    exact ⟨Int.emod_eq_zero_of_dvd h1.1, Int.emod_eq_zero_of_dvd h1.2.1, by have := Int.emod_eq_zero_of_dvd h1.2.2; omega⟩
  have hsmod8 : sb64 L 24 % 8 = 0 ∧ sb64 L 32 % 8 = 0 ∧ sb64 L 40 % 8 = 0 ∧
      sb64 L 56 % 8 = 0 ∧ sb64 L 64 % 8 = 0 ∧ sb64 L 72 % 8 = 0 := by
    have h1 := h_smod8_raw ()
    lowered_simp [toStr_stO0, toStr_stO2, toStr_stO3, toStr_stdO0, toStr_stdO2, toStr_stdO3, binding, List.lookup, Option.isSome_some, true_and,
      ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      p24.2.1, p32.2.1, p40.2.1, p56.2.1, p64.2.1, p72.2.1] at h1
    exact ⟨Int.emod_eq_zero_of_dvd h1.1, Int.emod_eq_zero_of_dvd h1.2.1,
           Int.emod_eq_zero_of_dvd h1.2.2.1, Int.emod_eq_zero_of_dvd h1.2.2.2.1,
           Int.emod_eq_zero_of_dvd h1.2.2.2.2.1, Int.emod_eq_zero_of_dvd h1.2.2.2.2.2⟩
  have hseqq : ∀ b : Fin sz.B, i.seqlen_q b = sz.Lq := by
    intro b
    have h1 := h_seqq_raw ⟨b, ()⟩
    lowered_simp [toStr_sO0, binding, List.lookup, Option.isSome_some, ↓reduceIte, true_and, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      hp224_m, hp232_m, p8.2.1, hs8] at h1
    exact h1.symm
  exact
    { hL_ntid := hL.1
      hgx := hgrid.1, hgy := hgrid.2.1, hgz := hgrid.2.2
      hNM_eq := hNM_eq, hR_eq := hR_eq, hD_eq := hD_eq
      hDv_pos := hDv_pos, hDv_le := hDv_le, hDv_mod8 := halign.2.2
      hLq_safe := hsafe
      hB_lt := by have := hL.2.2.2.2.1; omega
      hH_lt := by have := hL.2.2.2.1; omega
      hclear := hclear, hseqq := hseqq
      hload_8 := by rw [← hLq_eq]; exact p8.1
      hload_12 := by rw [← hDv_eq]; exact p12.1
      hload_208 := by rw [← hB_eq]; exact p208.1
      hload_0 := p0.1, hload_24 := p24.1, hload_32 := p32.1, hload_40 := p40.1
      hload_48 := p48.1, hload_56 := p56.1, hload_64 := p64.1, hload_72 := p72.1
      hload_120 := p120.1, hload_128 := p128.1, hload_136 := p136.1
      hload_216 := p216.1
      hp0_mod16 := halign.1, hp48_mod16 := halign.2.1
      hsb24_mod8 := hsmod8.1, hsb32_mod8 := hsmod8.2.1, hsb40_mod8 := hsmod8.2.2.1
      hsb56_mod8 := hsmod8.2.2.2.1, hsb64_mod8 := hsmod8.2.2.2.2.1, hsb72_mod8 := hsmod8.2.2.2.2.2
      h216_0 := p216.2.2.1, h216_64 := p216.2.2.2
      h_o_load := fun b row h d => extract_bf16_w16_o hvim hpre_orig hp224_m p0.2.1 p24.2.1 p32.2.1 p40.2.1 b row h d
      h_do_load := fun b row h d => extract_bf16_w16_dout hvim hpre_orig hp224_m p48.2.1 p56.2.1 p64.2.1 p72.2.1 b row h d
      h_lse_load := fun b h row => extract_lse_w32 hvim hpre_orig hp224_m p120.2.1 p128.2.1 p136.2.1 b h row }

/-! ## 3. Guard & Output Index Evaluation (`dsoftmax_sum` Writes `w_0..w_4`) -/

private theorem dsoftmax_guard_facts {envW : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {t : Nat}
    (htid : envW .tid = some (.int t)) (ht : t < 256)
    (hguard : HoldsIn envW M₀ t_2) : t % 16 = 0 := by
  have hg_ex : exactVal envW M₀ t_2 = some (.int 1) := by
    rw [exactVal, readExp_of_noMathOps (by decide)]; exact hguard
  have hchk : ((List.range 256).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t_2 ==
        some (if t0 % 16 == 0 then 1 else 0)) = true := by decide
  have h1 := beq_iff_eq.mp (List.all_eq_true.mp hchk t (List.mem_range.mpr ht))
  have h2 := exactVal_of_evalPureIntOver (env := envW) (M₀ := M₀)
    (fun v z hv => by split_ifs at hv with h; cases hv; rw [beq_iff_eq.mp h]; exact htid)
    (fun _ _ h => by cases h) h1
  rw [h2] at hg_ex
  by_cases hm : t % 16 = 0
  · exact hm
  · simp [hm] at hg_ex

private theorem dsoftmax_indices_at {cuts : CutVal} {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {i : FlashAttnBwdPreprocess_In ℝ sz.B sz.H sz.Dv sz.Lq} {cid : Dim3} {t j : Nat} {idx : List ℤ}
    (cf : CoreFacts L M₀ sz i)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (ht : t < 256) (hj : j < 5)
    (hidx : (summary.writes[j]'(by simp [summary]; omega)).elem.indicesAt (cutIterEnv cuts L cid t none 0) M₀ = some idx) :
    idx = [(cid.z : ℤ), (cid.y : ℤ), ((80 * cid.x + 16 * j + t / 16 : Nat) : ℤ)] := by
  set envW := cutIterEnv cuts L cid t none 0
  have htid_v : envW .tid = some (.int t) := by simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcx_v : exactVal envW M₀ (.var (.sreg .ctaidX)) = some (.int cid.x) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcy_v : exactVal envW M₀ (.var (.sreg .ctaidY)) = some (.int cid.y) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcz_v : exactVal envW M₀ (.var (.sreg .ctaidZ)) = some (.int cid.z) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have ht3 : exactVal envW M₀ t_3 = some (.int cid.z) := by
    unfold t_3; exact exactVal_cvt_w32_to_w64 (Nat.cast_nonneg _) (by have := cf.hgz; have := cf.hB_lt; omega) hcz_v
  have ht4 : exactVal envW M₀ t_4 = some (.int cid.y) := by
    unfold t_4; exact exactVal_cvt_w32_to_w64 (Nat.cast_nonneg _) (by have := cf.hgy; have := cf.hH_lt; omega) hcy_v
  have ht6 : exactVal envW M₀ t_6 = some (.int cid.x) := by
    unfold t_6; exact exactVal_cvt_w32_to_w64 (Nat.cast_nonneg _) (by have := cf.hgx; have := cf.hNM_eq; have := cf.hLq_safe; omega) hcx_v
  have ht7 : exactVal envW M₀ t_7 = some (.int ((80 * cid.x : Nat) : ℤ)) := by
    unfold t_7
    have hm := exactVal_mulLo_s64_mod ht6 (exactVal_const envW M₀ 80)
    rw [hm]; congr 2
    rw [show (cid.x : ℤ) * 80 = ((80 * cid.x : Nat) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hgx; have := cf.hNM_eq; have := cf.hLq_safe; omega)]
  have ht5 : exactVal envW M₀ t_5 = some (.int ((t / 16 : Nat) : ℤ)) := by
    have hchk : ((List.range 256).all fun t0 =>
        evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) t_5 ==
          some ((t0 / 16 : Nat) : ℤ)) = true := by decide
    exact exactVal_of_evalPureIntOver (M₀ := M₀)
      (fun v z hv => by split_ifs at hv with h; cases hv; rw [beq_iff_eq.mp h]; exact htid_v)
      (fun _ _ h => by cases h) (beq_iff_eq.mp (List.all_eq_true.mp hchk t (List.mem_range.mpr ht)))
  have to_ei : ∀ {x : SymTerm} {z : ℤ}, noMathOps x = true → exactVal envW M₀ x = some (.int z) →
      evalInt envW M₀ x = some z := fun hnm hx => by
    rw [exactVal, readExp_of_noMathOps hnm] at hx; simp [evalInt, hx]
  have hi0 := to_ei (by decide) ht3
  have hi1 := to_ei (by decide) ht4
  have hadd_row : ∀ (off : Nat), off < 80 →
      (exactVal envW M₀ (if off == 0 then .app2 (.ibin .add { basic := .s, width := .w64 }) t_5 t_7
        else .app2 (.ibin .add { basic := .s, width := .w64 })
          (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const off) t_5) t_7)) =
      some (.int ((80 * cid.x + off + t / 16 : Nat) : ℤ)) := by
    intro off hoff
    by_cases h0 : off = 0
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte, Nat.add_zero]
      have h := exactVal_add_w64_mod (bas := .s) ht5 ht7
      rw [h]; congr 2
      rw [Int.emod_eq_of_lt (by omega) (by have := cf.hgx; have := cf.hNM_eq; have := cf.hLq_safe; omega)]; push_cast; omega
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      have h1 := exactVal_add_w64_mod (bas := .s) (exactVal_const envW M₀ (off : ℤ)) ht5
      have h2 := exactVal_add_w64_mod (bas := .s) h1 ht7
      rw [h2]; congr 2
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod,
          Int.emod_eq_of_lt (by omega) (by have := cf.hgx; have := cf.hNM_eq; have := cf.hLq_safe; omega)]; push_cast; omega
  have hstep : ∀ (off : Nat) (x : SymTerm), off < 80 →
      noMathOps x = true →
      x = (if off == 0 then .app2 (.ibin .add { basic := .s, width := .w64 }) t_5 t_7
           else .app2 (.ibin .add { basic := .s, width := .w64 })
             (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const off) t_5) t_7) →
      ([t_3, t_4, x].mapM (evalInt envW M₀)) = some idx →
      idx = [(cid.z : ℤ), (cid.y : ℤ), ((80 * cid.x + off + t / 16 : Nat) : ℤ)] := by
    intro off x hoff hnm hx hm
    have hi2 := to_ei hnm (hx ▸ hadd_row off hoff)
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, hi0, hi1, hi2,
      Option.bind_some, Option.pure_def, Option.some.injEq] at hm
    exact hm.symm
  rcases j with _ | _ | _ | _ | _ | j
  · exact hstep 0 _ (by decide) (by decide) rfl hidx
  · exact hstep 16 _ (by decide) (by decide) rfl hidx
  · exact hstep 32 _ (by decide) (by decide) rfl hidx
  · exact hstep 48 _ (by decide) (by decide) rfl hidx
  · exact hstep 64 _ (by decide) (by decide) rfl hidx
  · omega

/-! ## 4. Reflective 64-Pair Checker & Exact `dsoftmax_sum` Evaluation -/

private def lookupAtom (atoms : List (SymTerm × Nat)) (x : SymTerm) : Option Nat :=
  (atoms.find? (fun p => symEq p.1 x)).map Prod.snd

private def atomToTuple : Nat → Option (Nat × Nat × Nat × Nat × List SymTerm)
  | 0 => some (1, 0, 0, 0, [])
  | 1 => some (0, 1, 0, 0, [])
  | 2 => some (0, 0, 1, 0, [])
  | 3 => some (0, 0, 0, 1, [])
  | _ => none

private def addrDecompLeaves (atoms : List (SymTerm × Nat)) :
    SymTerm → Option (Nat × Nat × Nat × Nat × List SymTerm)
  | .app2 (.ibin .add { basic := bas, width := .w64 }) a b =>
    match lookupAtom atoms (.app2 (.ibin .add { basic := bas, width := .w64 }) a b) with
    | some k => atomToTuple k
    | none =>
      match addrDecompLeaves atoms a, addrDecompLeaves atoms b with
      | some (a0, a1, a2, a3, la), some (b0, b1, b2, b3, lb) =>
        some (a0 + b0, a1 + b1, a2 + b2, a3 + b3, la ++ lb)
      | _, _ => none
  | x =>
    match lookupAtom atoms x with
    | some k => atomToTuple k
    | none => some (0, 0, 0, 0, [x])

private def evalPureLeavesAt (t0 : Nat) : List SymTerm → Option ℤ
  | [] => some 0
  | x :: xs =>
    match evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) x with
    | some z =>
      match evalPureLeavesAt t0 xs with
      | some rest => if 0 ≤ z && z < 2 ^ 64 then some (z + rest) else none
      | none => none
    | none => none

private def checkAddrQuad (atoms : List (SymTerm × Nat)) (colQuad : Nat) (x : SymTerm) : Bool :=
  match addrDecompLeaves atoms x with
  | some (1, 1, 1, 1, leaves) =>
    (List.range 16).all fun r => evalPureLeavesAt (16 * r) leaves == some ((2 * colQuad : Nat) : ℤ)
  | _ => false

private theorem exactVal_of_lookupAtom {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {atoms : List (SymTerm × Nat)} {v : Nat → ℤ} {x : SymTerm} {k : Nat}
    (hatoms : ∀ p ∈ atoms, exactVal env M₀ p.1 = some (.int (v p.2 % 2 ^ 64)))
    (hlu : lookupAtom atoms x = some k) :
    exactVal env M₀ x = some (.int (v k % 2 ^ 64)) := by
  unfold lookupAtom at hlu
  cases hf : atoms.find? (fun p => symEq p.1 x) with
  | none => simp [hf] at hlu
  | some p =>
    rw [hf] at hlu; injection hlu with hk; subst hk
    have hmem := List.mem_of_find?_eq_some hf
    have hpeq : p.1 = x := symEq_eq (by simpa using List.find?_some hf)
    rw [← hpeq]; exact hatoms p hmem

private theorem evalPureLeavesAt_append (t0 : Nat) (l1 l2 : List SymTerm) (z : ℤ)
    (h : evalPureLeavesAt t0 (l1 ++ l2) = some z) :
    ∃ z1 z2 : ℤ, evalPureLeavesAt t0 l1 = some z1 ∧ evalPureLeavesAt t0 l2 = some z2 ∧ z1 + z2 = z := by
  induction l1 generalizing z with
  | nil => exact ⟨0, z, rfl, h, zero_add z⟩
  | cons x xs ih =>
    simp only [List.cons_append, evalPureLeavesAt] at h ⊢
    cases hx : evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) x with
    | none => rw [hx] at h; simp at h
    | some zx =>
      rw [hx] at h; dsimp only at h ⊢
      cases hr : evalPureLeavesAt t0 (xs ++ l2) with
      | none => rw [hr] at h; simp at h
      | some zr =>
        rw [hr] at h; dsimp only at h
        split_ifs at h with hzb
        injection h with hzeq
        obtain ⟨z1, z2, hl1, hl2, hsum⟩ := ih zr hr
        rw [hl1]; simp only [hzb, ↓reduceIte]
        exact ⟨zx + z1, z2, rfl, hl2, by omega⟩

private theorem exactVal_of_addrDecompLeaves {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {atoms : List (SymTerm × Nat)} {t0 : Nat} {v : Nat → ℤ}
    (htid : env .tid = some (.int t0))
    (hatoms : ∀ p ∈ atoms, exactVal env M₀ p.1 = some (.int (v p.2 % 2 ^ 64))) :
    ∀ {x : SymTerm} {c0 c1 c2 c3 : Nat} {leaves : List SymTerm} {ac : ℤ},
      addrDecompLeaves atoms x = some (c0, c1, c2, c3, leaves) →
      evalPureLeavesAt t0 leaves = some ac →
      exactVal env M₀ x = some (.int (((c0 : ℤ) * v 0 + (c1 : ℤ) * v 1 + (c2 : ℤ) * v 2 +
        (c3 : ℤ) * v 3 + ac) % 2 ^ 64)) := by
  have hlu_case : ∀ {x : SymTerm} {k c0 c1 c2 c3 : Nat} {leaves : List SymTerm} {ac : ℤ},
      lookupAtom atoms x = some k →
      atomToTuple k = some (c0, c1, c2, c3, leaves) →
      evalPureLeavesAt t0 leaves = some ac →
      exactVal env M₀ x = some (.int (((c0 : ℤ) * v 0 + (c1 : ℤ) * v 1 + (c2 : ℤ) * v 2 +
        (c3 : ℤ) * v 3 + ac) % 2 ^ 64)) := by
    intro x k c0 c1 c2 c3 leaves ac hlu hm hev
    have hv := exactVal_of_lookupAtom hatoms hlu
    rcases k with _ | _ | _ | _ | k <;> simp only [atomToTuple, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hm
    · rcases hm with ⟨rfl, rfl, rfl, rfl, rfl⟩; simp [evalPureLeavesAt] at hev; subst hev; simpa using hv
    · rcases hm with ⟨rfl, rfl, rfl, rfl, rfl⟩; simp [evalPureLeavesAt] at hev; subst hev; simpa using hv
    · rcases hm with ⟨rfl, rfl, rfl, rfl, rfl⟩; simp [evalPureLeavesAt] at hev; subst hev; simpa using hv
    · rcases hm with ⟨rfl, rfl, rfl, rfl, rfl⟩; simp [evalPureLeavesAt] at hev; subst hev; simpa using hv
  have hleaf_case : ∀ {x : SymTerm} {c0 c1 c2 c3 : Nat} {leaves : List SymTerm} {ac : ℤ},
      some (0, 0, 0, 0, [x]) = some (c0, c1, c2, c3, leaves) →
      evalPureLeavesAt t0 leaves = some ac →
      exactVal env M₀ x = some (.int (((c0 : ℤ) * v 0 + (c1 : ℤ) * v 1 + (c2 : ℤ) * v 2 +
        (c3 : ℤ) * v 3 + ac) % 2 ^ 64)) := by
    intro x c0 c1 c2 c3 leaves ac hm hev
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp only [evalPureLeavesAt] at hev
    cases he : evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) x with
    | none => rw [he] at hev; simp at hev
    | some zx =>
      rw [he] at hev; dsimp only at hev; split_ifs at hev with hzb
      injection hev with hac
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hzb
      have hv_tid : ∀ vr zv, (if vr == .tid then some (t0 : ℤ) else none) = some zv → env vr = some (.int zv) := by
        intro vr zv h; split_ifs at h with hq; cases h; rw [beq_iff_eq.mp hq]; exact htid
      have hex := exactVal_of_evalPureIntOver (M₀ := M₀) hv_tid (fun _ _ h => by cases h) he
      rw [hex]; congr 2; simp only [Nat.cast_zero, zero_mul, zero_add, ← hac, add_zero]
      exact (Int.emod_eq_of_lt hzb.1 hzb.2).symm
  intro x
  induction x with
  | app2 f a b iha ihb =>
    intro c0 c1 c2 c3 leaves ac hdec hev
    match f with
    | .ibin .add { basic := bas, width := .w64 } =>
      dsimp only [addrDecompLeaves] at hdec
      cases hlu : lookupAtom atoms (.app2 (.ibin .add { basic := bas, width := .w64 }) a b) with
      | some k => rw [hlu] at hdec; exact hlu_case hlu hdec hev
      | none =>
        rw [hlu] at hdec; dsimp only at hdec
        cases ha : addrDecompLeaves atoms a with
        | none => rw [ha] at hdec; simp at hdec
        | some ra =>
          rcases ra with ⟨a0, a1, a2, a3, la⟩
          cases hb : addrDecompLeaves atoms b with
          | none => rw [ha, hb] at hdec; simp at hdec
          | some rb =>
            rcases rb with ⟨b0, b1, b2, b3, lb⟩
            simp only [ha, hb, Option.some.injEq, Prod.mk.injEq] at hdec
            rcases hdec with ⟨rfl, rfl, rfl, rfl, rfl⟩
            obtain ⟨za, zb, hva, hvb, hzab⟩ := evalPureLeavesAt_append t0 la lb ac hev
            have hadd := exactVal_add_w64_mod (bas := bas) (iha ha hva) (ihb hb hvb)
            rw [hadd]; congr 2
            rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
            congr 1; rw [← hzab]; push_cast; ring
    | .ibin .add { basic := _, width := .w8 } | .ibin .add { basic := _, width := .w16 }
    | .ibin .add { basic := _, width := .w32 } | .ibin .add { basic := _, width := .w128 }
    | .ibin .sub _ | .ibin .mulLo _ | .ibin .mulHi _ | .ibin .div _ | .ibin .rem _
    | .ibin .min _ | .ibin .max _ | .ibin .maxRelu _ | .ibin .and _ | .ibin .or _ | .ibin .xor _
    | .shl _ | .shr _ | .mulWide _ | .setp _ _ | .pbin _ | .pack _ | .addx2 _
    | .fbin _ _ _ | .fsetp _ _ _ _ | .cvtPack _ | .cvtToF8x2 _ | .mmaAcc | .mmaSum
    | .initElem .. | .readOf .. | .readIn .. | .carried .. | .cutValue ..
    | .real .. | .realCmp .. | .idxCons | .zbin .. | .zcmp .. | .tripsOf .. =>
      dsimp only [addrDecompLeaves] at hdec
      cases hlu : lookupAtom atoms _ with
      | some k => rw [hlu] at hdec; exact hlu_case hlu hdec hev
      | none => rw [hlu] at hdec; exact hleaf_case hdec hev
  | const _ | var _ | unknown | app1 _ _ | app3 _ _ _ _ =>
    intro c0 c1 c2 c3 leaves ac hdec hev
    dsimp only [addrDecompLeaves] at hdec
    cases hlu : lookupAtom atoms _ with
    | some k => rw [hlu] at hdec; exact hlu_case hlu hdec hev
    | none => rw [hlu] at hdec; exact hleaf_case hdec hev

private theorem exactVal_of_checkAddrQuad {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {atoms : List (SymTerm × Nat)} {t colQuad : Nat} {v : Nat → ℤ} {x : SymTerm}
    (htid : env .tid = some (.int t)) (ht : t < 256) (ht_mod : t % 16 = 0)
    (hatoms : ∀ p ∈ atoms, exactVal env M₀ p.1 = some (.int (v p.2 % 2 ^ 64)))
    (hchk : checkAddrQuad atoms colQuad x = true) :
    exactVal env M₀ x = some (.int ((v 0 + v 1 + v 2 + v 3 + 2 * (colQuad : ℤ)) % 2 ^ 64)) := by
  unfold checkAddrQuad at hchk
  cases hdec : addrDecompLeaves atoms x with
  | none => rw [hdec] at hchk; simp at hchk
  | some r =>
    rcases r with ⟨c0, c1, c2, c3, leaves⟩
    rw [hdec] at hchk
    rcases c0 with _ | _ | c0; · simp at hchk
    swap; · simp at hchk
    rcases c1 with _ | _ | c1; · simp at hchk
    swap; · simp at hchk
    rcases c2 with _ | _ | c2; · simp at hchk
    swap; · simp at hchk
    rcases c3 with _ | _ | c3; · simp at hchk
    swap; · simp at hchk
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
    have hr := hchk (t / 16) (by omega)
    rw [show 16 * (t / 16) = t by omega] at hr
    have hex := exactVal_of_addrDecompLeaves htid hatoms hdec hr
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hex

private def checkRowCmp (cmp : Cmp) (rowOff : Nat) (x : SymTerm) : Bool :=
  match x with
  | .app2 (.setp c { basic := .s, width := .w32 }) lhs rhs =>
    (c == cmp) && (symEq rhs t_9 || symEq rhs t_9) &&
    (List.range 16).all fun r =>
      evalPureIntOver (fun v => if v == .tid then some ((16 * r : Nat) : ℤ) else none) (fun _ => none) lhs ==
        some ((r + rowOff : Nat) : ℤ)
  | _ => false

private def checkColCmp (cmp : Cmp) (col8 : Nat) (x : SymTerm) : Bool :=
  match x with
  | .app2 (.setp c { basic := .s, width := .w32 }) lhs rhs =>
    (c == cmp) && symEq rhs (.var (.param 12 .w32)) &&
    (List.range 16).all fun r =>
      evalPureIntOver (fun v => if v == .tid then some ((16 * r : Nat) : ℤ) else none) (fun _ => none) lhs ==
        some (col8 : ℤ)
  | _ => false

private def checkSelpGuard (rowOff col8 : Nat) (g : SymTerm) : Bool :=
  match g with
  | .app1 .pnot (.app2 (.setp .lt { basic := .s, width := .w32 }) lhs rhs) =>
    checkColCmp .lt col8 (.app2 (.setp .lt { basic := .s, width := .w32 }) lhs rhs)
  | .app1 .pnot (.app2 (.pbin .and) ra ca) =>
    checkRowCmp .lt rowOff ra && checkColCmp .lt col8 ca
  | .app2 (.pbin .or) ra ca =>
    checkRowCmp .ge rowOff ra && checkColCmp .ge col8 ca
  | _ => false

private def checkSelpLoad (rowOff col : Nat) (atoms : List (SymTerm × Nat)) (u : SymTerm) : Bool :=
  match u with
  | .app3 .selp g (.const 0) (.app1 hl (.app1 (.initCell .w64) addr)) =>
    if col % 4 == 0 then
      (hl == .lo .b64) && checkSelpGuard rowOff (col / 8 * 8) g && checkAddrQuad atoms col addr
    else if col % 4 == 2 then
      (hl == .hi .b64) && checkSelpGuard rowOff (col / 8 * 8) g && checkAddrQuad atoms (col - 2) addr
    else false
  | _ => false

private def fmaMod : FMods := { rnd := none, ftz := true, sat := false, approx := false, full := false }

private def mkHi (x : SymTerm) : SymTerm :=
  .app2 (.ibin .and { basic := .b, width := .w32 }) x (.const 4294901760)

private def mkLo (x : SymTerm) : SymTerm :=
  .app2 (.shl { basic := .b, width := .w32 }) x (.const 16)

private def mkDot4Pairs : List (SymTerm × SymTerm × Nat) → SymTerm
  | [] => .const 0
  | [(a, b, _)] =>
    .app3 (.ffma fmaMod .f32) (mkLo a) (mkLo b)
      (.app2 (.fbin .mul fmaMod .f32) (mkHi a) (mkHi b))
  | (a, b, _) :: rest =>
    .app3 (.ffma fmaMod .f32) (mkHi a) (mkHi b)
      (.app3 (.ffma fmaMod .f32) (mkLo a) (mkLo b) (mkDot4Pairs rest))

private def mkDotWriteVal (cond : SymTerm) (ps : List (SymTerm × SymTerm × Nat)) : SymTerm :=
  let blk (k : Nat) : SymTerm := mkDot4Pairs ((ps.drop (4 * k)).take 4)
  let add (a b : SymTerm) : SymTerm := .app2 (.fbin .add fmaMod .f32) a b
  let tree :=
    add
      (add
        (add (add (blk 0) (blk 1)) (add (blk 2) (blk 3)))
        (add (add (blk 4) (blk 5)) (add (blk 6) (blk 7))))
      (add
        (add (add (blk 8) (blk 9)) (add (blk 10) (blk 11)))
        (add (add (blk 12) (blk 13)) (add (blk 14) (blk 15))))
  .app3 .selp cond tree (.const 0)

private def doAtomsW0 : List (SymTerm × Nat) :=
  [(SymTerm.var (Var.param 48 (Width.w64)), 0), (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_14) (SymTerm.var (Var.param 56 (Width.w64)))) (SymTerm.const 1), 1), (t_19, 2), (t_17, 3)]

private def oAtomsW0 : List (SymTerm × Nat) :=
  [(SymTerm.var (Var.param 0 (Width.w64)), 0), (t_26, 1), (t_25, 2), (t_24, 3)]

private def pairsW0 : List (SymTerm × SymTerm × Nat) :=
[
  (t_23, t_28, 6), (t_29, t_30, 4), (t_33, t_35, 2), (t_36, t_37, 0),
  (t_50, t_55, 70), (t_56, t_57, 68), (t_60, t_62, 66), (t_63, t_64, 64),
  (t_77, t_79, 38), (t_80, t_81, 36), (t_84, t_86, 34), (t_87, t_88, 32),
  (t_97, t_99, 102), (t_100, t_101, 100), (t_104, t_106, 98), (t_107, t_108, 96),
  (t_121, t_123, 22), (t_124, t_125, 20), (t_128, t_130, 18), (t_131, t_132, 16),
  (t_138, t_140, 86), (t_141, t_142, 84), (t_145, t_147, 82), (t_148, t_149, 80),
  (t_158, t_160, 54), (t_161, t_162, 52), (t_165, t_167, 50), (t_168, t_169, 48),
  (t_178, t_180, 118), (t_181, t_182, 116), (t_185, t_187, 114), (t_188, t_189, 112),
  (t_195, t_197, 14), (t_198, t_199, 12), (t_202, t_204, 10), (t_205, t_206, 8),
  (t_212, t_214, 78), (t_215, t_216, 76), (t_219, t_221, 74), (t_222, t_223, 72),
  (t_229, t_231, 46), (t_232, t_233, 44), (t_236, t_238, 42), (t_239, t_240, 40),
  (t_246, t_248, 110), (t_249, t_250, 108), (t_253, t_255, 106), (t_256, t_257, 104),
  (t_263, t_265, 30), (t_266, t_267, 28), (t_270, t_272, 26), (t_273, t_274, 24),
  (t_280, t_282, 94), (t_283, t_284, 92), (t_287, t_289, 90), (t_290, t_291, 88),
  (t_297, t_299, 62), (t_300, t_301, 60), (t_304, t_306, 58), (t_307, t_308, 56),
  (t_314, t_316, 126), (t_317, t_318, 124), (t_321, t_323, 122), (t_324, t_325, 120)
]

private theorem w0_table_ok :
    (symEq w_0.value (mkDotWriteVal (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t_8) (t_9)) pairsW0) &&
     pairsW0.all fun (ta, tb, col) =>
       checkSelpLoad 0 col doAtomsW0 ta && checkSelpLoad 0 col oAtomsW0 tb) = true := by
  decide

private def doAtomsW1 : List (SymTerm × Nat) :=
  [(SymTerm.var (Var.param 48 (Width.w64)), 0), (t_333, 1), (t_19, 2), (t_17, 3)]

private def oAtomsW1 : List (SymTerm × Nat) :=
  [(SymTerm.var (Var.param 0 (Width.w64)), 0), (t_337, 1), (t_25, 2), (t_24, 3)]

private def pairsW1 : List (SymTerm × SymTerm × Nat) :=
[
  (t_335, t_339, 6), (t_340, t_341, 4), (t_344, t_347, 2), (t_348, t_349, 0),
  (t_354, t_357, 70), (t_358, t_359, 68), (t_361, t_363, 66), (t_364, t_365, 64),
  (t_368, t_370, 38), (t_371, t_372, 36), (t_374, t_376, 34), (t_377, t_378, 32),
  (t_381, t_383, 102), (t_384, t_385, 100), (t_387, t_389, 98), (t_390, t_391, 96),
  (t_394, t_396, 22), (t_397, t_398, 20), (t_400, t_402, 18), (t_403, t_404, 16),
  (t_407, t_409, 86), (t_410, t_411, 84), (t_413, t_415, 82), (t_416, t_417, 80),
  (t_420, t_422, 54), (t_423, t_424, 52), (t_426, t_428, 50), (t_429, t_430, 48),
  (t_433, t_435, 118), (t_436, t_437, 116), (t_439, t_441, 114), (t_442, t_443, 112),
  (t_446, t_448, 14), (t_449, t_450, 12), (t_452, t_454, 10), (t_455, t_456, 8),
  (t_459, t_461, 78), (t_462, t_463, 76), (t_465, t_467, 74), (t_468, t_469, 72),
  (t_472, t_474, 46), (t_475, t_476, 44), (t_478, t_480, 42), (t_481, t_482, 40),
  (t_485, t_487, 110), (t_488, t_489, 108), (t_491, t_493, 106), (t_494, t_495, 104),
  (t_498, t_500, 30), (t_501, t_502, 28), (t_504, t_506, 26), (t_507, t_508, 24),
  (t_511, t_513, 94), (t_514, t_515, 92), (t_517, t_519, 90), (t_520, t_521, 88),
  (t_524, t_526, 62), (t_527, t_528, 60), (t_530, t_532, 58), (t_533, t_534, 56),
  (t_537, t_539, 126), (t_540, t_541, 124), (t_543, t_545, 122), (t_546, t_547, 120)
]

private theorem w1_table_ok :
    (symEq w_1.value (mkDotWriteVal (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_8) (SymTerm.const 16)) (t_9)) pairsW1) &&
     pairsW1.all fun (ta, tb, col) =>
       checkSelpLoad 16 col doAtomsW1 ta && checkSelpLoad 16 col oAtomsW1 tb) = true := by
  decide

private def doAtomsW2 : List (SymTerm × Nat) :=
  [(SymTerm.var (Var.param 48 (Width.w64)), 0), (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_550) (SymTerm.var (Var.param 56 (Width.w64)))) (SymTerm.const 1), 1), (t_19, 2), (t_17, 3)]

private def oAtomsW2 : List (SymTerm × Nat) :=
  [(SymTerm.var (Var.param 0 (Width.w64)), 0), (t_554, 1), (t_25, 2), (t_24, 3)]

private def pairsW2 : List (SymTerm × SymTerm × Nat) :=
[
  (t_553, t_556, 6), (t_557, t_558, 4), (t_560, t_563, 2), (t_564, t_565, 0),
  (t_569, t_571, 70), (t_572, t_573, 68), (t_575, t_577, 66), (t_578, t_579, 64),
  (t_582, t_584, 38), (t_585, t_586, 36), (t_588, t_590, 34), (t_591, t_592, 32),
  (t_595, t_597, 102), (t_598, t_599, 100), (t_601, t_603, 98), (t_604, t_605, 96),
  (t_608, t_610, 22), (t_611, t_612, 20), (t_614, t_616, 18), (t_617, t_618, 16),
  (t_621, t_623, 86), (t_624, t_625, 84), (t_627, t_629, 82), (t_630, t_631, 80),
  (t_634, t_636, 54), (t_637, t_638, 52), (t_640, t_642, 50), (t_643, t_644, 48),
  (t_647, t_649, 118), (t_650, t_651, 116), (t_653, t_655, 114), (t_656, t_657, 112),
  (t_660, t_662, 14), (t_663, t_664, 12), (t_666, t_668, 10), (t_669, t_670, 8),
  (t_673, t_675, 78), (t_676, t_677, 76), (t_679, t_681, 74), (t_682, t_683, 72),
  (t_686, t_688, 46), (t_689, t_690, 44), (t_692, t_694, 42), (t_695, t_696, 40),
  (t_699, t_701, 110), (t_702, t_703, 108), (t_705, t_707, 106), (t_708, t_709, 104),
  (t_712, t_714, 30), (t_715, t_716, 28), (t_718, t_720, 26), (t_721, t_722, 24),
  (t_725, t_727, 94), (t_728, t_729, 92), (t_731, t_733, 90), (t_734, t_735, 88),
  (t_738, t_740, 62), (t_741, t_742, 60), (t_744, t_746, 58), (t_747, t_748, 56),
  (t_751, t_753, 126), (t_754, t_755, 124), (t_757, t_759, 122), (t_760, t_761, 120)
]

private theorem w2_table_ok :
    (symEq w_2.value (mkDotWriteVal (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_8) (SymTerm.const 32)) (t_9)) pairsW2) &&
     pairsW2.all fun (ta, tb, col) =>
       checkSelpLoad 32 col doAtomsW2 ta && checkSelpLoad 32 col oAtomsW2 tb) = true := by
  decide

private def doAtomsW3 : List (SymTerm × Nat) :=
  [(SymTerm.var (Var.param 48 (Width.w64)), 0), (t_765, 1), (t_19, 2), (t_17, 3)]

private def oAtomsW3 : List (SymTerm × Nat) :=
  [(SymTerm.var (Var.param 0 (Width.w64)), 0), (t_768, 1), (t_25, 2), (t_24, 3)]

private def pairsW3 : List (SymTerm × SymTerm × Nat) :=
[
  (t_767, t_770, 6), (t_771, t_772, 4), (t_774, t_776, 2), (t_777, t_778, 0),
  (t_783, t_786, 70), (t_787, t_788, 68), (t_790, t_792, 66), (t_793, t_794, 64),
  (t_797, t_799, 38), (t_800, t_801, 36), (t_803, t_805, 34), (t_806, t_807, 32),
  (t_810, t_812, 102), (t_813, t_814, 100), (t_816, t_818, 98), (t_819, t_820, 96),
  (t_823, t_825, 22), (t_826, t_827, 20), (t_829, t_831, 18), (t_832, t_833, 16),
  (t_836, t_838, 86), (t_839, t_840, 84), (t_842, t_844, 82), (t_845, t_846, 80),
  (t_849, t_851, 54), (t_852, t_853, 52), (t_855, t_857, 50), (t_858, t_859, 48),
  (t_862, t_864, 118), (t_865, t_866, 116), (t_868, t_870, 114), (t_871, t_872, 112),
  (t_875, t_877, 14), (t_878, t_879, 12), (t_881, t_883, 10), (t_884, t_885, 8),
  (t_888, t_890, 78), (t_891, t_892, 76), (t_894, t_896, 74), (t_897, t_898, 72),
  (t_901, t_903, 46), (t_904, t_905, 44), (t_907, t_909, 42), (t_910, t_911, 40),
  (t_914, t_916, 110), (t_917, t_918, 108), (t_920, t_922, 106), (t_923, t_924, 104),
  (t_927, t_929, 30), (t_930, t_931, 28), (t_933, t_935, 26), (t_936, t_937, 24),
  (t_940, t_942, 94), (t_943, t_944, 92), (t_946, t_948, 90), (t_949, t_950, 88),
  (t_953, t_955, 62), (t_956, t_957, 60), (t_959, t_961, 58), (t_962, t_963, 56),
  (t_966, t_968, 126), (t_969, t_970, 124), (t_972, t_974, 122), (t_975, t_976, 120)
]

private theorem w3_table_ok :
    (symEq w_3.value (mkDotWriteVal (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_8) (SymTerm.const 48)) (t_9)) pairsW3) &&
     pairsW3.all fun (ta, tb, col) =>
       checkSelpLoad 48 col doAtomsW3 ta && checkSelpLoad 48 col oAtomsW3 tb) = true := by
  decide

private def doAtomsW4 : List (SymTerm × Nat) :=
  [(SymTerm.var (Var.param 48 (Width.w64)), 0), (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_981) (SymTerm.var (Var.param 56 (Width.w64)))) (SymTerm.const 1), 1), (t_19, 2), (t_17, 3)]

private def oAtomsW4 : List (SymTerm × Nat) :=
  [(SymTerm.var (Var.param 0 (Width.w64)), 0), (t_986, 1), (t_25, 2), (t_24, 3)]

private def pairsW4 : List (SymTerm × SymTerm × Nat) :=
[
  (t_984, t_988, 6), (t_989, t_990, 4), (t_992, t_994, 2), (t_995, t_996, 0),
  (t_1000, t_1003, 70), (t_1004, t_1005, 68), (t_1007, t_1009, 66), (t_1010, t_1011, 64),
  (t_1014, t_1016, 38), (t_1017, t_1018, 36), (t_1020, t_1022, 34), (t_1023, t_1024, 32),
  (t_1027, t_1029, 102), (t_1030, t_1031, 100), (t_1033, t_1035, 98), (t_1036, t_1037, 96),
  (t_1040, t_1042, 22), (t_1043, t_1044, 20), (t_1046, t_1048, 18), (t_1049, t_1050, 16),
  (t_1053, t_1055, 86), (t_1056, t_1057, 84), (t_1059, t_1061, 82), (t_1062, t_1063, 80),
  (t_1066, t_1068, 54), (t_1069, t_1070, 52), (t_1072, t_1074, 50), (t_1075, t_1076, 48),
  (t_1079, t_1081, 118), (t_1082, t_1083, 116), (t_1085, t_1087, 114), (t_1088, t_1089, 112),
  (t_1092, t_1094, 14), (t_1095, t_1096, 12), (t_1098, t_1100, 10), (t_1101, t_1102, 8),
  (t_1105, t_1107, 78), (t_1108, t_1109, 76), (t_1111, t_1113, 74), (t_1114, t_1115, 72),
  (t_1118, t_1120, 46), (t_1121, t_1122, 44), (t_1124, t_1126, 42), (t_1127, t_1128, 40),
  (t_1131, t_1133, 110), (t_1134, t_1135, 108), (t_1137, t_1139, 106), (t_1140, t_1141, 104),
  (t_1144, t_1146, 30), (t_1147, t_1148, 28), (t_1150, t_1152, 26), (t_1153, t_1154, 24),
  (t_1157, t_1159, 94), (t_1160, t_1161, 92), (t_1163, t_1165, 90), (t_1166, t_1167, 88),
  (t_1170, t_1172, 62), (t_1173, t_1174, 60), (t_1176, t_1178, 58), (t_1179, t_1180, 56),
  (t_1183, t_1185, 126), (t_1186, t_1187, 124), (t_1189, t_1191, 122), (t_1192, t_1193, 120)
]

private theorem w4_table_ok :
    (symEq w_4.value (mkDotWriteVal (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t_977) (t_9)) pairsW4) &&
     pairsW4.all fun (ta, tb, col) =>
       checkSelpLoad 64 col doAtomsW4 ta && checkSelpLoad 64 col oAtomsW4 tb) = true := by
  decide


private theorem eval_of_checkRowCmp {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {i : FlashAttnBwdPreprocess_In ℝ sz.B sz.H sz.Dv sz.Lq} {cid : Dim3} {t rowOff : Nat}
    {env : Var → Option (Val ℝ)} {cmp : Cmp} {x : SymTerm}
    (cf : CoreFacts L M₀ sz i)
    (hcx : cid.x < L.nctaid.x) (ht : t < 256) (ht_mod : t % 16 = 0) (hroff : rowOff < 80)
    (htid : env .tid = some (.int t))
    (hdiff : exactVal env M₀ t_9 = some (.int (((sz.Lq : ℤ) - ((80 * cid.x : Nat) : ℤ)) % 2 ^ 32)))
    (hdiff2 : exactVal env M₀ t_9 = some (.int (((sz.Lq : ℤ) - ((80 * cid.x : Nat) : ℤ)) % 2 ^ 32)))
    (hchk : checkRowCmp cmp rowOff x = true) :
    exactVal env M₀ x = some (.int (if cmp.eval ((t / 16 + rowOff : Nat) : ℤ) ((sz.Lq : ℤ) - ((80 * cid.x : Nat) : ℤ)) then 1 else 0)) := by
  unfold checkRowCmp at hchk
  cases hx : x with
  | app2 f2 lhs rhs =>
    rw [hx] at hchk
    cases f2 with
    | setp c ty =>
      cases ty with
      | mk bas wd =>
        cases bas with
        | s =>
          cases wd with
          | w32 =>
            dsimp only at hchk
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
            obtain ⟨⟨rfl, hrhs_or⟩, hall⟩ := hchk
            have hr_ev := beq_iff_eq.mp (List.all_eq_true.mp hall (t / 16) (List.mem_range.mpr (by omega)))
            rw [show 16 * (t / 16) = t by omega] at hr_ev
            have hv_tid : ∀ vr zv, (if vr = .tid then some (t : ℤ) else none) = some zv → env vr = some (.int zv) := by
              intro vr zv h; by_cases hq : vr = .tid
              · simp only [hq, ↓reduceIte, Option.some.injEq] at h; subst h; subst hq; exact htid
              · simp only [hq, ↓reduceIte, reduceCtorEq] at h
            have hlhs := exactVal_of_evalPureIntOver (M₀ := M₀) hv_tid (fun _ _ h => by cases h) hr_ev
            have hrhs : exactVal env M₀ rhs = some (.int (((sz.Lq : ℤ) - ((80 * cid.x : Nat) : ℤ)) % 2 ^ 32)) := by
              rcases hrhs_or with hr1 | hr2
              · rw [symEq_eq hr1]; exact hdiff
              · rw [symEq_eq hr2]; exact hdiff2
            exact exactVal_setp_s32_mod (c := c) hlhs hrhs (Nat.cast_nonneg _) (by omega)
              (by have := cf.hLq_safe; have := cf.hgx; have := cf.hNM_eq; omega)
              (by have := cf.hLq_safe; have := cf.hgx; have := cf.hNM_eq; omega)
          | _ => simp at hchk
        | _ => simp at hchk
    | _ => simp at hchk
  | _ => simp [hx] at hchk

private theorem eval_of_checkColCmp {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {i : FlashAttnBwdPreprocess_In ℝ sz.B sz.H sz.Dv sz.Lq} {t col8 : Nat}
    {env : Var → Option (Val ℝ)} {cmp : Cmp} {x : SymTerm}
    (cf : CoreFacts L M₀ sz i)
    (ht : t < 256) (ht_mod : t % 16 = 0) (hcol8 : col8 < 256)
    (htid : env .tid = some (.int t))
    (hp12 : exactVal env M₀ (.var (.param 12 .w32)) = some (.int (sz.Dv : ℤ)))
    (hchk : checkColCmp cmp col8 x = true) :
    exactVal env M₀ x = some (.int (if cmp.eval (col8 : ℤ) (sz.Dv : ℤ) then 1 else 0)) := by
  unfold checkColCmp at hchk
  cases hx : x with
  | app2 f2 lhs rhs =>
    rw [hx] at hchk
    cases f2 with
    | setp c ty =>
      cases ty with
      | mk bas wd =>
        cases bas with
        | s =>
          cases wd with
          | w32 =>
            dsimp only at hchk
            simp only [Bool.and_eq_true, beq_iff_eq] at hchk
            obtain ⟨⟨rfl, hrhs_b⟩, hall⟩ := hchk
            have hrhs := symEq_eq hrhs_b; subst hrhs
            have hr_ev := beq_iff_eq.mp (List.all_eq_true.mp hall (t / 16) (List.mem_range.mpr (by omega)))
            rw [show 16 * (t / 16) = t by omega] at hr_ev
            have hv_tid : ∀ vr zv, (if vr = .tid then some (t : ℤ) else none) = some zv → env vr = some (.int zv) := by
              intro vr zv h; by_cases hq : vr = .tid
              · simp only [hq, ↓reduceIte, Option.some.injEq] at h; subst h; subst hq; exact htid
              · simp only [hq, ↓reduceIte, reduceCtorEq] at h
            have hlhs := exactVal_of_evalPureIntOver (M₀ := M₀) hv_tid (fun _ _ h => by cases h) hr_ev
            exact exactVal_setp_s32 (c := c) hlhs hp12 (Nat.cast_nonneg _) (by omega)
              (by omega) (by have := cf.hDv_le; omega)
          | _ => simp at hchk
        | _ => simp at hchk
    | _ => simp at hchk
  | _ => simp [hx] at hchk

private theorem eval_of_checkSelpGuard {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {i : FlashAttnBwdPreprocess_In ℝ sz.B sz.H sz.Dv sz.Lq} {cid : Dim3} {t rowOff col8 : Nat}
    {env : Var → Option (Val ℝ)} {g : SymTerm}
    (cf : CoreFacts L M₀ sz i)
    (hcx : cid.x < L.nctaid.x) (ht : t < 256) (ht_mod : t % 16 = 0)
    (hroff : rowOff < 80) (hcol8 : col8 < 256)
    (hrow : 80 * cid.x + rowOff + t / 16 < sz.Lq)
    (htid : env .tid = some (.int t))
    (hp12 : exactVal env M₀ (.var (.param 12 .w32)) = some (.int (sz.Dv : ℤ)))
    (hdiff : exactVal env M₀ t_9 = some (.int (((sz.Lq : ℤ) - ((80 * cid.x : Nat) : ℤ)) % 2 ^ 32)))
    (hdiff2 : exactVal env M₀ t_9 = some (.int (((sz.Lq : ℤ) - ((80 * cid.x : Nat) : ℤ)) % 2 ^ 32)))
    (hchk : checkSelpGuard rowOff col8 g = true) :
    exactVal env M₀ g = some (.int (if col8 < sz.Dv then 0 else 1)) := by
  unfold checkSelpGuard at hchk
  split at hchk
  · rename_i lhs rhs
    have hc := eval_of_checkColCmp cf ht ht_mod hcol8 htid hp12 hchk
    have hp := exactVal_pnot hc (by split_ifs <;> simp)
    rw [hp]; congr 2; simp only [Cmp.eval, decide_eq_true_eq]
    by_cases h : col8 < sz.Dv <;> simp [h] <;> omega
  · rename_i ra ca
    simp only [Bool.and_eq_true] at hchk
    have hr := eval_of_checkRowCmp cf hcx ht ht_mod hroff htid hdiff hdiff2 hchk.1
    have hr1 : exactVal env M₀ ra = some (.int 1) := by
      rw [hr]; simp only [Cmp.eval, decide_eq_true_eq]; rw [if_pos (by omega)]
    have hc := eval_of_checkColCmp cf ht ht_mod hcol8 htid hp12 hchk.2
    have hand := exactVal_pbin_and hr1 hc (by simp) (by split_ifs <;> simp)
    have hp := exactVal_pnot hand (by split_ifs <;> simp)
    rw [hp]; congr 2; simp only [Cmp.eval, decide_eq_true_eq]
    by_cases h : col8 < sz.Dv <;> simp [h] <;> omega
  · rename_i ra ca
    simp only [Bool.and_eq_true] at hchk
    have hr := eval_of_checkRowCmp cf hcx ht ht_mod hroff htid hdiff hdiff2 hchk.1
    have hr0 : exactVal env M₀ ra = some (.int 0) := by
      rw [hr]; simp only [Cmp.eval, decide_eq_true_eq]; rw [if_neg (by omega)]
    have hc := eval_of_checkColCmp cf ht ht_mod hcol8 htid hp12 hchk.2
    have hor := exactVal_pbin_or hr0 hc (by simp) (by split_ifs <;> simp)
    rw [hor]; congr 2; simp only [Cmp.eval, decide_eq_true_eq]
    by_cases h : col8 < sz.Dv <;> simp [h] <;> omega
  · simp at hchk

private def colVal {sz : Sizes} (b : Fin sz.B) (row : Fin sz.Lq) (h : Fin sz.H)
    (T : Tensor ℝ [sz.B, sz.Lq, sz.H, sz.Dv]) (col : Nat) : ℝ :=
  if hc : col < sz.Dv then T b row h ⟨col, hc⟩ else 0

private theorem eval_of_checkSelpLoad {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {i : FlashAttnBwdPreprocess_In ℝ sz.B sz.H sz.Dv sz.Lq} {cid : Dim3} {t rowOff col : Nat}
    {env : Var → Option (Val ℝ)} {atoms : List (SymTerm × Nat)} {u : SymTerm}
    {isDout : Bool}
    (cf : CoreFacts L M₀ sz i) (hcells : MemRead.CellsDisjoint M₀)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (ht : t < 256) (ht_mod : t % 16 = 0) (hroff : rowOff < 80)
    (hrow : 80 * cid.x + rowOff + t / 16 < sz.Lq)
    (hcol_lt : col < 128) (hcol_ev : col % 2 = 0)
    (htid : env .tid = some (.int t))
    (hp12 : exactVal env M₀ (.var (.param 12 .w32)) = some (.int (sz.Dv : ℤ)))
    (hdiff : exactVal env M₀ t_9 = some (.int (((sz.Lq : ℤ) - ((80 * cid.x : Nat) : ℤ)) % 2 ^ 32)))
    (hdiff2 : exactVal env M₀ t_9 = some (.int (((sz.Lq : ℤ) - ((80 * cid.x : Nat) : ℤ)) % 2 ^ 32)))
    (hatoms : ∀ p ∈ atoms, exactVal env M₀ p.1 = some (.int ((match p.2 with
      | 0 => if isDout then paramInt L 48 .w64 else paramInt L 0 .w64
      | 1 => 2 * (((80 * cid.x + rowOff + t / 16 : Nat) : ℤ) * (if isDout then sb64 L 56 else sb64 L 24))
      | 2 => 2 * ((cid.y : ℤ) * (if isDout then sb64 L 64 else sb64 L 32))
      | _ => 2 * ((cid.z : ℤ) * (if isDout then sb64 L 72 else sb64 L 40))) % 2 ^ 64)))
    (hchk : checkSelpLoad rowOff col atoms u = true) :
    let b : Fin sz.B := ⟨cid.z, by rw [← cf.hgz]; exact hcz⟩
    let row : Fin sz.Lq := ⟨80 * cid.x + rowOff + t / 16, hrow⟩
    let h : Fin sz.H := ⟨cid.y, by rw [← cf.hgy]; exact hcy⟩
    let T := if isDout then i.dout else i.o
    (∃ rlo : Val ℝ, exactVal env M₀ (mkLo u) = some rlo ∧ FP.ofVal .fp32 rlo = some ((colVal b row h T col : ℝ) : ExtReal ℝ)) ∧
    (∃ rhi : Val ℝ, exactVal env M₀ (mkHi u) = some rhi ∧ FP.ofVal .fp32 rhi = some ((colVal b row h T (col + 1) : ℝ) : ExtReal ℝ)) := by
  intro b row h T
  unfold checkSelpLoad at hchk
  cases hu : u with
  | app3 f3 g z0 inner =>
    rw [hu] at hchk
    cases f3 with
    | selp =>
      cases z0 with
      | const c0 =>
        by_cases hc0 : c0 = 0
        · subst hc0
          cases inner with
          | app1 hl ic =>
            cases ic with
            | app1 fic addr =>
              cases fic with
              | initCell wic =>
                cases wic with
                | w64 =>
                    set col8 := col / 8 * 8
                    have hcol8_lt : col8 < 256 := by omega
                    by_cases hcol_in : col8 < sz.Dv
                    · have hDv_m8 := cf.hDv_mod8
                      set cq := if col % 4 = 0 then col else col - 2
                      have hcq_m4 : cq % 4 = 0 := by dsimp [cq]; split_ifs <;> omega
                      have hcq0 : cq < sz.Dv := by dsimp [cq]; split_ifs <;> omega
                      have hcq1 : cq + 1 < sz.Dv := by dsimp [cq]; split_ifs <;> omega
                      have hcq2 : cq + 2 < sz.Dv := by dsimp [cq]; split_ifs <;> omega
                      have hcq3 : cq + 3 < sz.Dv := by dsimp [cq]; split_ifs <;> omega
                      have hbranch : (hl = (if col % 4 = 0 then .lo .b64 else .hi .b64)) ∧
                          checkSelpGuard rowOff col8 g = true ∧ checkAddrQuad atoms cq addr = true := by
                        by_cases h4 : col % 4 = 0
                        · simp only [h4, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk ⊢
                          exact ⟨hchk.1.1, hchk.1.2, by simpa [cq, h4] using hchk.2⟩
                        · have h42 : col % 4 = 2 := by omega
                          have hne20 : ¬ (2 = 0) := by decide
                          simp only [h42, hne20, ↓reduceIte, beq_self_eq_true,
                            Bool.and_eq_true, beq_iff_eq] at hchk ⊢
                          exact ⟨hchk.1.1, hchk.1.2, by simpa [cq, h42, hne20] using hchk.2⟩
                      have hg := eval_of_checkSelpGuard cf hcx ht ht_mod hroff hcol8_lt hrow htid hp12 hdiff hdiff2 hbranch.2.1
                      have hg0 : exactVal env M₀ g = some (.int 0) := by rw [hg, if_pos hcol_in]
                      let v : Nat → ℤ := fun k => match k with
                        | 0 => if isDout then paramInt L 48 .w64 else paramInt L 0 .w64
                        | 1 => 2 * (((80 * cid.x + rowOff + t / 16 : Nat) : ℤ) * (if isDout then sb64 L 56 else sb64 L 24))
                        | 2 => 2 * ((cid.y : ℤ) * (if isDout then sb64 L 64 else sb64 L 32))
                        | _ => 2 * ((cid.z : ℤ) * (if isDout then sb64 L 72 else sb64 L 40))
                      have had := exactVal_of_checkAddrQuad (v := v) htid ht ht_mod hatoms hbranch.2.2
                      set baseA : ℤ := v 0 + v 1 + v 2 + v 3 + 2 * (cq : ℤ)
                      have hquad : 0 ≤ baseA ∧ baseA < 2 ^ 64 ∧
                          MemRead.load M₀ baseA.toNat .w64 =
                            some (.pair (.pair (.num .bf16 (T b row h ⟨cq, hcq0⟩ : ExtReal ℝ))
                                               (.num .bf16 (T b row h ⟨cq + 1, hcq1⟩ : ExtReal ℝ)))
                                        (.pair (.num .bf16 (T b row h ⟨cq + 2, hcq2⟩ : ExtReal ℝ))
                                               (.num .bf16 (T b row h ⟨cq + 3, hcq3⟩ : ExtReal ℝ)))) := by
                        have hmk : ∀ (k : Nat) (hk : cq + k < sz.Dv),
                            0 ≤ baseA + 2 * (k : ℤ) ∧ baseA + 2 * (k : ℤ) + 2 ≤ 2 ^ 64 ∧
                            MemRead.load M₀ (baseA + 2 * (k : ℤ)).toNat .w16 = some (.num .bf16 (T b row h ⟨cq + k, hk⟩ : ExtReal ℝ)) := by
                          intro k hk
                          cases isDout
                          · have hl := cf.h_o_load b row h ⟨cq + k, hk⟩
                            have ha_eq : paramInt L 0 .w64 + 2 * ((b : ℤ) * sb64 L 40 + (row : ℤ) * sb64 L 24 + (h : ℤ) * sb64 L 32 + ((cq + k : Nat) : ℤ)) =
                                baseA + 2 * (k : ℤ) := by
                              dsimp only [baseA, v, b, row, h]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add]; ring
                            dsimp only [Fin.val_mk] at hl
                            rw [ha_eq] at hl; simpa [T] using hl
                          · have hl := cf.h_do_load b row h ⟨cq + k, hk⟩
                            have ha_eq : paramInt L 48 .w64 + 2 * ((b : ℤ) * sb64 L 72 + (row : ℤ) * sb64 L 56 + (h : ℤ) * sb64 L 64 + ((cq + k : Nat) : ℤ)) =
                                baseA + 2 * (k : ℤ) := by
                              dsimp only [baseA, v, b, row, h]; simp only [↓reduceIte, Nat.cast_add]; ring
                            dsimp only [Fin.val_mk] at hl
                            rw [ha_eq] at hl; simpa [T] using hl
                        have l0 := hmk 0 (by omega); have l1 := hmk 1 hcq1; have l2 := hmk 2 hcq2; have l3 := hmk 3 hcq3
                        have hnn : 0 ≤ baseA := by omega
                        have hlt64 : baseA < 2 ^ 64 := by omega
                        have hmod8 : baseA.toNat % 8 = 0 := by
                          have hmul8 : ∀ (a b : ℤ), b % 8 = 0 → (2 * (a * b)) % 8 = 0 := fun a b hb => by
                            rw [Int.mul_emod, Int.mul_emod (a := a), hb]; simp
                          have hzm : baseA % 8 = 0 := by
                            dsimp only [baseA, v]
                            cases isDout
                            · simp only [Bool.false_eq_true, ↓reduceIte]
                              have h0 := cf.hp0_mod16
                              have h1 := hmul8 (((80 * cid.x + rowOff + t / 16 : Nat) : ℤ)) (sb64 L 24) cf.hsb24_mod8
                              have h2 := hmul8 (cid.y : ℤ) (sb64 L 32) cf.hsb32_mod8
                              have h3 := hmul8 (cid.z : ℤ) (sb64 L 40) cf.hsb40_mod8
                              omega
                            · simp only [↓reduceIte]
                              have h0 := cf.hp48_mod16
                              have h1 := hmul8 (((80 * cid.x + rowOff + t / 16 : Nat) : ℤ)) (sb64 L 56) cf.hsb56_mod8
                              have h2 := hmul8 (cid.y : ℤ) (sb64 L 64) cf.hsb64_mod8
                              have h3 := hmul8 (cid.z : ℤ) (sb64 L 72) cf.hsb72_mod8
                              omega
                          omega
                        have hto1 : (baseA + 2).toNat = baseA.toNat + 2 := by omega
                        have hto2 : (baseA + 4).toNat = baseA.toNat + 4 := by omega
                        have hto3 : (baseA + 6).toNat = baseA.toNat + 6 := by omega
                        have l0' : MemRead.load M₀ baseA.toNat .w16 = some (.num .bf16 (T b row h ⟨cq, hcq0⟩ : ExtReal ℝ)) := by
                          simpa using l0.2.2
                        have l1' : MemRead.load M₀ (baseA.toNat + 2) .w16 = some (.num .bf16 (T b row h ⟨cq + 1, hcq1⟩ : ExtReal ℝ)) := by
                          simpa [hto1] using l1.2.2
                        have l2' : MemRead.load M₀ (baseA.toNat + 4) .w16 = some (.num .bf16 (T b row h ⟨cq + 2, hcq2⟩ : ExtReal ℝ)) := by
                          simpa [hto2] using l2.2.2
                        have l3' : MemRead.load M₀ (baseA.toNat + 6) .w16 = some (.num .bf16 (T b row h ⟨cq + 3, hcq3⟩ : ExtReal ℝ)) := by
                          simpa [hto3] using l3.2.2
                        exact ⟨hnn, hlt64, load_quad_of_nums hcells hmod8 l0' l1' l2' l3'⟩
                      rw [Int.emod_eq_of_lt hquad.1 hquad.2.1] at had
                      have hic : exactVal env M₀ (.app1 (.initCell .w64) addr) =
                          some (.pair (.pair (.num .bf16 (T b row h ⟨cq, hcq0⟩ : ExtReal ℝ))
                                             (.num .bf16 (T b row h ⟨cq + 1, hcq1⟩ : ExtReal ℝ)))
                                      (.pair (.num .bf16 (T b row h ⟨cq + 2, hcq2⟩ : ExtReal ℝ))
                                             (.num .bf16 (T b row h ⟨cq + 3, hcq3⟩ : ExtReal ℝ)))) := by
                        rw [exactVal_initCell had hquad.1, hquad.2.2]
                      have hc0 : col < sz.Dv := by omega
                      have hc1 : col + 1 < sz.Dv := by omega
                      have hsel : exactVal env M₀ (.app3 .selp g (.const 0) (.app1 hl (.app1 (.initCell .w64) addr))) =
                          some (.pair (.num .bf16 (T b row h ⟨col, hc0⟩ : ExtReal ℝ))
                                      (.num .bf16 (T b row h ⟨col + 1, hc1⟩ : ExtReal ℝ))) := by
                        rw [exactVal_selp_false hg0 (by decide), hbranch.1]
                        by_cases h4 : col % 4 = 0
                        · simp only [h4, ↓reduceIte]
                          rw [exactVal_lo_b64 hic]
                          have heq0 : (⟨cq, hcq0⟩ : Fin sz.Dv) = ⟨col, hc0⟩ := Fin.ext (by dsimp [cq]; simp [h4])
                          have heq1 : (⟨cq + 1, hcq1⟩ : Fin sz.Dv) = ⟨col + 1, hc1⟩ := Fin.ext (by dsimp [cq]; simp [h4])
                          rw [heq0, heq1]
                        · simp only [h4, ↓reduceIte]
                          rw [exactVal_hi_b64 hic]
                          have heq2 : (⟨cq + 2, hcq2⟩ : Fin sz.Dv) = ⟨col, hc0⟩ := Fin.ext (by dsimp [cq]; simp [h4]; omega)
                          have heq3 : (⟨cq + 3, hcq3⟩ : Fin sz.Dv) = ⟨col + 1, hc1⟩ := Fin.ext (by dsimp [cq]; simp [h4]; omega)
                          rw [heq2, heq3]
                      constructor
                      · obtain ⟨r, hr, hfp⟩ := exactVal_bf16x2_shl_lo hsel (Or.inl ⟨_, rfl⟩)
                        exact ⟨r, hr, by rw [hfp]; simp [colVal, hc0]⟩
                      · obtain ⟨r, hr, hfp⟩ := exactVal_bf16x2_and_hi hsel (Or.inl ⟨_, rfl⟩)
                        exact ⟨r, hr, by rw [hfp]; simp [colVal, hc1]⟩
                    · have hDv_m8 := cf.hDv_mod8
                      have hgc : checkSelpGuard rowOff col8 g = true := by
                        split_ifs at hchk with h4 h42
                        · simp only [Bool.and_eq_true] at hchk; exact hchk.1.2
                        · simp only [Bool.and_eq_true] at hchk; exact hchk.1.2
                        · simp at hchk
                      have hg := eval_of_checkSelpGuard cf hcx ht ht_mod hroff hcol8_lt hrow htid hp12 hdiff hdiff2 hgc
                      have hg1 : exactVal env M₀ g = some (.int 1) := by rw [hg, if_neg hcol_in]
                      have hsel : exactVal env M₀ (.app3 .selp g (.const 0) (.app1 hl (.app1 (.initCell .w64) addr))) = some (.int 0) := by
                        rw [exactVal_selp_true hg1]; rfl
                      constructor
                      · obtain ⟨r, hr, hfp⟩ := exactVal_bf16x2_shl_lo hsel (Or.inr ⟨rfl, rfl⟩)
                        exact ⟨r, hr, by rw [hfp]; simp [colVal, show ¬ (col < sz.Dv) by omega]⟩
                      · obtain ⟨r, hr, hfp⟩ := exactVal_bf16x2_and_hi hsel (Or.inr ⟨rfl, rfl⟩)
                        exact ⟨r, hr, by rw [hfp]; simp [colVal, show ¬ (col + 1 < sz.Dv) by omega]⟩
                | _ => simp at hchk
              | _ => simp at hchk
            | _ => simp at hchk
          | _ => simp at hchk
        · simp [hc0] at hchk
      | _ => simp at hchk
    | _ => simp at hchk
  | _ => simp [hu] at hchk

private theorem eval_mkDot4Pairs {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {f g : Nat → ℝ}
    (ps : List (SymTerm × SymTerm × Nat)) (hne : ps ≠ [])
    (hpairs : ∀ p ∈ ps,
      (∃ r, exactVal env M₀ (mkLo p.1) = some r ∧ FP.ofVal .fp32 r = some ((f p.2.2 : ℝ) : ExtReal ℝ)) ∧
      (∃ r, exactVal env M₀ (mkHi p.1) = some r ∧ FP.ofVal .fp32 r = some ((f (p.2.2 + 1) : ℝ) : ExtReal ℝ)) ∧
      (∃ r, exactVal env M₀ (mkLo p.2.1) = some r ∧ FP.ofVal .fp32 r = some ((g p.2.2 : ℝ) : ExtReal ℝ)) ∧
      (∃ r, exactVal env M₀ (mkHi p.2.1) = some r ∧ FP.ofVal .fp32 r = some ((g (p.2.2 + 1) : ℝ) : ExtReal ℝ))) :
    exactVal env M₀ (mkDot4Pairs ps) =
      some (.num .fp32 (((ps.map fun p => f p.2.2 * g p.2.2 + f (p.2.2 + 1) * g (p.2.2 + 1)).sum : ℝ) : ExtReal ℝ)) := by
  induction ps with
  | nil => exact absurd rfl hne
  | cons p rest ih =>
    rcases p with ⟨ta, tb, col⟩
    obtain ⟨⟨ral, hral, hfal⟩, ⟨rah, hrah, hfah⟩, ⟨rbl, hrbl, hfbl⟩, ⟨rbh, hrbh, hfbh⟩⟩ := hpairs (ta, tb, col) (List.mem_cons_self ..)
    cases rest with
    | nil =>
      dsimp only [mkDot4Pairs, List.map, List.sum_cons, List.sum_nil, add_zero]
      have hmul := exactVal_fbin_mul_f32 (m := fmaMod) rfl rfl hrah hrbh hfah hfbh
      have hfma := exactVal_ffma_f32 (m := fmaMod) rfl rfl hral hrbl hmul hfal hfbl rfl
      rw [hfma]; congr 2; exact congrArg (fun x : ℝ => (x : ExtReal ℝ)) (by ring)
    | cons p2 rest2 =>
      have ih' := ih (List.cons_ne_nil p2 rest2) (fun q hq => hpairs q (List.mem_cons_of_mem _ hq))
      dsimp only [mkDot4Pairs]
      have h1 := exactVal_ffma_f32 (m := fmaMod) rfl rfl hral hrbl ih' hfal hfbl rfl
      have h2 := exactVal_ffma_f32 (m := fmaMod) rfl rfl hrah hrbh h1 hfah hfbh rfl
      rw [h2]; congr 2
      simp only [List.map_cons, List.sum_cons]
      exact congrArg (fun x : ℝ => (x : ExtReal ℝ)) (by ring)

private theorem sum_pairs_eq_range128 (f : Nat → ℝ) :
    let cols : List Nat := (pairsW0.map fun p => p.2.2)
    let blk (k : Nat) : ℝ := ((cols.drop (4 * k)).take 4 |>.map fun c => f c + f (c + 1)).sum
    (((blk 0 + blk 1) + (blk 2 + blk 3)) + ((blk 4 + blk 5) + (blk 6 + blk 7))) +
    (((blk 8 + blk 9) + (blk 10 + blk 11)) + ((blk 12 + blk 13) + (blk 14 + blk 15))) =
      ∑ col ∈ Finset.range 128, f col := by
  intro cols blk
  have hcol_list : cols =
      [6, 4, 2, 0, 70, 68, 66, 64, 38, 36, 34, 32, 102, 100, 98, 96,
       22, 20, 18, 16, 86, 84, 82, 80, 54, 52, 50, 48, 118, 116, 114, 112,
       14, 12, 10, 8, 78, 76, 74, 72, 46, 44, 42, 40, 110, 108, 106, 104,
       30, 28, 26, 24, 94, 92, 90, 88, 62, 60, 58, 56, 126, 124, 122, 120] := rfl
  have hgrp : ∀ a : Nat,
      (f (a + 6) + f (a + 7)) + ((f (a + 4) + f (a + 5)) + ((f (a + 2) + f (a + 3)) + (f a + f (a + 1)))) =
      ∑ c ∈ Finset.range 8, f (a + c) := fun a => by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  have h8x16 : ∑ m ∈ Finset.range 16, ∑ c ∈ Finset.range 8, f (8 * m + c) = ∑ col ∈ Finset.range 128, f col := by
    have hgo : ∀ n : Nat, ∑ m ∈ Finset.range n, ∑ c ∈ Finset.range 8, f (8 * m + c) = ∑ k ∈ Finset.range (8 * n), f k := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, show 8 * (n + 1) = 8 * n + 8 by omega, Finset.sum_range_add]
    exact hgo 16
  rw [← h8x16]
  dsimp only [blk]; rw [hcol_list]
  simp only [List.drop, List.take, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h0  := hgrp 0;  have h8  := hgrp 8;  have h16 := hgrp 16; have h24 := hgrp 24
  have h32 := hgrp 32; have h40 := hgrp 40; have h48 := hgrp 48; have h56 := hgrp 56
  have h64 := hgrp 64; have h72 := hgrp 72; have h80 := hgrp 80; have h88 := hgrp 88
  have h96 := hgrp 96; have h104 := hgrp 104; have h112 := hgrp 112; have h120 := hgrp 120
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.add_zero] at h0 h8 h16 h24 h32 h40 h48 h56 h64 h72 h80 h88 h96 h104 h112 h120 ⊢
  linarith

private theorem eval_dot_write {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {i : FlashAttnBwdPreprocess_In ℝ sz.B sz.H sz.Dv sz.Lq} {cid : Dim3} {t rowOff : Nat}
    {env : Var → Option (Val ℝ)} {cond w_val : SymTerm}
    {doAtoms oAtoms : List (SymTerm × Nat)} {ps : List (SymTerm × SymTerm × Nat)}
    (cf : CoreFacts L M₀ sz i) (hcells : MemRead.CellsDisjoint M₀)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (ht : t < 256) (ht_mod : t % 16 = 0) (hroff : rowOff < 80)
    (htid : env .tid = some (.int t))
    (hp12 : exactVal env M₀ (.var (.param 12 .w32)) = some (.int (sz.Dv : ℤ)))
    (hdiff : exactVal env M₀ t_9 = some (.int (((sz.Lq : ℤ) - ((80 * cid.x : Nat) : ℤ)) % 2 ^ 32)))
    (hdiff2 : exactVal env M₀ t_9 = some (.int (((sz.Lq : ℤ) - ((80 * cid.x : Nat) : ℤ)) % 2 ^ 32)))
    (hcond : exactVal env M₀ cond = some (.int (if 80 * cid.x + rowOff + t / 16 < sz.Lq then 1 else 0)))
    (hatDo : ∀ p ∈ doAtoms, exactVal env M₀ p.1 = some (.int ((match p.2 with
      | 0 => paramInt L 48 .w64
      | 1 => 2 * (((80 * cid.x + rowOff + t / 16 : Nat) : ℤ) * sb64 L 56)
      | 2 => 2 * ((cid.y : ℤ) * sb64 L 64)
      | _ => 2 * ((cid.z : ℤ) * sb64 L 72)) % 2 ^ 64)))
    (hatO : ∀ p ∈ oAtoms, exactVal env M₀ p.1 = some (.int ((match p.2 with
      | 0 => paramInt L 0 .w64
      | 1 => 2 * (((80 * cid.x + rowOff + t / 16 : Nat) : ℤ) * sb64 L 24)
      | 2 => 2 * ((cid.y : ℤ) * sb64 L 32)
      | _ => 2 * ((cid.z : ℤ) * sb64 L 40)) % 2 ^ 64)))
    (htab : (symEq w_val (mkDotWriteVal cond ps) &&
      ps.all fun (ta, tb, col) => checkSelpLoad rowOff col doAtoms ta && checkSelpLoad rowOff col oAtoms tb) = true)
    (hlen : ps.length = 64)
    (hcols : (ps.map fun p => p.2.2) = (pairsW0.map fun p => p.2.2)) :
    let b : Fin sz.B := ⟨cid.z, by rw [← cf.hgz]; exact hcz⟩
    let h : Fin sz.H := ⟨cid.y, by rw [← cf.hgy]; exact hcy⟩
    let row : Nat := 80 * cid.x + rowOff + t / 16
    ∃ v : Val ℝ, exactVal env M₀ w_val = some v ∧
      FP.ofVal .fp32 v = some (if hr : row < sz.Lq then
        ((∑ e : Fin sz.Dv, i.dout b ⟨row, hr⟩ h e * i.o b ⟨row, hr⟩ h e : ℝ) : ExtReal ℝ)
      else ((0 : ℝ) : ExtReal ℝ)) := by
  intro b h row
  simp only [Bool.and_eq_true] at htab
  rw [symEq_eq htab.1]
  by_cases hrow : row < sz.Lq
  · have hcond1 : exactVal env M₀ cond = some (.int 1) := by rw [hcond, if_pos hrow]
    dsimp only [mkDotWriteVal]
    rw [exactVal_selp_true hcond1]
    set rowF : Fin sz.Lq := ⟨row, hrow⟩
    have hcol_props : ∀ col ∈ (pairsW0.map fun p => p.2.2), col < 128 ∧ col % 2 = 0 := by
      have hall : (pairsW0.all fun p => decide (p.2.2 < 128 ∧ p.2.2 % 2 = 0)) = true := by decide
      intro col hmem; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
      exact of_decide_eq_true (List.all_eq_true.mp hall p hp)
    have hpair_ev : ∀ p ∈ ps,
        (∃ r, exactVal env M₀ (mkLo p.1) = some r ∧ FP.ofVal .fp32 r = some ((colVal b rowF h i.dout p.2.2 : ℝ) : ExtReal ℝ)) ∧
        (∃ r, exactVal env M₀ (mkHi p.1) = some r ∧ FP.ofVal .fp32 r = some ((colVal b rowF h i.dout (p.2.2 + 1) : ℝ) : ExtReal ℝ)) ∧
        (∃ r, exactVal env M₀ (mkLo p.2.1) = some r ∧ FP.ofVal .fp32 r = some ((colVal b rowF h i.o p.2.2 : ℝ) : ExtReal ℝ)) ∧
        (∃ r, exactVal env M₀ (mkHi p.2.1) = some r ∧ FP.ofVal .fp32 r = some ((colVal b rowF h i.o (p.2.2 + 1) : ℝ) : ExtReal ℝ)) := by
      intro p hp
      have hchk := List.all_eq_true.mp htab.2 p hp
      simp only [Bool.and_eq_true] at hchk
      have hcmem : p.2.2 ∈ (pairsW0.map fun q => q.2.2) := by
        rw [← hcols]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
      obtain ⟨hclt, hcev⟩ := hcol_props p.2.2 hcmem
      have hdo := eval_of_checkSelpLoad (isDout := true) cf hcells hcx hcy hcz ht ht_mod hroff hrow hclt hcev htid hp12 hdiff hdiff2 (by simpa using hatDo) hchk.1
      have ho  := eval_of_checkSelpLoad (isDout := false) cf hcells hcx hcy hcz ht ht_mod hroff hrow hclt hcev htid hp12 hdiff hdiff2 (by simpa using hatO) hchk.2
      exact ⟨hdo.1, hdo.2, ho.1, ho.2⟩
    have hblk : ∀ k : Nat, k < 16 →
        let sl := (ps.drop (4 * k)).take 4
        exactVal env M₀ (mkDot4Pairs sl) =
          some (.num .fp32 (((((pairsW0.map fun p => p.2.2).drop (4 * k)).take 4 |>.map fun c =>
            colVal b rowF h i.dout c * colVal b rowF h i.o c +
            colVal b rowF h i.dout (c + 1) * colVal b rowF h i.o (c + 1)).sum : ℝ) : ExtReal ℝ)) := by
      intro k hk sl
      have hsl_ne : sl ≠ [] := by
        intro hemp; have h1 : sl.length = 0 := by rw [hemp]; rfl
        simp only [sl, List.length_take, List.length_drop, hlen] at h1; omega
      have hsl_sub : ∀ p ∈ sl, p ∈ ps := fun p hp => List.mem_of_mem_drop (List.mem_of_mem_take hp)
      have hev := eval_mkDot4Pairs sl hsl_ne (fun p hp => hpair_ev p (hsl_sub p hp))
      rw [hev]; congr 3
      dsimp only [sl]
      rw [← hcols, List.map_take, List.map_drop, List.map_take, List.map_drop, List.map_map]; rfl
    have b0  := hblk 0  (by decide); have b1  := hblk 1  (by decide)
    have b2  := hblk 2  (by decide); have b3  := hblk 3  (by decide)
    have b4  := hblk 4  (by decide); have b5  := hblk 5  (by decide)
    have b6  := hblk 6  (by decide); have b7  := hblk 7  (by decide)
    have b8  := hblk 8  (by decide); have b9  := hblk 9  (by decide)
    have b10 := hblk 10 (by decide); have b11 := hblk 11 (by decide)
    have b12 := hblk 12 (by decide); have b13 := hblk 13 (by decide)
    have b14 := hblk 14 (by decide); have b15 := hblk 15 (by decide)
    have a01 := exactVal_fbin_add_f32 (m := fmaMod) rfl b0  b1  rfl rfl
    have a23 := exactVal_fbin_add_f32 (m := fmaMod) rfl b2  b3  rfl rfl
    have a45 := exactVal_fbin_add_f32 (m := fmaMod) rfl b4  b5  rfl rfl
    have a67 := exactVal_fbin_add_f32 (m := fmaMod) rfl b6  b7  rfl rfl
    have a89 := exactVal_fbin_add_f32 (m := fmaMod) rfl b8  b9  rfl rfl
    have aab := exactVal_fbin_add_f32 (m := fmaMod) rfl b10 b11 rfl rfl
    have acd := exactVal_fbin_add_f32 (m := fmaMod) rfl b12 b13 rfl rfl
    have aef := exactVal_fbin_add_f32 (m := fmaMod) rfl b14 b15 rfl rfl
    have q0 := exactVal_fbin_add_f32 (m := fmaMod) rfl a01 a23 rfl rfl
    have q1 := exactVal_fbin_add_f32 (m := fmaMod) rfl a45 a67 rfl rfl
    have q2 := exactVal_fbin_add_f32 (m := fmaMod) rfl a89 aab rfl rfl
    have q3 := exactVal_fbin_add_f32 (m := fmaMod) rfl acd aef rfl rfl
    have hL := exactVal_fbin_add_f32 (m := fmaMod) rfl q0 q1 rfl rfl
    have hR := exactVal_fbin_add_f32 (m := fmaMod) rfl q2 q3 rfl rfl
    have hT := exactVal_fbin_add_f32 (m := fmaMod) rfl hL hR rfl rfl
    refine ⟨_, hT, ?_⟩
    simp only [FP.ofVal, ↓reduceIte, hrow, ↓reduceDIte]
    congr 1
    apply congrArg (fun x : ℝ => (x : ExtReal ℝ))
    rw [sum_pairs_eq_range128 (fun c => colVal b rowF h i.dout c * colVal b rowF h i.o c)]
    have hDv_le := cf.hDv_le
    rw [show (128 : Nat) = sz.Dv + (128 - sz.Dv) by omega, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range (128 - sz.Dv),
        colVal b rowF h i.dout (sz.Dv + x) * colVal b rowF h i.o (sz.Dv + x) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [colVal, show ¬ (sz.Dv + x < sz.Dv) by omega]
    rw [htail, add_zero, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc_lt := Finset.mem_range.mp hc
    simp only [colVal, hc_lt, ↓reduceDIte, rowF]
  · have hcond0 : exactVal env M₀ cond = some (.int 0) := by rw [hcond, if_neg hrow]
    dsimp only [mkDotWriteVal]
    rw [exactVal_selp_false hcond0 (by decide)]
    refine ⟨.int 0, rfl, ?_⟩
    simp only [hrow, ↓reduceDIte]
    exact PtxSem.Symbolic.Reconstruct.FinalValue.FP.ofVal_fp32_int_zero

private theorem finish_dsoftmax_write {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : FlashAttnBwdPreprocess_In ℝ sz.B sz.H sz.Dv sz.Lq}
    {cid : Dim3} {row : Nat} {env : Var → Option (Val ℝ)} {w_val : SymTerm}
    {layout : Spec.Layout ((memSpec (𝕜 := ℝ)).State sz) ((memSpec (𝕜 := ℝ)).In sz) ((memSpec (𝕜 := ℝ)).Out sz)}
    {view : Spec.TensorLayout (Spec.Outcome ((memSpec (𝕜 := ℝ)).State sz) ((memSpec (𝕜 := ℝ)).In sz) ((memSpec (𝕜 := ℝ)).Out sz))}
    {idx : List ℤ}
    (cf : CoreFacts L M₀ sz i)
    (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (hlay : ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout)
    (hview : layout.outputs[0]? = some view)
    (hidx_eq : idx = [(cid.z : ℤ), (cid.y : ℤ), (row : ℤ)])
    (hval : ∃ v : Val ℝ, exactVal env M₀ w_val = some v ∧
      FP.ofVal .fp32 v = some (if hr : row < sz.Lq then
        ((∑ e : Fin sz.Dv, i.dout ⟨cid.z, by rw [← cf.hgz]; exact hcz⟩ ⟨row, hr⟩ ⟨cid.y, by rw [← cf.hgy]; exact hcy⟩ e *
          i.o ⟨cid.z, by rw [← cf.hgz]; exact hcz⟩ ⟨row, hr⟩ ⟨cid.y, by rw [← cf.hgy]; exact hcy⟩ e : ℝ) : ExtReal ℝ)
      else ((0 : ℝ) : ExtReal ℝ))) :
    ∃ v : Val ℝ, exactVal env M₀ w_val = some v ∧
      ∀ k < 1, ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
        ∃ u : Val ℝ, valLaneOf 1 k v = some u ∧
          ∀ f_layout, view.f_layout = some f_layout →
            ∀ p target, eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) →
              SrcValue.Same (decodeVal target u)
                ⌞(view.tensor ⟨s, i, ((memSpec (𝕜 := ℝ)).spec sz).f_machine s i, ((memSpec (𝕜 := ℝ)).spec sz).f_math s i⟩)[e]⌟ := by
  obtain ⟨v, hv_ev, hv_fp⟩ := hval
  refine ⟨v, hv_ev, ?_⟩
  intro k hk e he
  have hk0 : k = 0 := by omega
  subst hk0; rw [hidx_eq] at he
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec, Spec.TensorLayout.withAllocation] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  dsimp only [List.getElem?_cons_zero] at hview
  injection hview with hview_eq; subst hview_eq
  rcases e with ⟨be, he', re, ⟨⟩⟩
  dsimp only [bumpLast, Shape.Index.toInts] at he
  injection he with hbe he
  injection he with hhe he
  injection he with hre _
  have hbe_eq : be = ⟨cid.z, by rw [← cf.hgz]; exact hcz⟩ := Fin.ext (Int.ofNat.inj hbe)
  have hhe_eq : he' = ⟨cid.y, by rw [← cf.hgy]; exact hcy⟩ := Fin.ext (Int.ofNat.inj hhe)
  have hre_eq : (re : Nat) = row := Int.ofNat.inj hre
  subst hbe_eq; subst hhe_eq
  have htarget_fp32 : ∀ (offExpr : Layout.Expr) (p : ℤ) (target : SrcType),
      eval binding params L M₀ (Layout.Expr.var "ptr_dPsum" + offExpr) = some (.pointer p target) →
      target = .float .fp32 := by
    intro offExpr p target hev
    dsimp only [Spec.Lowering.eval] at hev
    cases h1 : srcVar binding params L "ptr_dPsum" with
    | none => simp [h1] at hev
    | some v1 =>
      rw [h1] at hev
      cases h2 : eval binding params L M₀ offExpr with
      | none => simp [h2] at hev
      | some v2 =>
        rw [h2] at hev
        have hv1 : ∃ p0, v1 = .pointer p0 (.float .fp32) := by
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at h1
          cases hm : MemRead.intAt? L.param 80 .w64 with
          | none => simp [hm] at h1
          | some z => simp [hm] at h1; exact ⟨z, h1.symm⟩
        obtain ⟨p0, rfl⟩ := hv1
        cases v2 with
        | int off => simp [SrcValue.add, SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.fp32] at hev; exact hev.2.symm
        | _ => simp [SrcValue.add] at hev
  refine ⟨v, valLaneOf_span1 v, fun f_l _ p target hev => ?_⟩
  dsimp (config := { instances := true }) only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
    Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, cast_eq] at hev ⊢
  rw [htarget_fp32 _ p target hev, Spec.Lowering.srcValue_real]
  refine srcValue_same_float_ofVal hv_fp ?_
  have hsq := cf.hseqq ⟨cid.z, by rw [← cf.hgz]; exact hcz⟩
  by_cases hr : row < sz.Lq
  · have hr' : (re : Nat) < i.seqlen_q ⟨cid.z, by rw [← cf.hgz]; exact hcz⟩ ∧ (re : Nat) < sz.Lq := by rw [hsq]; omega
    simp only [hr, ↓reduceDIte]
    rw [dif_pos hr']
    have hre_f : (⟨(re : Nat), hr'.2⟩ : Fin sz.Lq) = ⟨row, hr⟩ := Fin.ext hre_eq
    rw [hre_f]
  · have hr' : ¬ ((re : Nat) < i.seqlen_q ⟨cid.z, by rw [← cf.hgz]; exact hcz⟩ ∧ (re : Nat) < sz.Lq) := by rw [hsq]; omega
    simp only [hr, ↓reduceDIte]
    rw [dif_neg hr']

/-! ## 5. Exact `softmax_lse_log2` Evaluation (`w_5`) -/

private theorem ofVal_fp32_neginf_local : FP.ofVal (𝕜 := ℝ) .fp32 (.int 4286578688) = some (⊥ : ExtReal ℝ) := by
  dsimp only [FP.ofVal]; unfold FP.ofBits
  have h1 : FloatFormat.fp32.nonFinite = .ieee ∧
      (4286578688 : ℤ) % 2 ^ FloatBits.width FloatFormat.fp32 = (FP.negInf FloatFormat.fp32 : ℤ) := by decide
  rw [if_pos h1]

private theorem ofVal_fp32_posinf_local : FP.ofVal (𝕜 := ℝ) .fp32 (.int 2139095040) = some (⊤ : ExtReal ℝ) := by
  dsimp only [FP.ofVal]; unfold FP.ofBits
  have h1 : ¬ (FloatFormat.fp32.nonFinite = .ieee ∧
      (2139095040 : ℤ) % 2 ^ FloatBits.width FloatFormat.fp32 = (FP.negInf FloatFormat.fp32 : ℤ)) := by decide
  have h2 : FloatFormat.fp32.nonFinite = .ieee ∧
      (2139095040 : ℤ) % 2 ^ FloatBits.width FloatFormat.fp32 = (FP.posInf FloatFormat.fp32 : ℤ) := by decide
  rw [if_neg h1, if_pos h2]

private theorem evalVal_fsetp_eq_neginf {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {x : SymTerm} {vx : Val ℝ} {xr : ExtReal ℝ}
    (hx : x.evalVal env M₀ = some vx) (hxr : FP.ofVal .fp32 vx = some xr) :
    (SymTerm.app2 (.fsetp .eq false .f32 false) x (.const 4286578688)).evalVal env M₀ =
      some (.int (if xr = ⊥ then 1 else 0)) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, hx, Option.bind_some]
  simpa [Cmp.eval] using evalVal_fsetp_f32 env M₀ .eq false hxr ofVal_fp32_neginf_local

private theorem lse_guard_facts {cuts : CutVal} {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {i : FlashAttnBwdPreprocess_In ℝ sz.B sz.H sz.Dv sz.Lq} {cid : Dim3} {t : Nat}
    (cf : CoreFacts L M₀ sz i)
    (hcx : cid.x < L.nctaid.x) (ht : t < 256)
    (hguard : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ w_5.guard) :
    t < 80 ∧ 80 * cid.x + t < sz.R := by
  set envW := cutIterEnv cuts L cid t none 0
  have htid_w : exactVal envW M₀ (.var .tid) = some (.int t) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcx_w : exactVal envW M₀ (.var (.sreg .ctaidX)) = some (.int cid.x) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hp8_w : exactVal envW M₀ (.var (.param 8 .w32)) = some (.int (sz.Lq : ℤ)) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_8]
  have hgt : exactVal envW M₀ t_1194 = some (.int (if 79 < t then 1 else 0)) := by
    unfold t_1194
    have h := exactVal_setp_s32 (c := .gt) htid_w (exactVal_const envW M₀ 79)
      (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Cmp.eval, decide_eq_true_eq] at h
    have hiff : (((79 : ℤ) < (t : ℤ))) ↔ (79 < t) := by omega
    simpa only [hiff] using h
  have hdiff_r_ev : exactVal envW M₀
      (.app2 (.ibin .add { basic := .s, width := .w32 })
        (.app3 (.madLo { basic := .s, width := .w32 }) (.var (.sreg .ctaidX)) (.const 4294967216) t_1195)
        (.app2 (.ibin .sub { basic := .s, width := .w32 })
          (.app2 (.ibin .mulLo { basic := .s, width := .w32 })
            (.app2 (.ibin .add { basic := .s, width := .w32 })
              (.app2 (.shr { basic := .s, width := .w32 }) t_1196 (.const 5))
              (.app2 (.shr { basic := .u, width := .w32 }) t_1196 (.const 31)))
            (.const 80))
          t_1195)) =
      some (.int ((sz.R - 80 * cid.x : Nat) : ℤ)) := by
    have hadd : exactVal envW M₀ t_1195 = some (.int ((sz.Lq + 79 : Nat) : ℤ)) := by
      unfold t_1195
      refine exactVal_app2_int rfl hp8_w (exactVal_const _ _ _) ?_
      dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [Width.bits, ↓reduceIte, Option.some.injEq]
      rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; have := cf.hLq_safe; omega),
          toSigned_of_lt (w := .w32) (by decide)]
      rw [Int.emod_eq_of_lt (by omega) (by have := cf.hLq_safe; omega)]; push_cast; ring
    have hmh : exactVal envW M₀ t_1196 = some (.int ((((sz.Lq + 79 : Nat) : ℤ) * 1717986919) / 2 ^ 32)) := by
      unfold t_1196
      refine exactVal_app2_int rfl hadd (exactVal_const _ _ _) ?_
      dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [Width.bits, ↓reduceIte, Option.some.injEq]
      rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; have := cf.hLq_safe; omega),
          toSigned_of_lt (w := .w32) (by decide)]
      exact Int.emod_eq_of_lt (by omega) (by have := cf.hLq_safe; omega)
    have hq_nn : 0 ≤ (((sz.Lq + 79 : Nat) : ℤ) * 1717986919) / 2 ^ 32 := by omega
    have hq_lt : (((sz.Lq + 79 : Nat) : ℤ) * 1717986919) / 2 ^ 32 < 2 ^ 31 := by have := cf.hLq_safe; omega
    have hshr5 : exactVal envW M₀ (.app2 (.shr { basic := .s, width := .w32 }) t_1196 (.const 5)) =
        some (.int (((((sz.Lq + 79 : Nat) : ℤ) * 1717986919) / 2 ^ 32) / 32)) := by
      refine exactVal_app2_int rfl hmh (exactVal_const _ _ _) ?_
      dsimp only [Fn2.eval, ITy.read]; simp only [Width.bits, ↓reduceIte, Option.some.injEq]
      rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
      simp only [show (5 : ℤ).toNat = 5 from rfl, show min 5 32 = 5 from rfl]
      rw [show (2 ^ 5 : ℤ) = 32 from rfl, Int.emod_eq_of_lt (by omega) (by omega)]
    have hshr31 : exactVal envW M₀ (.app2 (.shr { basic := .u, width := .w32 }) t_1196 (.const 31)) = some (.int 0) := by
      refine exactVal_app2_int rfl hmh (exactVal_const _ _ _) ?_
      dsimp only [Fn2.eval, ITy.read]; simp only [Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
      simp only [show (31 : ℤ).toNat = 31 from rfl, show min 31 32 = 31 from rfl]
      have hz : ((((sz.Lq + 79 : Nat) : ℤ) * 1717986919) / 2 ^ 32) / 2 ^ 31 = 0 := by omega
      rw [hz]; rfl
    have hdiv80 : ((((sz.Lq + 79 : Nat) : ℤ) * 1717986919) / 2 ^ 32) / 32 = ((sz.Lq + 79) / 80 : Nat) := by
      have := cf.hLq_safe; omega
    have hadd_q : exactVal envW M₀ (.app2 (.ibin .add { basic := .s, width := .w32 })
        (.app2 (.shr { basic := .s, width := .w32 }) t_1196 (.const 5))
        (.app2 (.shr { basic := .u, width := .w32 }) t_1196 (.const 31))) =
        some (.int (((sz.Lq + 79) / 80 : Nat) : ℤ)) := by
      rw [hdiv80] at hshr5
      refine exactVal_app2_int rfl hshr5 hshr31 ?_
      dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [Width.bits, ↓reduceIte, Option.some.injEq]
      rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; have := cf.hLq_safe; omega),
          toSigned_of_lt (w := .w32) (by decide)]
      rw [add_zero, Int.emod_eq_of_lt (by omega) (by have := cf.hLq_safe; omega)]
    have hR_val : exactVal envW M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 })
          (.app2 (.shr { basic := .s, width := .w32 }) t_1196 (.const 5))
          (.app2 (.shr { basic := .u, width := .w32 }) t_1196 (.const 31)))
        (.const 80)) = some (.int (sz.R : ℤ)) := by
      refine exactVal_app2_int rfl hadd_q (exactVal_const _ _ _) ?_
      dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [Width.bits, ↓reduceIte, Option.some.injEq]
      rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; have := cf.hLq_safe; omega),
          toSigned_of_lt (w := .w32) (by decide)]
      have hR_eq := cf.hR_eq; have hNM_eq := cf.hNM_eq
      rw [show ((((sz.Lq + 79) / 80 : Nat) : ℤ) * 80) = (sz.R : ℤ) by omega]
      exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hLq_safe; omega)
    have hmad : exactVal envW M₀ (.app3 (.madLo { basic := .s, width := .w32 }) (.var (.sreg .ctaidX)) (.const 4294967216) t_1195) =
        some (.int ((((sz.Lq + 79 : Nat) : ℤ) - ((80 * cid.x : Nat) : ℤ)) % 2 ^ 32)) := by
      have h := exactVal_madLo_s32 hcx_w (exactVal_const envW M₀ 4294967216) hadd
      rw [h]; congr 2
      rw [show (cid.x : ℤ) * 4294967216 + ((sz.Lq + 79 : Nat) : ℤ) = (((sz.Lq + 79 : Nat) : ℤ) - ((80 * cid.x : Nat) : ℤ)) + (cid.x : ℤ) * 2 ^ 32 by push_cast; ring,
          Int.add_mul_emod_self_right]
    have hsub : exactVal envW M₀ (.app2 (.ibin .sub { basic := .s, width := .w32 })
        (.app2 (.ibin .mulLo { basic := .s, width := .w32 })
          (.app2 (.ibin .add { basic := .s, width := .w32 })
            (.app2 (.shr { basic := .s, width := .w32 }) t_1196 (.const 5))
            (.app2 (.shr { basic := .u, width := .w32 }) t_1196 (.const 31)))
          (.const 80))
        t_1195) = some (.int (((sz.R : ℤ) - ((sz.Lq + 79 : Nat) : ℤ)) % 2 ^ 32)) := by
      refine exactVal_app2_int rfl hR_val hadd ?_
      dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [Width.bits, ↓reduceIte, Option.some.injEq]
      rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; have := cf.hR_eq; have := cf.hNM_eq; have := cf.hLq_safe; omega),
          toSigned_of_lt (w := .w32) (by simp [Width.bits]; have := cf.hLq_safe; omega)]
    refine exactVal_app2_int rfl hmad hsub ?_
    dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [Width.bits, ↓reduceIte, Option.some.injEq]
    have hts1 : toSigned .w32 ((((sz.Lq + 79 : Nat) : ℤ) - ((80 * cid.x : Nat) : ℤ)) % 2 ^ 32) % 2 ^ 32 =
        (((sz.Lq + 79 : Nat) : ℤ) - ((80 * cid.x : Nat) : ℤ)) % 2 ^ 32 := by
      rw [toSigned_w32_mod, Int.emod_emod]
    have hts2 : toSigned .w32 (((sz.R : ℤ) - ((sz.Lq + 79 : Nat) : ℤ)) % 2 ^ 32) % 2 ^ 32 =
        ((sz.R : ℤ) - ((sz.Lq + 79 : Nat) : ℤ)) % 2 ^ 32 := by
      rw [toSigned_w32_mod, Int.emod_emod]
    rw [Int.add_emod, hts1, hts2, ← Int.add_emod]
    have hsum : (((sz.Lq + 79 : Nat) : ℤ) - ((80 * cid.x : Nat) : ℤ)) + ((sz.R : ℤ) - ((sz.Lq + 79 : Nat) : ℤ)) =
        ((sz.R - 80 * cid.x : Nat) : ℤ) := by
      have := cf.hR_eq; have := cf.hgx; omega
    rw [hsum, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hR_eq; have := cf.hNM_eq; have := cf.hLq_safe; omega)]
  have hge_r := exactVal_setp_s32 (c := .ge) htid_w hdiff_r_ev
    (Nat.cast_nonneg _) (by omega) (by omega) (by have := cf.hR_eq; have := cf.hNM_eq; have := cf.hLq_safe; omega)
  simp only [Cmp.eval, decide_eq_true_eq] at hge_r
  have hge_iff : (((sz.R - 80 * cid.x : Nat) : ℤ) ≤ (t : ℤ)) ↔ (sz.R - 80 * cid.x ≤ t) := by omega
  simp only [hge_iff] at hge_r
  have hor := exactVal_pbin_or hgt hge_r (by split_ifs <;> simp) (by split_ifs <;> simp)
  have hpnot := exactVal_pnot hor (by split_ifs <;> simp)
  have hg_ex : exactVal envW M₀ w_5.guard = some (.int 1) := by
    rw [exactVal, readExp_of_noMathOps (by decide)]; exact hguard
  change exactVal envW M₀ (.app1 .pnot (.app2 (.pbin .or) t_1194 _)) = some (.int 1) at hg_ex
  rw [hpnot, Option.some.injEq, Val.int.injEq] at hg_ex
  have hR_ge : 80 * cid.x ≤ sz.R := by have := cf.hR_eq; have := cf.hgx; omega
  by_cases h1 : 79 < t
  · simp [h1] at hg_ex
  · by_cases h2 : sz.R - 80 * cid.x ≤ t
    · simp [h1, h2] at hg_ex
    · omega

private theorem lse_indices_at {cuts : CutVal} {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {i : FlashAttnBwdPreprocess_In ℝ sz.B sz.H sz.Dv sz.Lq} {cid : Dim3} {t : Nat} {idx : List ℤ}
    (cf : CoreFacts L M₀ sz i)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (ht : t < 256)
    (hidx : w_5.elem.indicesAt (cutIterEnv cuts L cid t none 0) M₀ = some idx) :
    idx = [(cid.z : ℤ), (cid.y : ℤ), ((80 * cid.x + t : Nat) : ℤ)] := by
  set envW := cutIterEnv cuts L cid t none 0
  have htid_v : exactVal envW M₀ (.var .tid) = some (.int t) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcx_v : exactVal envW M₀ (.var (.sreg .ctaidX)) = some (.int cid.x) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcy_v : exactVal envW M₀ (.var (.sreg .ctaidY)) = some (.int cid.y) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcz_v : exactVal envW M₀ (.var (.sreg .ctaidZ)) = some (.int cid.z) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have ht3 : exactVal envW M₀ t_3 = some (.int cid.z) := by
    unfold t_3; exact exactVal_cvt_w32_to_w64 (Nat.cast_nonneg _) (by have := cf.hgz; have := cf.hB_lt; omega) hcz_v
  have ht4 : exactVal envW M₀ t_4 = some (.int cid.y) := by
    unfold t_4; exact exactVal_cvt_w32_to_w64 (Nat.cast_nonneg _) (by have := cf.hgy; have := cf.hH_lt; omega) hcy_v
  have ht6 : exactVal envW M₀ t_6 = some (.int cid.x) := by
    unfold t_6; exact exactVal_cvt_w32_to_w64 (Nat.cast_nonneg _) (by have := cf.hgx; have := cf.hNM_eq; have := cf.hLq_safe; omega) hcx_v
  have ht7 : exactVal envW M₀ t_7 = some (.int ((80 * cid.x : Nat) : ℤ)) := by
    unfold t_7
    have hm := exactVal_mulLo_s64_mod ht6 (exactVal_const envW M₀ 80)
    rw [hm]; congr 2
    rw [show (cid.x : ℤ) * 80 = ((80 * cid.x : Nat) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hgx; have := cf.hNM_eq; have := cf.hLq_safe; omega)]
  have htid64 : exactVal envW M₀ t_1197 = some (.int t) := by
    unfold t_1197; exact exactVal_cvt_w32_to_w64 (Nat.cast_nonneg _) (by omega) htid_v
  have hadd : exactVal envW M₀ (.app2 (.ibin .add { basic := .s, width := .w64 }) t_7 t_1197) =
      some (.int ((80 * cid.x + t : Nat) : ℤ)) := by
    have h := exactVal_add_w64_mod (bas := .s) ht7 htid64
    rw [h]; congr 2
    rw [Int.emod_eq_of_lt (by omega) (by have := cf.hgx; have := cf.hNM_eq; have := cf.hLq_safe; omega)]; push_cast; omega
  have to_ei : ∀ {x : SymTerm} {z : ℤ}, noMathOps x = true → exactVal envW M₀ x = some (.int z) →
      evalInt envW M₀ x = some z := fun hnm hx => by
    rw [exactVal, readExp_of_noMathOps hnm] at hx; simp [evalInt, hx]
  have hi0 := to_ei (by decide) ht3
  have hi1 := to_ei (by decide) ht4
  have hi2 := to_ei (by decide) hadd
  change ([t_3, t_4, _].mapM (evalInt envW M₀)) = some idx at hidx
  simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, hi0, hi1, hi2,
    Option.bind_some, Option.pure_def, Option.some.injEq] at hidx
  exact hidx.symm

private theorem finish_lse_write {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : FlashAttnBwdPreprocess_In ℝ sz.B sz.H sz.Dv sz.Lq}
    {cid : Dim3} {t : Nat} {env : Var → Option (Val ℝ)}
    {layout : Spec.Layout ((memSpec (𝕜 := ℝ)).State sz) ((memSpec (𝕜 := ℝ)).In sz) ((memSpec (𝕜 := ℝ)).Out sz)}
    {view : Spec.TensorLayout (Spec.Outcome ((memSpec (𝕜 := ℝ)).State sz) ((memSpec (𝕜 := ℝ)).In sz) ((memSpec (𝕜 := ℝ)).Out sz))}
    {idx : List ℤ}
    (cf : CoreFacts L M₀ sz i)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (ht_bm : t < 80)
    (htid_env : env .tid = some (.int t))
    (hcx_env : exactVal env M₀ (.var (.sreg .ctaidX)) = some (.int cid.x))
    (hb64_env : exactVal env M₀ t_16 = some (.int cid.z))
    (hh64_env : exactVal env M₀ t_18 = some (.int cid.y))
    (hp120_env : exactVal env M₀ (.var (.param 120 .w64)) = some (.int (paramInt L 120 .w64)))
    (hp128_env : exactVal env M₀ (.var (.param 128 .w64)) = some (.int (paramInt L 128 .w64)))
    (hp136_env : exactVal env M₀ (.var (.param 136 .w64)) = some (.int (paramInt L 136 .w64)))
    (hdiff_ev : exactVal env M₀ t_9 = some (.int (((sz.Lq : ℤ) - ((80 * cid.x : Nat) : ℤ)) % 2 ^ 32)))
    (hlay : ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout)
    (hview : layout.outputs[1]? = some view)
    (hidx_eq : idx = [(cid.z : ℤ), (cid.y : ℤ), ((80 * cid.x + t : Nat) : ℤ)]) :
    ∃ v : Val ℝ, exactValMath env M₀ w_5.value = some v ∧
      ∀ k < 1, ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
        ∃ u : Val ℝ, valLaneOf 1 k v = some u ∧
          ∀ f_layout, view.f_layout = some f_layout →
            ∀ p target, eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) →
              SrcValue.Same (decodeVal target u)
                ⌞(view.tensor ⟨s, i, ((memSpec (𝕜 := ℝ)).spec sz).f_machine s i, ((memSpec (𝕜 := ℝ)).spec sz).f_math s i⟩)[e]⌟ := by
  set b : Fin sz.B := ⟨cid.z, by rw [← cf.hgz]; exact hcz⟩
  set h : Fin sz.H := ⟨cid.y, by rw [← cf.hgy]; exact hcy⟩
  set row : Nat := 80 * cid.x + t
  have htid_ex : exactVal env M₀ (.var .tid) = some (.int t) := by rw [exactVal_var, htid_env]
  have hgt : exactVal env M₀ t_1194 = some (.int 0) := by
    unfold t_1194
    have hg := exactVal_setp_s32 (c := .gt) htid_ex (exactVal_const env M₀ 79)
      (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    simp only [Cmp.eval, decide_eq_true_eq] at hg
    rw [if_neg (by omega)] at hg; exact hg
  have hge_q : exactVal env M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) (.var .tid) t_9) =
      some (.int (if row < sz.Lq then 0 else 1)) := by
    have hg := exactVal_setp_s32_mod (c := .ge) htid_ex hdiff_ev
      (Nat.cast_nonneg _) (by omega)
      (by have := cf.hLq_safe; have := cf.hgx; have := cf.hNM_eq; omega)
      (by have := cf.hLq_safe; have := cf.hgx; have := cf.hNM_eq; omega)
    simp only [Cmp.eval, decide_eq_true_eq] at hg
    rw [hg]; congr 2; by_cases hr : row < sz.Lq <;> simp [hr] <;> omega
  have hor := exactVal_pbin_or hgt hge_q (by simp) (by split_ifs <;> simp)
  have hlse_val : ∃ vl : Val ℝ, t_1198.evalVal env M₀ = some vl ∧
      FP.ofVal .fp32 vl = some (if hr : row < sz.Lq then toExt (i.softmax_lse b h ⟨row, hr⟩) else (⊤ : ExtReal ℝ)) := by
    have hnm_lse : noMathOps t_1198 = true := by decide
    have htolse : ∀ v, exactVal env M₀ t_1198 = some v → t_1198.evalVal env M₀ = some v := fun v hv => by
      rwa [exactVal, readExp_of_noMathOps hnm_lse] at hv
    by_cases hr : row < sz.Lq
    · have hor0 : exactVal env M₀ (.app2 (.pbin .or) t_1194 (.app2 (.setp .ge { basic := .s, width := .w32 }) (.var .tid) t_9)) = some (.int 0) := by
        rw [hor]; simp [hr]
      have hcx_b : exactVal env M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.sreg .ctaidX)) (.const 80)) =
          some (.int ((80 * cid.x : Nat) : ℤ)) := by
        refine exactVal_app2_int rfl hcx_env (exactVal_const _ _ _) ?_
        dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [Width.bits, ↓reduceIte, Option.some.injEq]
        rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; have := cf.hgx; have := cf.hNM_eq; have := cf.hLq_safe; omega),
            toSigned_of_lt (w := .w32) (by decide)]
        rw [show (cid.x : ℤ) * 80 = ((80 * cid.x : Nat) : ℤ) by push_cast; ring,
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hgx; have := cf.hNM_eq; have := cf.hLq_safe; omega)]
      have hcx_64 : exactVal env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.sreg .ctaidX)) (.const 80))) =
          some (.int ((80 * cid.x : Nat) : ℤ)) :=
        exactVal_cvt_w32_to_w64 (Nat.cast_nonneg _) (by have := cf.hgx; have := cf.hNM_eq; have := cf.hLq_safe; omega) hcx_b
      have hcx_4 := exactVal_shl_w64_2 (bas := .s) hcx_64
      have hb_m := exactVal_mulLo_s64_mod hp136_env hb64_env
      have hb_4 := exactVal_shl_w64_2 (bas := .s) hb_m
      have hh_m := exactVal_mulLo_s64_mod hp128_env hh64_env
      have hh_4 := exactVal_shl_w64_2 (bas := .s) hh_m
      have ht_4 : exactVal env M₀ (.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (.var .tid) (.const 4)) =
          some (.int ((4 * t : Nat) : ℤ)) := by
        refine exactVal_app2_int rfl htid_ex (exactVal_const _ _ _) ?_
        dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
        rw [show (t : ℤ) * 4 = ((4 * t : Nat) : ℤ) by push_cast; ring, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
      have ha1 := exactVal_add_w64_mod (bas := .s) hb_4 hp120_env
      have ha2 := exactVal_add_w64_mod (bas := .s) ha1 hh_4
      have ha3 := exactVal_add_w64_mod (bas := .s) ha2 hcx_4
      have ha4 := exactVal_add_w64_mod (bas := .s) ha3 ht_4
      have hld := cf.h_lse_load b h ⟨row, hr⟩
      set lseA : ℤ := paramInt L 120 .w64 + 4 * ((row : ℤ) + (cid.y : ℤ) * sb64 L 128 + (cid.z : ℤ) * sb64 L 136)
      have hlseA_mod : (((((4 * ((paramInt L 136 .w64 * (cid.z : ℤ)) % 2 ^ 64)) % 2 ^ 64 + paramInt L 120 .w64) % 2 ^ 64 +
          (4 * ((paramInt L 128 .w64 * (cid.y : ℤ)) % 2 ^ 64)) % 2 ^ 64) % 2 ^ 64 +
          (4 * ((80 * cid.x : Nat) : ℤ)) % 2 ^ 64) % 2 ^ 64 + ((4 * t : Nat) : ℤ)) % 2 ^ 64 = lseA := by
        have hmeq : Int.ModEq (2 ^ 64)
            (((((4 * ((paramInt L 136 .w64 * (cid.z : ℤ)) % 2 ^ 64)) % 2 ^ 64 + paramInt L 120 .w64) % 2 ^ 64 +
              (4 * ((paramInt L 128 .w64 * (cid.y : ℤ)) % 2 ^ 64)) % 2 ^ 64) % 2 ^ 64 +
              (4 * ((80 * cid.x : Nat) : ℤ)) % 2 ^ 64) % 2 ^ 64 + ((4 * t : Nat) : ℤ)) lseA := by
          have hs136 : Int.ModEq (2 ^ 64) (paramInt L 136 .w64) (sb64 L 136) := (sb64_mod L 136).symm
          have hs128 : Int.ModEq (2 ^ 64) (paramInt L 128 .w64) (sb64 L 128) := (sb64_mod L 128).symm
          have ht136 : Int.ModEq (2 ^ 64) ((4 * ((paramInt L 136 .w64 * (cid.z : ℤ)) % 2 ^ 64)) % 2 ^ 64)
              (4 * (sb64 L 136 * (cid.z : ℤ))) :=
            (Int.mod_modEq _ _).trans (Int.ModEq.mul_left 4 ((Int.mod_modEq _ _).trans (hs136.mul_right _)))
          have ht128 : Int.ModEq (2 ^ 64) ((4 * ((paramInt L 128 .w64 * (cid.y : ℤ)) % 2 ^ 64)) % 2 ^ 64)
              (4 * (sb64 L 128 * (cid.y : ℤ))) :=
            (Int.mod_modEq _ _).trans (Int.ModEq.mul_left 4 ((Int.mod_modEq _ _).trans (hs128.mul_right _)))
          have hstep1 := (Int.mod_modEq _ (2 ^ 64)).trans (ht136.add_right (paramInt L 120 .w64))
          have hstep2 := (Int.mod_modEq _ (2 ^ 64)).trans (hstep1.add ht128)
          have hstep3 := (Int.mod_modEq _ (2 ^ 64)).trans (hstep2.add (Int.mod_modEq (4 * ((80 * cid.x : Nat) : ℤ)) (2 ^ 64)))
          have hstep4 := hstep3.add_right ((4 * t : Nat) : ℤ)
          have hEq : 4 * (sb64 L 136 * (cid.z : ℤ)) + paramInt L 120 .w64 + 4 * (sb64 L 128 * (cid.y : ℤ)) +
              4 * ((80 * cid.x : Nat) : ℤ) + ((4 * t : Nat) : ℤ) = lseA := by
            dsimp only [lseA, row]; push_cast; ring
          rwa [hEq] at hstep4
        rw [show _ % 2 ^ 64 = lseA % 2 ^ 64 from hmeq, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hlseA_mod] at ha4
      obtain ⟨vl_m, hvl_m, hvl_mfp⟩ := hld.2.2
      have hev_t : exactVal env M₀ t_1198 = some vl_m := by
        unfold t_1198
        rw [exactVal_selp_false hor0 (by decide), exactVal_initCell ha4 (by omega)]
        exact hvl_m
      exact ⟨vl_m, htolse _ hev_t, by simpa [hr] using hvl_mfp⟩
    · have hor1 : exactVal env M₀ (.app2 (.pbin .or) t_1194 (.app2 (.setp .ge { basic := .s, width := .w32 }) (.var .tid) t_9)) = some (.int 1) := by
        rw [hor]; simp [hr]
      have hev_t : exactVal env M₀ t_1198 = some (.int 2139095040) := by
        unfold t_1198; rw [exactVal_selp_true hor1]; rfl
      exact ⟨_, htolse _ hev_t, by simpa [hr] using ofVal_fp32_posinf_local⟩
  obtain ⟨vl, hvl_ev, hvl_fp⟩ := hlse_val
  have hrmc_lse : readMathConst w_5.value.readExp =
      .app3 .selp (.app2 (.fsetp .eq false .f32 false) t_1198 (.const 4286578688))
        (.const 0)
        (.app2 (.fbin .div fmaMod .f32) t_1198 (.app1 (.fun1 .log fmaMod .f32) (.const 1073741824))) :=
    symEq_eq (by decide)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  have hmath_ev : ∃ v : Val ℝ, exactValMath env M₀ w_5.value = some v ∧
      FP.ofVal .fp32 v = some (if hr : row < sz.Lq then
        match i.softmax_lse b h ⟨row, hr⟩ with
        | none => ((0 / Real.log 2 : ℝ) : ExtReal ℝ)
        | some x => ((x / Real.log 2 : ℝ) : ExtReal ℝ)
      else (⊤ : ExtReal ℝ)) := by
    unfold exactValMath; rw [hrmc_lse]
    have hfsetp := evalVal_fsetp_eq_neginf hvl_ev hvl_fp
    by_cases hr : row < sz.Lq
    · simp only [hr, ↓reduceDIte] at hvl_fp hfsetp ⊢
      cases hl : i.softmax_lse b h ⟨row, hr⟩ with
      | none =>
        rw [hl] at hvl_fp hfsetp
        have hf1 : (SymTerm.app2 (.fsetp .eq false .f32 false) t_1198 (.const 4286578688)).evalVal env M₀ = some (.int 1) := by
          have hbot : toExt (none : WithBot ℝ) = (⊥ : ExtReal ℝ) := rfl
          rw [hbot] at hfsetp; simpa using hfsetp
        refine ⟨.int 0, evalVal_selp_one hf1 rfl, ?_⟩
        simpa using (PtxSem.Symbolic.Reconstruct.FinalValue.FP.ofVal_fp32_int_zero (𝕜 := ℝ))
      | some x =>
        rw [hl] at hvl_fp hfsetp
        have hf0 : (SymTerm.app2 (.fsetp .eq false .f32 false) t_1198 (.const 4286578688)).evalVal env M₀ = some (.int 0) := by
          have hcoe : toExt (some x : WithBot ℝ) = ((x : ℝ) : ExtReal ℝ) := rfl
          rw [hcoe] at hfsetp; simpa using hfsetp
        have hdiv := evalVal_div_log2 (m := fmaMod) rfl hvl_ev hvl_fp
        have hfd : FP.div (toExt (some x : WithBot ℝ)) ((Real.log 2 : ℝ) : ExtReal ℝ) = some ((x / Real.log 2 : ℝ) : ExtReal ℝ) := by
          have hcoe : toExt (some x : WithBot ℝ) = ((x : ℝ) : ExtReal ℝ) := rfl
          rw [hcoe]; simp [FP.div, hlog2_ne]
        rw [hfd, Option.map_some] at hdiv
        exact ⟨.num .fp32 ((x / Real.log 2 : ℝ) : ExtReal ℝ), evalVal_selp_zero hf0 hdiv, by simp [FP.ofVal]⟩
    · simp only [hr, ↓reduceDIte] at hvl_fp hfsetp ⊢
      have hf0 : (SymTerm.app2 (.fsetp .eq false .f32 false) t_1198 (.const 4286578688)).evalVal env M₀ = some (.int 0) := by
        simpa using hfsetp
      have hdiv := evalVal_div_log2 (m := fmaMod) rfl hvl_ev hvl_fp
      have hfd : FP.div (⊤ : ExtReal ℝ) ((Real.log 2 : ℝ) : ExtReal ℝ) = some (⊤ : ExtReal ℝ) := by
        simp [FP.div, FP.inf, hlog2_ne, hlog2_pos]
      rw [hfd, Option.map_some] at hdiv
      exact ⟨.num .fp32 (⊤ : ExtReal ℝ), evalVal_selp_zero hf0 hdiv, by simp [FP.ofVal]⟩
  obtain ⟨v, hv_ev, hv_fp⟩ := hmath_ev
  refine ⟨v, hv_ev, ?_⟩
  intro k hk e he
  have hk0 : k = 0 := by omega
  subst hk0; rw [hidx_eq] at he
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec, Spec.TensorLayout.withAllocation] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
  injection hview with hview_eq; subst hview_eq
  rcases e with ⟨be, he', re, ⟨⟩⟩
  dsimp only [bumpLast, Shape.Index.toInts] at he
  injection he with hbe he
  injection he with hhe he
  injection he with hre _
  have hbe_eq : be = b := Fin.ext (Int.ofNat.inj hbe)
  have hhe_eq : he' = h := Fin.ext (Int.ofNat.inj hhe)
  have hre_eq : (re : Nat) = row := Int.ofNat.inj hre
  subst hbe_eq; subst hhe_eq
  have htarget_fp32 : ∀ (offExpr : Layout.Expr) (p : ℤ) (target : SrcType),
      eval binding params L M₀ (Layout.Expr.var "ptr_LSE_log2" + offExpr) = some (.pointer p target) →
      target = .float .fp32 := by
    intro offExpr p target hev
    dsimp only [Spec.Lowering.eval] at hev
    cases h1 : srcVar binding params L "ptr_LSE_log2" with
    | none => simp [h1] at hev
    | some v1 =>
      rw [h1] at hev
      cases h2 : eval binding params L M₀ offExpr with
      | none => simp [h2] at hev
      | some v2 =>
        rw [h2] at hev
        have hv1 : ∃ p0, v1 = .pointer p0 (.float .fp32) := by
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at h1
          cases hm : MemRead.intAt? L.param 144 .w64 with
          | none => simp [hm] at h1
          | some z => simp [hm] at h1; exact ⟨z, h1.symm⟩
        obtain ⟨p0, rfl⟩ := hv1
        cases v2 with
        | int off => simp [SrcValue.add, SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.fp32] at hev; exact hev.2.symm
        | _ => simp [SrcValue.add] at hev
  refine ⟨v, valLaneOf_span1 v, fun f_l _ p target hev => ?_⟩
  dsimp (config := { instances := true }) only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
    Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, cast_eq] at hev ⊢
  rw [htarget_fp32 _ p target hev]
  have hsq := cf.hseqq b
  by_cases hr : row < sz.Lq
  · have hr' : (re : Nat) < i.seqlen_q b ∧ (re : Nat) < sz.Lq := by rw [hsq]; omega
    simp only [hr, ↓reduceDIte] at hv_fp
    dsimp only [b] at hr'
    rw [dif_pos hr']
    have hre_f : (⟨(re : Nat), hr'.2⟩ : Fin sz.Lq) = ⟨row, hr⟩ := Fin.ext hre_eq
    rw [hre_f]
    cases hl : i.softmax_lse b h ⟨row, hr⟩ with
    | none =>
      rw [hl] at hv_fp
      rw [Spec.Lowering.srcValue_upperExtendedReal]
      refine srcValue_same_float_ofVal hv_fp ?_
      simp only [Spec.Tensor.nan_to_num, hl, Spec.log]
      exact congrArg (fun z : ℝ => (z : ExtReal ℝ)) (by change (0 : ℝ) / Real.log 2 = (0 : ℝ) / Real.log 2; rfl)
    | some x =>
      rw [hl] at hv_fp
      rw [Spec.Lowering.srcValue_upperExtendedReal]
      refine srcValue_same_float_ofVal hv_fp ?_
      simp only [Spec.Tensor.nan_to_num, hl, Spec.log]
      exact congrArg (fun z : ℝ => (z : ExtReal ℝ)) (by change x / Real.log 2 = x / Real.log 2; rfl)
  · have hr' : ¬ ((re : Nat) < i.seqlen_q b ∧ (re : Nat) < sz.Lq) := by rw [hsq]; omega
    simp only [hr, ↓reduceDIte] at hv_fp
    dsimp only [b] at hr'
    rw [dif_neg hr', Spec.Lowering.srcValue_upperExtendedReal]
    exact srcValue_same_float_ofVal hv_fp rfl

/-! ## 6. Exact `dq_accum` & `dq_semaphore` Zero-Clearing Writes -/

private theorem finish_dqaccum_write {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : FlashAttnBwdPreprocess_In ℝ sz.B sz.H sz.Dv sz.Lq}
    {env : Var → Option (Val ℝ)} {w : FunctionalWriteSummary}
    {layout : Spec.Layout ((memSpec (𝕜 := ℝ)).State sz) ((memSpec (𝕜 := ℝ)).In sz) ((memSpec (𝕜 := ℝ)).Out sz)}
    {view : Spec.TensorLayout (Spec.Outcome ((memSpec (𝕜 := ℝ)).State sz) ((memSpec (𝕜 := ℝ)).In sz) ((memSpec (𝕜 := ℝ)).Out sz))}
    {idx : List ℤ}
    (cf : CoreFacts L M₀ sz i)
    (hlay : ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout)
    (hview : layout.outputs[w.elem.view]? = some view)
    (hw_v : w.elem.view = 2) (hw_sp : w.span = 2) (hw_val : w.value = .const 0) :
    ∃ v : Val ℝ, exactValMath env M₀ w.value = some v ∧
      ∀ k < w.span, ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
        ∃ u : Val ℝ, valLaneOf w.span k v = some u ∧
          ∀ f_layout, view.f_layout = some f_layout →
            ∀ p target, eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) →
              SrcValue.Same (decodeVal target u)
                ⌞(view.tensor ⟨s, i, ((memSpec (𝕜 := ℝ)).spec sz).f_machine s i, ((memSpec (𝕜 := ℝ)).spec sz).f_math s i⟩)[e]⌟ := by
  refine ⟨.int 0, by rw [hw_val]; rfl, ?_⟩
  intro k hk e _
  rw [hw_sp] at hk ⊢
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec, Spec.TensorLayout.withAllocation] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  rw [hw_v] at hview
  dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
  injection hview with hview_eq; subst hview_eq
  have htarget_fp32 : ∀ (offExpr : Layout.Expr) (p : ℤ) (target : SrcType),
      eval binding params L M₀ (Layout.Expr.var "ptr_dQaccum" + offExpr) = some (.pointer p target) →
      target = .float .fp32 := by
    intro offExpr p target hev
    dsimp only [Spec.Lowering.eval] at hev
    cases h1 : srcVar binding params L "ptr_dQaccum" with
    | none => simp [h1] at hev
    | some v1 =>
      rw [h1] at hev
      cases h2 : eval binding params L M₀ offExpr with
      | none => simp [h2] at hev
      | some v2 =>
        rw [h2] at hev
        have hv1 : ∃ p0, v1 = .pointer p0 (.float .fp32) := by
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at h1
          cases hm : MemRead.intAt? L.param 168 .w64 with
          | none => simp [hm] at h1
          | some z => simp [hm] at h1; exact ⟨z, h1.symm⟩
        obtain ⟨p0, rfl⟩ := hv1
        cases v2 with
        | int off => simp [SrcValue.add, SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.fp32] at hev; exact hev.2.symm
        | _ => simp [SrcValue.add] at hev
  refine ⟨.int 0, valLaneOf_zero hk, fun f_l _ p target hev => ?_⟩
  dsimp (config := { instances := true }) only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
    Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, cast_eq] at hev ⊢
  rcases e with ⟨be, he', re, de, ⟨⟩⟩
  rw [htarget_fp32 _ p target hev, cf.hclear]
  simp only [↓reduceIte, Spec.Lowering.srcValue_real]
  exact srcValue_same_float_ofVal (PtxSem.Symbolic.Reconstruct.FinalValue.FP.ofVal_fp32_int_zero (𝕜 := ℝ)) rfl

private theorem finish_dqsem_write {L : Launch ℝ} {M₀ : Mem ℝ} {sz : Sizes}
    {s : (memSpec (𝕜 := ℝ)).State sz} {i : FlashAttnBwdPreprocess_In ℝ sz.B sz.H sz.Dv sz.Lq}
    {cuts : CutVal} {cid : Dim3} {t : Nat} {env : Var → Option (Val ℝ)}
    {layout : Spec.Layout ((memSpec (𝕜 := ℝ)).State sz) ((memSpec (𝕜 := ℝ)).In sz) ((memSpec (𝕜 := ℝ)).Out sz)}
    {view : Spec.TensorLayout (Spec.Outcome ((memSpec (𝕜 := ℝ)).State sz) ((memSpec (𝕜 := ℝ)).In sz) ((memSpec (𝕜 := ℝ)).Out sz))}
    {idx : List ℤ}
    (cf : CoreFacts L M₀ sz i)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀)
    (hL : summary.LaunchFits (memSpec (𝕜 := ℝ)).block L)
    (ht : t < 256)
    (hguard : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ w_26.guard)
    (hlay : ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout)
    (hview : layout.outputs[3]? = some view) :
    ∃ v : Val ℝ, exactValMath env M₀ w_26.value = some v ∧
      ∀ k < 1, ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
        ∃ u : Val ℝ, valLaneOf 1 k v = some u ∧
          ∀ f_layout, view.f_layout = some f_layout →
            ∀ p target, eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) →
              SrcValue.Same (decodeVal target u)
                ⌞(view.tensor ⟨s, i, ((memSpec (𝕜 := ℝ)).spec sz).f_machine s i, ((memSpec (𝕜 := ℝ)).spec sz).f_math s i⟩)[e]⌟ := by
  set envW := cutIterEnv cuts L cid t none 0
  have htid_w : exactVal envW M₀ (.var .tid) = some (.int t) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hp216_w : exactVal envW M₀ (.var (.param 216 .w64)) = some (.int (paramInt L 216 .w64)) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_216]
  have hne0 := exactVal_setp_s32 (c := .ne) htid_w (exactVal_const envW M₀ 0)
    (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
  have heq0 : exactVal envW M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.param 216 .w64)) (.const 0)) =
      some (.int (if paramInt L 216 .w64 = 0 then 1 else 0)) := by
    refine exactVal_app2_int rfl hp216_w (exactVal_const _ _ _) ?_
    dsimp only [Fn2.eval, Cmp.eval, ITy.read]; simp only [↓reduceIte]
    have h0 := cf.h216_0; have h64 := cf.h216_64
    have hts : toSigned .w64 (paramInt L 216 .w64) = 0 ↔ paramInt L 216 .w64 = 0 := by
      unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
    have hts0 : toSigned .w64 0 = 0 := rfl
    simp [hts0, hts]
  have hor := exactVal_pbin_or hne0 heq0 (by split_ifs <;> simp) (by split_ifs <;> simp)
  have hpnot := exactVal_pnot hor (by split_ifs <;> simp)
  have hg_ex : exactVal envW M₀ w_26.guard = some (.int 1) := by
    rw [exactVal, readExp_of_noMathOps (by decide)]; exact hguard
  change exactVal envW M₀ (.app1 .pnot (.app2 (.pbin .or) _ _)) = some (.int 1) at hg_ex
  rw [hpnot, Option.some.injEq, Val.int.injEq] at hg_ex
  have h216_ne : paramInt L 216 .w64 ≠ 0 := by
    intro h0; simp [h0] at hg_ex
  have hp216_m := (hL.intParam_facts (off := 216) (w := .w64) (by decide) (by decide)).2.1
  have hisSome : s.dq_semaphore.isSome = true := by
    dsimp only [MemSpec.of, memSpec, LoweredSpec.of, FlashAttnBwdPreprocess_spec,
      Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre
    rcases hpre with ⟨_, hLow⟩
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true] at hLow
    have h1 := hLow.2.2.2.2.2.2.2.2.2.1 ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp216_m, h216_ne] at h1
    cases hopt : s.dq_semaphore <;> simp [hopt] at h1 ⊢
  obtain ⟨semT, hsem⟩ := Option.isSome_iff_exists.mp hisSome
  refine ⟨.int 0, rfl, ?_⟩
  intro k hk e _
  have hk0 : k = 0 := by omega
  subst hk0
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec, Spec.TensorLayout.withAllocation] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hview
  injection hview with hview_eq; subst hview_eq
  have htarget_i32 : ∀ (offExpr : Layout.Expr) (p : ℤ) (target : SrcType),
      eval binding params L M₀ (Layout.Expr.var "dq_semaphore" + offExpr) = some (.pointer p target) →
      target = .int .w32 true := by
    intro offExpr p target hev
    dsimp only [Spec.Lowering.eval] at hev
    cases h1 : srcVar binding params L "dq_semaphore" with
    | none => simp [h1] at hev
    | some v1 =>
      rw [h1] at hev
      cases h2 : eval binding params L M₀ offExpr with
      | none => simp [h2] at hev
      | some v2 =>
        rw [h2] at hev
        have hv1 : ∃ p0, v1 = .pointer p0 (.int .w32 true) := by
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at h1
          cases hm : MemRead.intAt? L.param 216 .w64 with
          | none => simp [hm] at h1
          | some z => simp [hm] at h1; exact ⟨z, h1.symm⟩
        obtain ⟨p0, rfl⟩ := hv1
        cases v2 with
        | int off => simp [SrcValue.add, SrcType.ptxWidth] at hev; exact hev.2.symm
        | _ => simp [SrcValue.add] at hev
  refine ⟨.int 0, valLaneOf_span1 (.int 0), fun f_l _ p target hev => ?_⟩
  dsimp (config := { instances := true }) only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
    Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, cast_eq] at hev ⊢
  rcases e with ⟨me, be, he', ⟨⟩⟩
  rw [htarget_i32 _ p target hev, hsem]
  have hsrc0 : Spec.Lowering.srcValue (𝕜 := ℝ) (some (0 : ℤ)) = some (.int 0) :=
    (dite_eq_left_of_eq_true (eq_self _)).trans rfl
  simp only [Option.map_some, Option.entries, HasEntries.entriesOf, Shape.at, Pi.zero_apply]
  change SrcValue.Same (decodeVal (.int .w32 true) (.int 0)) (Spec.Lowering.srcValue (𝕜 := ℝ) (some (0 : ℤ)))
  rw [hsrc0]
  simp [decodeVal, SrcType.decode, signedBits, Width.bits, SrcValue.Same]

/-! ## 7. Top-Level Decoupled Functional Correctness Theorem -/

set_option maxHeartbeats 2500000 in
/-- Standalone, decoupled, release-clean (`ProofCore`-only, zero `Structural/`, zero `Numerics/`)
Functional Correctness (`summary.AllFinalValuesMathUnder (memSpec (𝕜 := ℝ)) SafePreprocess`) for
`FA-3/FlashAttnBwdPreprocess` (`86c56b7081`, sm90, `kBlockM = 80`, `kHeadDim = 128`). -/
theorem final_values :
    summary.AllFinalValuesMathUnder (memSpec (𝕜 := ℝ)) SafePreprocess := by
  intro j hj L M₀ sz s i cuts env hsafe hL _hM hcells hspec hpre _hcuts cid t iter
    hgrid hiter hguard hbase _hruns layout hlay view hview idx hidx
  have hj_lim : j < 27 := by simpa [summary] using hj
  have hpre_orig := hpre
  have cf := extract_coreFacts hsafe hL hspec hpre
  have hcx : cid.x < L.nctaid.x := hgrid.1
  have hcy : cid.y < L.nctaid.y := hgrid.2.1
  have hcz : cid.z < L.nctaid.z := hgrid.2.2.1
  have ht  : t < 256 := by simpa [show summary.ntid = 256 from rfl] using hgrid.2.2.2
  have hbase_env : ∀ v : Var, isCallTableVar v = false →
      env v = writeBaseEnv cuts L cid t none iter v := fun v hv => by
    have h1 := hbase v hv
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | exact h1 | omega
  have htid_w : (cutIterEnv cuts L cid t none 0) .tid = some (.int t) := by
    simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have htid_env : env .tid = some (.int t) := by
    rw [hbase_env _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcx_env : exactVal env M₀ (.var (.sreg .ctaidX)) = some (.int cid.x) := by
    rw [exactVal_var, hbase_env _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcy_env : exactVal env M₀ (.var (.sreg .ctaidY)) = some (.int cid.y) := by
    rw [exactVal_var, hbase_env _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcz_env : exactVal env M₀ (.var (.sreg .ctaidZ)) = some (.int cid.z) := by
    rw [exactVal_var, hbase_env _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
  have hp8_env : exactVal env M₀ (.var (.param 8 .w32)) = some (.int (sz.Lq : ℤ)) := by
    rw [exactVal_var, hbase_env _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_8]
  have hp12_env : exactVal env M₀ (.var (.param 12 .w32)) = some (.int (sz.Dv : ℤ)) := by
    rw [exactVal_var, hbase_env _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_12]
  have hp0_env : exactVal env M₀ (.var (.param 0 .w64)) = some (.int (paramInt L 0 .w64)) := by
    rw [exactVal_var, hbase_env _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_0]
  have hp24_env : exactVal env M₀ (.var (.param 24 .w64)) = some (.int (paramInt L 24 .w64)) := by
    rw [exactVal_var, hbase_env _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_24]
  have hp32_env : exactVal env M₀ (.var (.param 32 .w64)) = some (.int (paramInt L 32 .w64)) := by
    rw [exactVal_var, hbase_env _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_32]
  have hp40_env : exactVal env M₀ (.var (.param 40 .w64)) = some (.int (paramInt L 40 .w64)) := by
    rw [exactVal_var, hbase_env _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_40]
  have hp48_env : exactVal env M₀ (.var (.param 48 .w64)) = some (.int (paramInt L 48 .w64)) := by
    rw [exactVal_var, hbase_env _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_48]
  have hp56_env : exactVal env M₀ (.var (.param 56 .w64)) = some (.int (paramInt L 56 .w64)) := by
    rw [exactVal_var, hbase_env _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_56]
  have hp64_env : exactVal env M₀ (.var (.param 64 .w64)) = some (.int (paramInt L 64 .w64)) := by
    rw [exactVal_var, hbase_env _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_64]
  have hp72_env : exactVal env M₀ (.var (.param 72 .w64)) = some (.int (paramInt L 72 .w64)) := by
    rw [exactVal_var, hbase_env _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_72]
  have hp120_env : exactVal env M₀ (.var (.param 120 .w64)) = some (.int (paramInt L 120 .w64)) := by
    rw [exactVal_var, hbase_env _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_120]
  have hp128_env : exactVal env M₀ (.var (.param 128 .w64)) = some (.int (paramInt L 128 .w64)) := by
    rw [exactVal_var, hbase_env _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_128]
  have hp136_env : exactVal env M₀ (.var (.param 136 .w64)) = some (.int (paramInt L 136 .w64)) := by
    rw [exactVal_var, hbase_env _ rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_136]
  have hp0_mod : exactVal env M₀ (.var (.param 0 .w64)) = some (.int (paramInt L 0 .w64 % 2 ^ 64)) := by
    have p0b := (hL.intParam_facts (off := 0) (w := .w64) (by decide) (by decide)).2.2
    simp only [Width.bits] at p0b
    rw [hp0_env, Int.emod_eq_of_lt p0b.1 p0b.2]
  have hp48_mod : exactVal env M₀ (.var (.param 48 .w64)) = some (.int (paramInt L 48 .w64 % 2 ^ 64)) := by
    have p48b := (hL.intParam_facts (off := 48) (w := .w64) (by decide) (by decide)).2.2
    simp only [Width.bits] at p48b
    rw [hp48_env, Int.emod_eq_of_lt p48b.1 p48b.2]
  have hb64_env : exactVal env M₀ t_16 = some (.int cid.z) := by
    unfold t_16; exact exactVal_cvt_w32_to_w64 (Nat.cast_nonneg _) (by have := cf.hgz; have := cf.hB_lt; omega) hcz_env
  have hh64_env : exactVal env M₀ t_18 = some (.int cid.y) := by
    unfold t_18; exact exactVal_cvt_w32_to_w64 (Nat.cast_nonneg _) (by have := cf.hgy; have := cf.hH_lt; omega) hcy_env
  have hcx_mul : exactVal env M₀ t_12 = some (.int ((80 * cid.x : Nat) : ℤ)) := by
    unfold t_12
    refine exactVal_app2_int rfl hcx_env (exactVal_const _ _ _) ?_
    dsimp only [Fn2.eval, ITy.read]; simp only [Width.bits, Width.dbl, reduceCtorEq, ↓reduceIte, Option.some.injEq]
    rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; have := cf.hgx; have := cf.hNM_eq; have := cf.hLq_safe; omega),
        toSigned_of_lt (w := .w32) (by decide)]
    rw [show (cid.x : ℤ) * 80 = ((80 * cid.x : Nat) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by have := cf.hgx; have := cf.hNM_eq; have := cf.hLq_safe; omega)]
  have hdo_b : exactVal env M₀ t_17 = some (.int ((2 * ((cid.z : ℤ) * sb64 L 72)) % 2 ^ 64)) := by
    unfold t_17
    have hm := exactVal_mulLo_s64_mod hp72_env hb64_env
    have hs := exactVal_shl_w64_1 (bas := .s) hm
    rw [hs]; congr 2
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm 2, Int.mul_emod, Int.mul_emod (a := paramInt L 72 .w64),
        ← sb64_mod L 72, ← Int.mul_emod (a := sb64 L 72), ← Int.mul_emod]; congr 1; ring
  have hdo_h : exactVal env M₀ t_19 = some (.int ((2 * ((cid.y : ℤ) * sb64 L 64)) % 2 ^ 64)) := by
    unfold t_19
    have hm := exactVal_mulLo_s64_mod hp64_env hh64_env
    have hs := exactVal_shl_w64_1 (bas := .s) hm
    rw [hs]; congr 2
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm 2, Int.mul_emod, Int.mul_emod (a := paramInt L 64 .w64),
        ← sb64_mod L 64, ← Int.mul_emod (a := sb64 L 64), ← Int.mul_emod]; congr 1; ring
  have ho_b : exactVal env M₀ t_24 = some (.int ((2 * ((cid.z : ℤ) * sb64 L 40)) % 2 ^ 64)) := by
    unfold t_24
    have hm := exactVal_mulLo_s64_mod hp40_env hb64_env
    have hs := exactVal_shl_w64_1 (bas := .s) hm
    rw [hs]; congr 2
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm 2, Int.mul_emod, Int.mul_emod (a := paramInt L 40 .w64),
        ← sb64_mod L 40, ← Int.mul_emod (a := sb64 L 40), ← Int.mul_emod]; congr 1; ring
  have ho_h : exactVal env M₀ t_25 = some (.int ((2 * ((cid.y : ℤ) * sb64 L 32)) % 2 ^ 64)) := by
    unfold t_25
    have hm := exactVal_mulLo_s64_mod hp32_env hh64_env
    have hs := exactVal_shl_w64_1 (bas := .s) hm
    rw [hs]; congr 2
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm 2, Int.mul_emod, Int.mul_emod (a := paramInt L 32 .w64),
        ← sb64_mod L 32, ← Int.mul_emod (a := sb64 L 32), ← Int.mul_emod]; congr 1; ring
  have hdiff_ev : exactVal env M₀ t_9 = some (.int (((sz.Lq : ℤ) - ((80 * cid.x : Nat) : ℤ)) % 2 ^ 32)) := by
    unfold t_9
    have h := exactVal_madLo_s32 hcx_env (exactVal_const env M₀ 4294967216) hp8_env
    rw [h]; congr 2
    rw [show (cid.x : ℤ) * 4294967216 + (sz.Lq : ℤ) = ((sz.Lq : ℤ) - ((80 * cid.x : Nat) : ℤ)) + (cid.x : ℤ) * 2 ^ 32 by push_cast; ring,
        Int.add_mul_emod_self_right]
  have hdiff2_ev : exactVal env M₀ t_9 = some (.int (((sz.Lq : ℤ) - ((80 * cid.x : Nat) : ℤ)) % 2 ^ 32)) := hdiff_ev
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  -- j = 0 (w_0, dsoftmax_sum, rowOff = 0)
  · have hiter0 : iter = 0 := hiter
    subst hiter0
    have hgd_t := dsoftmax_guard_facts (t := t) htid_w ht hguard
    have hidx_eq : idx = [(cid.z : ℤ), (cid.y : ℤ), ((80 * cid.x + 0 + t / 16 : Nat) : ℤ)] :=
      dsoftmax_indices_at cf hcx hcy hcz ht (by decide : 0 < 5) hidx
    have htid_r : exactVal env M₀ t_13 = some (.int ((t / 16 + 0 : Nat) : ℤ)) := by
      have hchk : ((List.range 16).all fun r =>
          evalPureIntOver (fun v => if v == .tid then some ((16 * r : Nat) : ℤ) else none) (fun _ => none) t_13 ==
            some ((r + 0 : Nat) : ℤ)) = true := by decide
      have h1 := beq_iff_eq.mp (List.all_eq_true.mp hchk (t / 16) (List.mem_range.mpr (by omega)))
      have hsub : 16 * (t / 16) = t := by omega
      rw [hsub] at h1
      exact exactVal_of_evalPureIntOver (M₀ := M₀) (fun v z hv => by
        by_cases hq : (v == .tid) = true
        · simp only [hq, ↓reduceIte, Option.some.injEq] at hv; subst hv; rw [beq_iff_eq.mp hq]; exact htid_env
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hv) (fun _ _ h => by cases h) h1
    have hrt : exactVal env M₀ t_14 = some (.int ((80 * cid.x + 0 + t / 16 : Nat) : ℤ)) := by
      unfold t_14
      have h := exactVal_add_w64_mod (bas := .s) hcx_mul htid_r
      rw [h]; congr 2
      rw [Int.emod_eq_of_lt (by omega) (by have := cf.hLq_safe; have := cf.hgx; have := cf.hNM_eq; omega)]; push_cast; omega
    have hdo1 : exactVal env M₀ (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_14) (SymTerm.var (Var.param 56 (Width.w64)))) (SymTerm.const 1)) =
        some (.int ((2 * (((80 * cid.x + 0 + t / 16 : Nat) : ℤ) * sb64 L 56)) % 2 ^ 64)) := by
      have hm := exactVal_mulLo_s64_mod hrt hp56_env
      have hs := exactVal_shl_w64_1 (bas := .s) hm
      rw [hs]; congr 2
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm 2, Int.mul_emod, Int.mul_emod (a := (((80 * cid.x + 0 + t / 16 : Nat) : ℤ))), ← sb64_mod L 56, ← Int.mul_emod (a := (((80 * cid.x + 0 + t / 16 : Nat) : ℤ))), ← Int.mul_emod, mul_comm _ 2]
    have ho1 : exactVal env M₀ (t_26) =
        some (.int ((2 * (((80 * cid.x + 0 + t / 16 : Nat) : ℤ) * sb64 L 24)) % 2 ^ 64)) := by
      unfold t_26; have hm := exactVal_mulLo_s64_mod hrt hp24_env
      have hs := exactVal_shl_w64_1 (bas := .s) hm
      rw [hs]; congr 2
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm 2, Int.mul_emod, Int.mul_emod (a := (((80 * cid.x + 0 + t / 16 : Nat) : ℤ))), ← sb64_mod L 24, ← Int.mul_emod (a := (((80 * cid.x + 0 + t / 16 : Nat) : ℤ))), ← Int.mul_emod, mul_comm _ 2]
    have hcond_ev : exactVal env M₀ (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t_8) (t_9)) =
        some (.int (if 80 * cid.x + 0 + t / 16 < sz.Lq then 1 else 0)) := by
      have hchk : ((List.range 16).all fun r =>
          evalPureIntOver (fun v => if v == .tid then some ((16 * r : Nat) : ℤ) else none) (fun _ => none) (t_8) ==
            some ((r + 0 : Nat) : ℤ)) = true := by decide
      have h1 := beq_iff_eq.mp (List.all_eq_true.mp hchk (t / 16) (List.mem_range.mpr (by omega)))
      have hsub : 16 * (t / 16) = t := by omega
      rw [hsub] at h1
      have hlhs := exactVal_of_evalPureIntOver (env := env) (M₀ := M₀)
        (fun v z hv => by
          by_cases hq : (v == .tid) = true
          · simp only [hq, ↓reduceIte, Option.some.injEq] at hv; subst hv; rw [beq_iff_eq.mp hq]; exact htid_env
          · simp only [hq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hv)
        (fun _ _ h => by cases h) h1
      have hcmp := exactVal_setp_s32_mod (c := .lt) hlhs hdiff_ev (Nat.cast_nonneg _) (by omega)
        (by have := cf.hLq_safe; have := cf.hgx; have := cf.hNM_eq; omega)
        (by have := cf.hLq_safe; have := cf.hgx; have := cf.hNM_eq; omega)
      simp only [Cmp.eval, decide_eq_true_eq] at hcmp
      have hiff : (((t / 16 + 0 : Nat) : ℤ) < (sz.Lq : ℤ) - ((80 * cid.x : Nat) : ℤ)) ↔ (80 * cid.x + 0 + t / 16 < sz.Lq) := by omega
      simpa only [hiff] using hcmp
    have hatDo : ∀ p ∈ doAtomsW0, exactVal env M₀ p.1 = some (.int ((match p.2 with
        | 0 => paramInt L 48 .w64
        | 1 => 2 * (((80 * cid.x + 0 + t / 16 : Nat) : ℤ) * sb64 L 56)
        | 2 => 2 * ((cid.y : ℤ) * sb64 L 64)
        | _ => 2 * ((cid.z : ℤ) * sb64 L 72)) % 2 ^ 64)) := by
      intro p hp; simp only [doAtomsW0, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hp48_mod
      · exact hdo1
      · exact hdo_h
      · exact hdo_b
    have hatO : ∀ p ∈ oAtomsW0, exactVal env M₀ p.1 = some (.int ((match p.2 with
        | 0 => paramInt L 0 .w64
        | 1 => 2 * (((80 * cid.x + 0 + t / 16 : Nat) : ℤ) * sb64 L 24)
        | 2 => 2 * ((cid.y : ℤ) * sb64 L 32)
        | _ => 2 * ((cid.z : ℤ) * sb64 L 40)) % 2 ^ 64)) := by
      intro p hp; simp only [oAtomsW0, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hp0_mod
      · exact ho1
      · exact ho_h
      · exact ho_b
    have hval := eval_dot_write (rowOff := 0) (cond := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t_8) (t_9))
      (doAtoms := doAtomsW0) (oAtoms := oAtomsW0) (ps := pairsW0)
      cf hcells hcx hcy hcz ht hgd_t (by decide : 0 < 80)
      htid_env hp12_env hdiff_ev hdiff2_ev hcond_ev hatDo hatO
      (w_val := w_0.value) w0_table_ok (by decide) (by decide)
    have hnmc : noMathConst w_0.value.readExp = true := by decide
    change ∃ v, exactValMath env M₀ w_0.value = some v ∧ _
    rw [exactValMath_eq_exactVal hnmc]
    exact finish_dsoftmax_write cf hcy hcz hlay hview hidx_eq hval
  -- j = 1 (w_1, dsoftmax_sum, rowOff = 16)
  · have hiter0 : iter = 0 := hiter
    subst hiter0
    have hgd_t := dsoftmax_guard_facts (t := t) htid_w ht hguard
    have hidx_eq : idx = [(cid.z : ℤ), (cid.y : ℤ), ((80 * cid.x + 16 + t / 16 : Nat) : ℤ)] :=
      dsoftmax_indices_at cf hcx hcy hcz ht (by decide : 1 < 5) hidx
    have htid_r : exactVal env M₀ t_331 = some (.int ((t / 16 + 16 : Nat) : ℤ)) := by
      have hchk : ((List.range 16).all fun r =>
          evalPureIntOver (fun v => if v == .tid then some ((16 * r : Nat) : ℤ) else none) (fun _ => none) t_331 ==
            some ((r + 16 : Nat) : ℤ)) = true := by decide
      have h1 := beq_iff_eq.mp (List.all_eq_true.mp hchk (t / 16) (List.mem_range.mpr (by omega)))
      have hsub : 16 * (t / 16) = t := by omega
      rw [hsub] at h1
      exact exactVal_of_evalPureIntOver (M₀ := M₀) (fun v z hv => by
        by_cases hq : (v == .tid) = true
        · simp only [hq, ↓reduceIte, Option.some.injEq] at hv; subst hv; rw [beq_iff_eq.mp hq]; exact htid_env
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hv) (fun _ _ h => by cases h) h1
    have hrt : exactVal env M₀ t_332 = some (.int ((80 * cid.x + 16 + t / 16 : Nat) : ℤ)) := by
      unfold t_332
      have h := exactVal_add_w64_mod (bas := .s) hcx_mul htid_r
      rw [h]; congr 2
      rw [Int.emod_eq_of_lt (by omega) (by have := cf.hLq_safe; have := cf.hgx; have := cf.hNM_eq; omega)]; push_cast; omega
    have hdo1 : exactVal env M₀ (t_333) =
        some (.int ((2 * (((80 * cid.x + 16 + t / 16 : Nat) : ℤ) * sb64 L 56)) % 2 ^ 64)) := by
      unfold t_333; have hm := exactVal_mulLo_s64_mod hrt hp56_env
      have hs := exactVal_shl_w64_1 (bas := .s) hm
      rw [hs]; congr 2
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm 2, Int.mul_emod, Int.mul_emod (a := (((80 * cid.x + 16 + t / 16 : Nat) : ℤ))), ← sb64_mod L 56, ← Int.mul_emod (a := (((80 * cid.x + 16 + t / 16 : Nat) : ℤ))), ← Int.mul_emod, mul_comm _ 2]
    have ho1 : exactVal env M₀ (t_337) =
        some (.int ((2 * (((80 * cid.x + 16 + t / 16 : Nat) : ℤ) * sb64 L 24)) % 2 ^ 64)) := by
      unfold t_337; have hm := exactVal_mulLo_s64_mod hrt hp24_env
      have hs := exactVal_shl_w64_1 (bas := .s) hm
      rw [hs]; congr 2
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm 2, Int.mul_emod, Int.mul_emod (a := (((80 * cid.x + 16 + t / 16 : Nat) : ℤ))), ← sb64_mod L 24, ← Int.mul_emod (a := (((80 * cid.x + 16 + t / 16 : Nat) : ℤ))), ← Int.mul_emod, mul_comm _ 2]
    have hcond_ev : exactVal env M₀ (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_8) (SymTerm.const 16)) (t_9)) =
        some (.int (if 80 * cid.x + 16 + t / 16 < sz.Lq then 1 else 0)) := by
      have hchk : ((List.range 16).all fun r =>
          evalPureIntOver (fun v => if v == .tid then some ((16 * r : Nat) : ℤ) else none) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_8) (SymTerm.const 16)) ==
            some ((r + 16 : Nat) : ℤ)) = true := by decide
      have h1 := beq_iff_eq.mp (List.all_eq_true.mp hchk (t / 16) (List.mem_range.mpr (by omega)))
      have hsub : 16 * (t / 16) = t := by omega
      rw [hsub] at h1
      have hlhs := exactVal_of_evalPureIntOver (env := env) (M₀ := M₀)
        (fun v z hv => by
          by_cases hq : (v == .tid) = true
          · simp only [hq, ↓reduceIte, Option.some.injEq] at hv; subst hv; rw [beq_iff_eq.mp hq]; exact htid_env
          · simp only [hq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hv)
        (fun _ _ h => by cases h) h1
      have hcmp := exactVal_setp_s32_mod (c := .lt) hlhs hdiff_ev (Nat.cast_nonneg _) (by omega)
        (by have := cf.hLq_safe; have := cf.hgx; have := cf.hNM_eq; omega)
        (by have := cf.hLq_safe; have := cf.hgx; have := cf.hNM_eq; omega)
      simp only [Cmp.eval, decide_eq_true_eq] at hcmp
      have hiff : (((t / 16 + 16 : Nat) : ℤ) < (sz.Lq : ℤ) - ((80 * cid.x : Nat) : ℤ)) ↔ (80 * cid.x + 16 + t / 16 < sz.Lq) := by omega
      simpa only [hiff] using hcmp
    have hatDo : ∀ p ∈ doAtomsW1, exactVal env M₀ p.1 = some (.int ((match p.2 with
        | 0 => paramInt L 48 .w64
        | 1 => 2 * (((80 * cid.x + 16 + t / 16 : Nat) : ℤ) * sb64 L 56)
        | 2 => 2 * ((cid.y : ℤ) * sb64 L 64)
        | _ => 2 * ((cid.z : ℤ) * sb64 L 72)) % 2 ^ 64)) := by
      intro p hp; simp only [doAtomsW1, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hp48_mod
      · exact hdo1
      · exact hdo_h
      · exact hdo_b
    have hatO : ∀ p ∈ oAtomsW1, exactVal env M₀ p.1 = some (.int ((match p.2 with
        | 0 => paramInt L 0 .w64
        | 1 => 2 * (((80 * cid.x + 16 + t / 16 : Nat) : ℤ) * sb64 L 24)
        | 2 => 2 * ((cid.y : ℤ) * sb64 L 32)
        | _ => 2 * ((cid.z : ℤ) * sb64 L 40)) % 2 ^ 64)) := by
      intro p hp; simp only [oAtomsW1, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hp0_mod
      · exact ho1
      · exact ho_h
      · exact ho_b
    have hval := eval_dot_write (rowOff := 16) (cond := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_8) (SymTerm.const 16)) (t_9))
      (doAtoms := doAtomsW1) (oAtoms := oAtomsW1) (ps := pairsW1)
      cf hcells hcx hcy hcz ht hgd_t (by decide : 16 < 80)
      htid_env hp12_env hdiff_ev hdiff2_ev hcond_ev hatDo hatO
      (w_val := w_1.value) w1_table_ok (by decide) (by decide)
    have hnmc : noMathConst w_1.value.readExp = true := by decide
    change ∃ v, exactValMath env M₀ w_1.value = some v ∧ _
    rw [exactValMath_eq_exactVal hnmc]
    exact finish_dsoftmax_write cf hcy hcz hlay hview hidx_eq hval
  -- j = 2 (w_2, dsoftmax_sum, rowOff = 32)
  · have hiter0 : iter = 0 := hiter
    subst hiter0
    have hgd_t := dsoftmax_guard_facts (t := t) htid_w ht hguard
    have hidx_eq : idx = [(cid.z : ℤ), (cid.y : ℤ), ((80 * cid.x + 32 + t / 16 : Nat) : ℤ)] :=
      dsoftmax_indices_at cf hcx hcy hcz ht (by decide : 2 < 5) hidx
    have htid_r : exactVal env M₀ t_549 = some (.int ((t / 16 + 32 : Nat) : ℤ)) := by
      have hchk : ((List.range 16).all fun r =>
          evalPureIntOver (fun v => if v == .tid then some ((16 * r : Nat) : ℤ) else none) (fun _ => none) t_549 ==
            some ((r + 32 : Nat) : ℤ)) = true := by decide
      have h1 := beq_iff_eq.mp (List.all_eq_true.mp hchk (t / 16) (List.mem_range.mpr (by omega)))
      have hsub : 16 * (t / 16) = t := by omega
      rw [hsub] at h1
      exact exactVal_of_evalPureIntOver (M₀ := M₀) (fun v z hv => by
        by_cases hq : (v == .tid) = true
        · simp only [hq, ↓reduceIte, Option.some.injEq] at hv; subst hv; rw [beq_iff_eq.mp hq]; exact htid_env
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hv) (fun _ _ h => by cases h) h1
    have hrt : exactVal env M₀ t_550 = some (.int ((80 * cid.x + 32 + t / 16 : Nat) : ℤ)) := by
      unfold t_550
      have h := exactVal_add_w64_mod (bas := .s) hcx_mul htid_r
      rw [h]; congr 2
      rw [Int.emod_eq_of_lt (by omega) (by have := cf.hLq_safe; have := cf.hgx; have := cf.hNM_eq; omega)]; push_cast; omega
    have hdo1 : exactVal env M₀ (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_550) (SymTerm.var (Var.param 56 (Width.w64)))) (SymTerm.const 1)) =
        some (.int ((2 * (((80 * cid.x + 32 + t / 16 : Nat) : ℤ) * sb64 L 56)) % 2 ^ 64)) := by
      have hm := exactVal_mulLo_s64_mod hrt hp56_env
      have hs := exactVal_shl_w64_1 (bas := .s) hm
      rw [hs]; congr 2
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm 2, Int.mul_emod, Int.mul_emod (a := (((80 * cid.x + 32 + t / 16 : Nat) : ℤ))), ← sb64_mod L 56, ← Int.mul_emod (a := (((80 * cid.x + 32 + t / 16 : Nat) : ℤ))), ← Int.mul_emod, mul_comm _ 2]
    have ho1 : exactVal env M₀ (t_554) =
        some (.int ((2 * (((80 * cid.x + 32 + t / 16 : Nat) : ℤ) * sb64 L 24)) % 2 ^ 64)) := by
      unfold t_554; have hm := exactVal_mulLo_s64_mod hrt hp24_env
      have hs := exactVal_shl_w64_1 (bas := .s) hm
      rw [hs]; congr 2
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm 2, Int.mul_emod, Int.mul_emod (a := (((80 * cid.x + 32 + t / 16 : Nat) : ℤ))), ← sb64_mod L 24, ← Int.mul_emod (a := (((80 * cid.x + 32 + t / 16 : Nat) : ℤ))), ← Int.mul_emod, mul_comm _ 2]
    have hcond_ev : exactVal env M₀ (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_8) (SymTerm.const 32)) (t_9)) =
        some (.int (if 80 * cid.x + 32 + t / 16 < sz.Lq then 1 else 0)) := by
      have hchk : ((List.range 16).all fun r =>
          evalPureIntOver (fun v => if v == .tid then some ((16 * r : Nat) : ℤ) else none) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_8) (SymTerm.const 32)) ==
            some ((r + 32 : Nat) : ℤ)) = true := by decide
      have h1 := beq_iff_eq.mp (List.all_eq_true.mp hchk (t / 16) (List.mem_range.mpr (by omega)))
      have hsub : 16 * (t / 16) = t := by omega
      rw [hsub] at h1
      have hlhs := exactVal_of_evalPureIntOver (env := env) (M₀ := M₀)
        (fun v z hv => by
          by_cases hq : (v == .tid) = true
          · simp only [hq, ↓reduceIte, Option.some.injEq] at hv; subst hv; rw [beq_iff_eq.mp hq]; exact htid_env
          · simp only [hq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hv)
        (fun _ _ h => by cases h) h1
      have hcmp := exactVal_setp_s32_mod (c := .lt) hlhs hdiff_ev (Nat.cast_nonneg _) (by omega)
        (by have := cf.hLq_safe; have := cf.hgx; have := cf.hNM_eq; omega)
        (by have := cf.hLq_safe; have := cf.hgx; have := cf.hNM_eq; omega)
      simp only [Cmp.eval, decide_eq_true_eq] at hcmp
      have hiff : (((t / 16 + 32 : Nat) : ℤ) < (sz.Lq : ℤ) - ((80 * cid.x : Nat) : ℤ)) ↔ (80 * cid.x + 32 + t / 16 < sz.Lq) := by omega
      simpa only [hiff] using hcmp
    have hatDo : ∀ p ∈ doAtomsW2, exactVal env M₀ p.1 = some (.int ((match p.2 with
        | 0 => paramInt L 48 .w64
        | 1 => 2 * (((80 * cid.x + 32 + t / 16 : Nat) : ℤ) * sb64 L 56)
        | 2 => 2 * ((cid.y : ℤ) * sb64 L 64)
        | _ => 2 * ((cid.z : ℤ) * sb64 L 72)) % 2 ^ 64)) := by
      intro p hp; simp only [doAtomsW2, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hp48_mod
      · exact hdo1
      · exact hdo_h
      · exact hdo_b
    have hatO : ∀ p ∈ oAtomsW2, exactVal env M₀ p.1 = some (.int ((match p.2 with
        | 0 => paramInt L 0 .w64
        | 1 => 2 * (((80 * cid.x + 32 + t / 16 : Nat) : ℤ) * sb64 L 24)
        | 2 => 2 * ((cid.y : ℤ) * sb64 L 32)
        | _ => 2 * ((cid.z : ℤ) * sb64 L 40)) % 2 ^ 64)) := by
      intro p hp; simp only [oAtomsW2, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hp0_mod
      · exact ho1
      · exact ho_h
      · exact ho_b
    have hval := eval_dot_write (rowOff := 32) (cond := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_8) (SymTerm.const 32)) (t_9))
      (doAtoms := doAtomsW2) (oAtoms := oAtomsW2) (ps := pairsW2)
      cf hcells hcx hcy hcz ht hgd_t (by decide : 32 < 80)
      htid_env hp12_env hdiff_ev hdiff2_ev hcond_ev hatDo hatO
      (w_val := w_2.value) w2_table_ok (by decide) (by decide)
    have hnmc : noMathConst w_2.value.readExp = true := by decide
    change ∃ v, exactValMath env M₀ w_2.value = some v ∧ _
    rw [exactValMath_eq_exactVal hnmc]
    exact finish_dsoftmax_write cf hcy hcz hlay hview hidx_eq hval
  -- j = 3 (w_3, dsoftmax_sum, rowOff = 48)
  · have hiter0 : iter = 0 := hiter
    subst hiter0
    have hgd_t := dsoftmax_guard_facts (t := t) htid_w ht hguard
    have hidx_eq : idx = [(cid.z : ℤ), (cid.y : ℤ), ((80 * cid.x + 48 + t / 16 : Nat) : ℤ)] :=
      dsoftmax_indices_at cf hcx hcy hcz ht (by decide : 3 < 5) hidx
    have htid_r : exactVal env M₀ t_763 = some (.int ((t / 16 + 48 : Nat) : ℤ)) := by
      have hchk : ((List.range 16).all fun r =>
          evalPureIntOver (fun v => if v == .tid then some ((16 * r : Nat) : ℤ) else none) (fun _ => none) t_763 ==
            some ((r + 48 : Nat) : ℤ)) = true := by decide
      have h1 := beq_iff_eq.mp (List.all_eq_true.mp hchk (t / 16) (List.mem_range.mpr (by omega)))
      have hsub : 16 * (t / 16) = t := by omega
      rw [hsub] at h1
      exact exactVal_of_evalPureIntOver (M₀ := M₀) (fun v z hv => by
        by_cases hq : (v == .tid) = true
        · simp only [hq, ↓reduceIte, Option.some.injEq] at hv; subst hv; rw [beq_iff_eq.mp hq]; exact htid_env
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hv) (fun _ _ h => by cases h) h1
    have hrt : exactVal env M₀ t_764 = some (.int ((80 * cid.x + 48 + t / 16 : Nat) : ℤ)) := by
      unfold t_764
      have h := exactVal_add_w64_mod (bas := .s) hcx_mul htid_r
      rw [h]; congr 2
      rw [Int.emod_eq_of_lt (by omega) (by have := cf.hLq_safe; have := cf.hgx; have := cf.hNM_eq; omega)]; push_cast; omega
    have hdo1 : exactVal env M₀ (t_765) =
        some (.int ((2 * (((80 * cid.x + 48 + t / 16 : Nat) : ℤ) * sb64 L 56)) % 2 ^ 64)) := by
      unfold t_765; have hm := exactVal_mulLo_s64_mod hrt hp56_env
      have hs := exactVal_shl_w64_1 (bas := .s) hm
      rw [hs]; congr 2
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm 2, Int.mul_emod, Int.mul_emod (a := (((80 * cid.x + 48 + t / 16 : Nat) : ℤ))), ← sb64_mod L 56, ← Int.mul_emod (a := (((80 * cid.x + 48 + t / 16 : Nat) : ℤ))), ← Int.mul_emod, mul_comm _ 2]
    have ho1 : exactVal env M₀ (t_768) =
        some (.int ((2 * (((80 * cid.x + 48 + t / 16 : Nat) : ℤ) * sb64 L 24)) % 2 ^ 64)) := by
      unfold t_768; have hm := exactVal_mulLo_s64_mod hrt hp24_env
      have hs := exactVal_shl_w64_1 (bas := .s) hm
      rw [hs]; congr 2
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm 2, Int.mul_emod, Int.mul_emod (a := (((80 * cid.x + 48 + t / 16 : Nat) : ℤ))), ← sb64_mod L 24, ← Int.mul_emod (a := (((80 * cid.x + 48 + t / 16 : Nat) : ℤ))), ← Int.mul_emod, mul_comm _ 2]
    have hcond_ev : exactVal env M₀ (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_8) (SymTerm.const 48)) (t_9)) =
        some (.int (if 80 * cid.x + 48 + t / 16 < sz.Lq then 1 else 0)) := by
      have hchk : ((List.range 16).all fun r =>
          evalPureIntOver (fun v => if v == .tid then some ((16 * r : Nat) : ℤ) else none) (fun _ => none) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_8) (SymTerm.const 48)) ==
            some ((r + 48 : Nat) : ℤ)) = true := by decide
      have h1 := beq_iff_eq.mp (List.all_eq_true.mp hchk (t / 16) (List.mem_range.mpr (by omega)))
      have hsub : 16 * (t / 16) = t := by omega
      rw [hsub] at h1
      have hlhs := exactVal_of_evalPureIntOver (env := env) (M₀ := M₀)
        (fun v z hv => by
          by_cases hq : (v == .tid) = true
          · simp only [hq, ↓reduceIte, Option.some.injEq] at hv; subst hv; rw [beq_iff_eq.mp hq]; exact htid_env
          · simp only [hq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hv)
        (fun _ _ h => by cases h) h1
      have hcmp := exactVal_setp_s32_mod (c := .lt) hlhs hdiff_ev (Nat.cast_nonneg _) (by omega)
        (by have := cf.hLq_safe; have := cf.hgx; have := cf.hNM_eq; omega)
        (by have := cf.hLq_safe; have := cf.hgx; have := cf.hNM_eq; omega)
      simp only [Cmp.eval, decide_eq_true_eq] at hcmp
      have hiff : (((t / 16 + 48 : Nat) : ℤ) < (sz.Lq : ℤ) - ((80 * cid.x : Nat) : ℤ)) ↔ (80 * cid.x + 48 + t / 16 < sz.Lq) := by omega
      simpa only [hiff] using hcmp
    have hatDo : ∀ p ∈ doAtomsW3, exactVal env M₀ p.1 = some (.int ((match p.2 with
        | 0 => paramInt L 48 .w64
        | 1 => 2 * (((80 * cid.x + 48 + t / 16 : Nat) : ℤ) * sb64 L 56)
        | 2 => 2 * ((cid.y : ℤ) * sb64 L 64)
        | _ => 2 * ((cid.z : ℤ) * sb64 L 72)) % 2 ^ 64)) := by
      intro p hp; simp only [doAtomsW3, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hp48_mod
      · exact hdo1
      · exact hdo_h
      · exact hdo_b
    have hatO : ∀ p ∈ oAtomsW3, exactVal env M₀ p.1 = some (.int ((match p.2 with
        | 0 => paramInt L 0 .w64
        | 1 => 2 * (((80 * cid.x + 48 + t / 16 : Nat) : ℤ) * sb64 L 24)
        | 2 => 2 * ((cid.y : ℤ) * sb64 L 32)
        | _ => 2 * ((cid.z : ℤ) * sb64 L 40)) % 2 ^ 64)) := by
      intro p hp; simp only [oAtomsW3, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hp0_mod
      · exact ho1
      · exact ho_h
      · exact ho_b
    have hval := eval_dot_write (rowOff := 48) (cond := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_8) (SymTerm.const 48)) (t_9))
      (doAtoms := doAtomsW3) (oAtoms := oAtomsW3) (ps := pairsW3)
      cf hcells hcx hcy hcz ht hgd_t (by decide : 48 < 80)
      htid_env hp12_env hdiff_ev hdiff2_ev hcond_ev hatDo hatO
      (w_val := w_3.value) w3_table_ok (by decide) (by decide)
    have hnmc : noMathConst w_3.value.readExp = true := by decide
    change ∃ v, exactValMath env M₀ w_3.value = some v ∧ _
    rw [exactValMath_eq_exactVal hnmc]
    exact finish_dsoftmax_write cf hcy hcz hlay hview hidx_eq hval
  -- j = 4 (w_4, dsoftmax_sum, rowOff = 64)
  · have hiter0 : iter = 0 := hiter
    subst hiter0
    have hgd_t := dsoftmax_guard_facts (t := t) htid_w ht hguard
    have hidx_eq : idx = [(cid.z : ℤ), (cid.y : ℤ), ((80 * cid.x + 64 + t / 16 : Nat) : ℤ)] :=
      dsoftmax_indices_at cf hcx hcy hcz ht (by decide : 4 < 5) hidx
    have htid_r : exactVal env M₀ t_980 = some (.int ((t / 16 + 64 : Nat) : ℤ)) := by
      have hchk : ((List.range 16).all fun r =>
          evalPureIntOver (fun v => if v == .tid then some ((16 * r : Nat) : ℤ) else none) (fun _ => none) t_980 ==
            some ((r + 64 : Nat) : ℤ)) = true := by decide
      have h1 := beq_iff_eq.mp (List.all_eq_true.mp hchk (t / 16) (List.mem_range.mpr (by omega)))
      have hsub : 16 * (t / 16) = t := by omega
      rw [hsub] at h1
      exact exactVal_of_evalPureIntOver (M₀ := M₀) (fun v z hv => by
        by_cases hq : (v == .tid) = true
        · simp only [hq, ↓reduceIte, Option.some.injEq] at hv; subst hv; rw [beq_iff_eq.mp hq]; exact htid_env
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hv) (fun _ _ h => by cases h) h1
    have hrt : exactVal env M₀ t_981 = some (.int ((80 * cid.x + 64 + t / 16 : Nat) : ℤ)) := by
      unfold t_981
      have h := exactVal_add_w64_mod (bas := .s) hcx_mul htid_r
      rw [h]; congr 2
      rw [Int.emod_eq_of_lt (by omega) (by have := cf.hLq_safe; have := cf.hgx; have := cf.hNM_eq; omega)]; push_cast; omega
    have hdo1 : exactVal env M₀ (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_981) (SymTerm.var (Var.param 56 (Width.w64)))) (SymTerm.const 1)) =
        some (.int ((2 * (((80 * cid.x + 64 + t / 16 : Nat) : ℤ) * sb64 L 56)) % 2 ^ 64)) := by
      have hm := exactVal_mulLo_s64_mod hrt hp56_env
      have hs := exactVal_shl_w64_1 (bas := .s) hm
      rw [hs]; congr 2
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm 2, Int.mul_emod, Int.mul_emod (a := (((80 * cid.x + 64 + t / 16 : Nat) : ℤ))), ← sb64_mod L 56, ← Int.mul_emod (a := (((80 * cid.x + 64 + t / 16 : Nat) : ℤ))), ← Int.mul_emod, mul_comm _ 2]
    have ho1 : exactVal env M₀ (t_986) =
        some (.int ((2 * (((80 * cid.x + 64 + t / 16 : Nat) : ℤ) * sb64 L 24)) % 2 ^ 64)) := by
      unfold t_986; have hm := exactVal_mulLo_s64_mod hrt hp24_env
      have hs := exactVal_shl_w64_1 (bas := .s) hm
      rw [hs]; congr 2
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm 2, Int.mul_emod, Int.mul_emod (a := (((80 * cid.x + 64 + t / 16 : Nat) : ℤ))), ← sb64_mod L 24, ← Int.mul_emod (a := (((80 * cid.x + 64 + t / 16 : Nat) : ℤ))), ← Int.mul_emod, mul_comm _ 2]
    have hcond_ev : exactVal env M₀ (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t_977) (t_9)) =
        some (.int (if 80 * cid.x + 64 + t / 16 < sz.Lq then 1 else 0)) := by
      have hchk : ((List.range 16).all fun r =>
          evalPureIntOver (fun v => if v == .tid then some ((16 * r : Nat) : ℤ) else none) (fun _ => none) (t_977) ==
            some ((r + 64 : Nat) : ℤ)) = true := by decide
      have h1 := beq_iff_eq.mp (List.all_eq_true.mp hchk (t / 16) (List.mem_range.mpr (by omega)))
      have hsub : 16 * (t / 16) = t := by omega
      rw [hsub] at h1
      have hlhs := exactVal_of_evalPureIntOver (env := env) (M₀ := M₀)
        (fun v z hv => by
          by_cases hq : (v == .tid) = true
          · simp only [hq, ↓reduceIte, Option.some.injEq] at hv; subst hv; rw [beq_iff_eq.mp hq]; exact htid_env
          · simp only [hq, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hv)
        (fun _ _ h => by cases h) h1
      have hcmp := exactVal_setp_s32_mod (c := .lt) hlhs hdiff_ev (Nat.cast_nonneg _) (by omega)
        (by have := cf.hLq_safe; have := cf.hgx; have := cf.hNM_eq; omega)
        (by have := cf.hLq_safe; have := cf.hgx; have := cf.hNM_eq; omega)
      simp only [Cmp.eval, decide_eq_true_eq] at hcmp
      have hiff : (((t / 16 + 64 : Nat) : ℤ) < (sz.Lq : ℤ) - ((80 * cid.x : Nat) : ℤ)) ↔ (80 * cid.x + 64 + t / 16 < sz.Lq) := by omega
      simpa only [hiff] using hcmp
    have hatDo : ∀ p ∈ doAtomsW4, exactVal env M₀ p.1 = some (.int ((match p.2 with
        | 0 => paramInt L 48 .w64
        | 1 => 2 * (((80 * cid.x + 64 + t / 16 : Nat) : ℤ) * sb64 L 56)
        | 2 => 2 * ((cid.y : ℤ) * sb64 L 64)
        | _ => 2 * ((cid.z : ℤ) * sb64 L 72)) % 2 ^ 64)) := by
      intro p hp; simp only [doAtomsW4, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hp48_mod
      · exact hdo1
      · exact hdo_h
      · exact hdo_b
    have hatO : ∀ p ∈ oAtomsW4, exactVal env M₀ p.1 = some (.int ((match p.2 with
        | 0 => paramInt L 0 .w64
        | 1 => 2 * (((80 * cid.x + 64 + t / 16 : Nat) : ℤ) * sb64 L 24)
        | 2 => 2 * ((cid.y : ℤ) * sb64 L 32)
        | _ => 2 * ((cid.z : ℤ) * sb64 L 40)) % 2 ^ 64)) := by
      intro p hp; simp only [oAtomsW4, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hp0_mod
      · exact ho1
      · exact ho_h
      · exact ho_b
    have hval := eval_dot_write (rowOff := 64) (cond := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t_977) (t_9))
      (doAtoms := doAtomsW4) (oAtoms := oAtomsW4) (ps := pairsW4)
      cf hcells hcx hcy hcz ht hgd_t (by decide : 64 < 80)
      htid_env hp12_env hdiff_ev hdiff2_ev hcond_ev hatDo hatO
      (w_val := w_4.value) w4_table_ok (by decide) (by decide)
    have hnmc : noMathConst w_4.value.readExp = true := by decide
    change ∃ v, exactValMath env M₀ w_4.value = some v ∧ _
    rw [exactValMath_eq_exactVal hnmc]
    exact finish_dsoftmax_write cf hcy hcz hlay hview hidx_eq hval
  -- j = 5 (w_5, softmax_lse_log2)
  · have hiter0 : iter = 0 := hiter
    subst hiter0
    obtain ⟨ht_bm, _⟩ := lse_guard_facts cf hcx ht hguard
    have hidx_eq := lse_indices_at cf hcx hcy hcz ht hidx
    exact finish_lse_write cf hcx hcy hcz ht_bm htid_env hcx_env hb64_env hh64_env
      hp120_env hp128_env hp136_env hdiff_ev hlay hview hidx_eq
  · exact finish_dqaccum_write cf hlay hview (w := w_6) rfl rfl rfl
  · exact finish_dqaccum_write cf hlay hview (w := w_7) rfl rfl rfl
  · exact finish_dqaccum_write cf hlay hview (w := w_8) rfl rfl rfl
  · exact finish_dqaccum_write cf hlay hview (w := w_9) rfl rfl rfl
  · exact finish_dqaccum_write cf hlay hview (w := w_10) rfl rfl rfl
  · exact finish_dqaccum_write cf hlay hview (w := w_11) rfl rfl rfl
  · exact finish_dqaccum_write cf hlay hview (w := w_12) rfl rfl rfl
  · exact finish_dqaccum_write cf hlay hview (w := w_13) rfl rfl rfl
  · exact finish_dqaccum_write cf hlay hview (w := w_14) rfl rfl rfl
  · exact finish_dqaccum_write cf hlay hview (w := w_15) rfl rfl rfl
  · exact finish_dqaccum_write cf hlay hview (w := w_16) rfl rfl rfl
  · exact finish_dqaccum_write cf hlay hview (w := w_17) rfl rfl rfl
  · exact finish_dqaccum_write cf hlay hview (w := w_18) rfl rfl rfl
  · exact finish_dqaccum_write cf hlay hview (w := w_19) rfl rfl rfl
  · exact finish_dqaccum_write cf hlay hview (w := w_20) rfl rfl rfl
  · exact finish_dqaccum_write cf hlay hview (w := w_21) rfl rfl rfl
  · exact finish_dqaccum_write cf hlay hview (w := w_22) rfl rfl rfl
  · exact finish_dqaccum_write cf hlay hview (w := w_23) rfl rfl rfl
  · exact finish_dqaccum_write cf hlay hview (w := w_24) rfl rfl rfl
  · exact finish_dqaccum_write cf hlay hview (w := w_25) rfl rfl rfl
  -- j = 26 (w_26, dq_semaphore)
  · have hiter0 : iter = 0 := hiter
    subst hiter0
    exact finish_dqsem_write cf hpre_orig hL ht hguard hlay hview
  · omega

end Proof

#print axioms final_values

end FA_3.FlashAttnBwdPreprocess.«86c56b7081».Functional
