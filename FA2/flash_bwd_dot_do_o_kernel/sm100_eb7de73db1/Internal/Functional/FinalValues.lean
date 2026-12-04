import FA2.flash_bwd_dot_do_o_kernel.sm100_eb7de73db1.Internal.Functional.Summary
import Reconstruct.FinalValue

/-!
# Standalone, Decoupled, Release-Clean Functional Proof (`FinalValues`) for
`flash_bwd_dot_do_o_kernel` (`sm100_eb7de73db1`, sm100, `Clear_dQaccum = true`)

Pure `ProofCore`-only (zero `Structural/`, zero `Numerics/`, zero `Check`, zero `ErrorBound`,
zero SMT, zero `sorryAx`, zero `native_decide`) unconditional functional correctness proof
establishing that all 34 global stores of `flash_bwd_dot_do_o_kernel` (`sm100_eb7de73db1`)
  evaluate in exact PTX semantics (`exactVal`) to `(flash_bwd_dot_do_o_kernel_spec true).f_math` / `f_machine`:

`dsoftmax_sum[b, h, i] = ∑ d : Fin D, dout[b, i, h, d] * o[b, i, h, d]`.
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

namespace FA_2.flash_bwd_dot_do_o_kernel.sm100_eb7de73db1.Functional

section Helpers
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 1. Pure Integer, Bitwise, & `SymTerm` Building Blocks -/

private theorem toSigned_of_lt {w : Width} {x : ℤ} (hx : x < 2 ^ (w.bits - 1)) :
    toSigned w x = x := by
  unfold toSigned; split_ifs with h <;> [omega; rfl]

private theorem toSigned_w64_mod (x : ℤ) : toSigned .w64 x % 2 ^ 64 = x % 2 ^ 64 := by
  unfold toSigned; split_ifs
  · rw [show x - 2 ^ Width.w64.bits = x + (-1) * 2 ^ 64 by simp [Width.bits]; ring, Int.add_mul_emod_self_right]
  · rfl

private theorem signedBits_w32_of_lt {x : ℤ} (h : x < 2 ^ 31) : signedBits .w32 x = x := by
  unfold signedBits; split_ifs <;> (simp only [Width.bits, Nat.reduceSub, Int.reducePow] at *; try omega)

private theorem signedBits_w64_nonneg {x : ℤ} (h0 : 0 ≤ x) (h64 : x < 2 ^ 64) (hs : 0 ≤ signedBits .w64 x) :
    signedBits .w64 x = x ∧ x < 2 ^ 63 := by
  unfold signedBits at hs ⊢
  simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hs ⊢
  split_ifs at hs ⊢ with h <;> omega

private theorem exactVal_app1_int {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {f : Fn1} {a : SymTerm} {xa z : ℤ}
    (hd : f.isData = false) (ha : exactVal env M₀ a = some (.int xa)) (hf : f.eval xa = some z) :
    exactVal env M₀ (.app1 f a) = some (.int z) := by
  unfold exactVal at ha ⊢
  have hrm : readsMath (.app1 f a) = false := by
    cases f with | fun1 op _ _ => cases op <;> simp [Fn1.isData] at hd | _ => rfl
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
    cases f with | fbin op _ _ => cases op <;> simp [isPureIntFn2, Fn2.isData] at hp | _ => rfl
  rw [readExp_of_readsMath_false hrm]
  have hd : f.isData = false := by cases f <;> simp [isPureIntFn2, Fn2.isData] at hp ⊢
  have hnc : ∀ s w, f ≠ .cutValue s w := by cases f <;> simp [isPureIntFn2] at hp ⊢
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal_int hd hnc env M₀ xa xb, hf, Option.map_some]

private theorem exactVal_pnot {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {xa : ℤ} (ha : exactVal env M₀ a = some (.int xa)) (h01 : xa = 0 ∨ xa = 1) :
    exactVal env M₀ (.app1 .pnot a) = some (.int (if xa = 0 then 1 else 0)) := by
  refine exactVal_app1_int rfl ha ?_
  rcases h01 with rfl | rfl <;> rfl

private theorem exactVal_pbin_and {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {xa xb : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) (hb : exactVal env M₀ b = some (.int xb)) :
    exactVal env M₀ (.app2 (.pbin .and) a b) = some (.int (if xa = 1 ∧ xb = 1 then 1 else 0)) := by
  refine exactVal_app2_int rfl ha hb ?_
  dsimp only [Fn2.eval]; simp only [Option.some.injEq, Bool.and_eq_true, beq_iff_eq]

private theorem exactVal_and_b32_c {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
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

private theorem exactVal_shr_u32_c {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {xa : Nat} (sh : Nat)
    (ha : exactVal env M₀ a = some (.int xa)) (hxa : xa < 2 ^ 32) (hsh : sh < 32) :
    exactVal env M₀ (.app2 (.shr { basic := .u, width := .w32 }) a (.const sh)) =
      some (.int ((xa >>> sh : Nat) : ℤ)) := by
  refine exactVal_app2_int rfl ha (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, ITy.read]
  simp only [Width.bits, reduceCtorEq, ↓reduceIte, Int.toNat_natCast,
    Nat.min_eq_left (Nat.le_of_lt hsh), Option.some.injEq]
  have h1 : (xa : ℤ) % 2 ^ 32 = (xa : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hxa)
  rw [Nat.shiftRight_eq_div_pow, show ((xa / 2 ^ sh : Nat) : ℤ) = (xa : ℤ) / (2 ^ sh : ℤ) by push_cast; rfl]
  have h2 : xa / 2 ^ sh < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self xa (2 ^ sh)) hxa
  rw [show ((xa : ℤ) / (2 ^ sh : ℤ)) = ((xa / 2 ^ sh : Nat) : ℤ) by push_cast; rfl]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast h2)

private theorem exactVal_shr_u64_c {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {xa : Nat} (sh : Nat)
    (ha : exactVal env M₀ a = some (.int xa)) (hxa : xa < 2 ^ 64) (hsh : sh < 64) :
    exactVal env M₀ (.app2 (.shr { basic := .u, width := .w64 }) a (.const sh)) =
      some (.int ((xa >>> sh : Nat) : ℤ)) := by
  refine exactVal_app2_int rfl ha (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, ITy.read]
  simp only [Width.bits, reduceCtorEq, ↓reduceIte, Int.toNat_natCast,
    Nat.min_eq_left (Nat.le_of_lt hsh), Option.some.injEq]
  rw [Nat.shiftRight_eq_div_pow, show ((xa / 2 ^ sh : Nat) : ℤ) = (xa : ℤ) / (2 ^ sh : ℤ) by push_cast; rfl]
  have h2 : xa / 2 ^ sh < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self xa (2 ^ sh)) hxa
  rw [show ((xa : ℤ) / (2 ^ sh : ℤ)) = ((xa / 2 ^ sh : Nat) : ℤ) by push_cast; rfl]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast h2)

private theorem exactVal_and_b64_c {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {xa m : Nat}
    (ha : exactVal env M₀ a = some (.int xa)) (hxa : xa < 2 ^ 64) (hm : m < 2 ^ 64) :
    exactVal env M₀ (.app2 (.ibin .and { basic := .b, width := .w64 }) a (.const m)) =
      some (.int ((xa &&& m : Nat) : ℤ)) := by
  refine exactVal_app2_int rfl ha (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Option.map]
  simp only [Width.bits, reduceCtorEq, ↓reduceIte, Option.some.injEq]
  have h1 : (xa : ℤ) % 2 ^ 64 = (xa : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hxa)
  have h2 : (m : ℤ) % 2 ^ 64 = (m : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hm)
  rw [h1, h2, Int.toNat_natCast, Int.toNat_natCast]
  have h3 : (xa &&& m : Nat) < 2 ^ 64 := lt_of_le_of_lt Nat.and_le_left hxa
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast h3)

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

private theorem exactVal_add_w64_mod {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {xa xb : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) (hb : exactVal env M₀ b = some (.int xb)) :
    exactVal env M₀ (.app2 (.ibin .add { basic := bas, width := .w64 }) a b) =
      some (.int ((xa + xb) % 2 ^ 64)) := by
  refine exactVal_app2_int rfl ha hb ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]
  cases bas <;> (simp only [reduceCtorEq, ↓reduceIte, Width.bits]; try rfl)
  congr 1; rw [Int.add_emod, toSigned_w64_mod, toSigned_w64_mod, ← Int.add_emod]

private theorem exactVal_mulLo_s64_mod {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {xa xb : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) (hb : exactVal env M₀ b = some (.int xb)) :
    exactVal env M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) a b) =
      some (.int ((xa * xb) % 2 ^ 64)) := by
  refine exactVal_app2_int rfl ha hb ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [↓reduceIte, Width.bits]
  congr 1; rw [Int.mul_emod, toSigned_w64_mod, toSigned_w64_mod, ← Int.mul_emod]

private theorem exactVal_shl_w64_1 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a : SymTerm} {xa : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) :
    exactVal env M₀ (.app2 (.shl { basic := bas, width := .w64 }) a (.const 1)) =
      some (.int ((2 * xa) % 2 ^ 64)) := by
  refine exactVal_app2_int rfl ha (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, Width.bits]; norm_num; congr 1; ring

private theorem exactVal_cvt_w32_to_w64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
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

private theorem exactVal_setp_s32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {c : Cmp}
    {a b : SymTerm} {xa xb : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) (hb : exactVal env M₀ b = some (.int xb))
    (ha0 : 0 ≤ xa) (ha31 : xa < 2 ^ 31) (hb0 : 0 ≤ xb) (hb31 : xb < 2 ^ 31) :
    exactVal env M₀ (.app2 (.setp c { basic := .s, width := .w32 }) a b) =
      some (.int (if c.eval xa xb then 1 else 0)) := by
  refine exactVal_app2_int rfl ha hb ?_
  dsimp only [Fn2.eval, ITy.read]; simp only [↓reduceIte]
  rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega),
      toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]

private theorem exactVal_setp_s64_zero {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {xa : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) (h0 : 0 ≤ xa) (h64 : xa < 2 ^ 64) :
    exactVal env M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) a (.const 0)) =
      some (.int (if xa = 0 then 1 else 0)) := by
  refine exactVal_app2_int rfl ha (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, Cmp.eval, ITy.read]; simp only [↓reduceIte]
  have hz : toSigned .w64 0 = 0 := rfl
  rw [hz]
  have hiff : toSigned .w64 xa = 0 ↔ xa = 0 := by
    unfold toSigned; simp only [Width.bits, Int.reducePow]; split_ifs <;> omega
  by_cases h : xa = 0 <;> simp [h, hz, hiff, beq_iff_eq, bne_iff_ne]

private theorem exactVal_setp_s64_ne_zero {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {xa : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) (h0 : 0 ≤ xa) (h64 : xa < 2 ^ 64) :
    exactVal env M₀ (.app2 (.setp .ne { basic := .s, width := .w64 }) a (.const 0)) =
      some (.int (if xa ≠ 0 then 1 else 0)) := by
  refine exactVal_app2_int rfl ha (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, Cmp.eval, ITy.read]; simp only [↓reduceIte]
  have hz : toSigned .w64 0 = 0 := rfl
  rw [hz]
  have hiff : toSigned .w64 xa ≠ 0 ↔ xa ≠ 0 := by
    unfold toSigned; simp only [Width.bits, Int.reducePow]; split_ifs <;> omega
  by_cases h : xa = 0 <;> simp [h, hz, hiff, beq_iff_eq, bne_iff_ne]

private theorem exactVal_mulWide_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {xa xb : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) (hb : exactVal env M₀ b = some (.int xb))
    (ha0 : 0 ≤ xa) (ha32 : xa < 2 ^ 32) (hb0 : 0 ≤ xb) (hb32 : xb < 2 ^ 32) :
    exactVal env M₀ (.app2 (.mulWide { basic := .u, width := .w32 }) a b) =
      some (.int (xa * xb)) := by
  refine exactVal_app2_int rfl ha hb ?_
  dsimp only [Fn2.eval, ITy.read]; simp only [reduceCtorEq, ↓reduceIte, Width.bits]
  congr 1; exact Int.emod_eq_of_lt (mul_nonneg ha0 hb0) (by nlinarith)

private theorem exactVal_shl32_lit {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a : SymTerm} {xa : ℤ} (sh : Nat) (hsh : sh < 32)
    (ha : exactVal env M₀ a = some (.int xa))
    (h0 : 0 ≤ xa) (hlt : xa * 2 ^ sh < 2 ^ 32) :
    exactVal env M₀ (.app2 (.shl { basic := bas, width := .w32 }) a (.const sh)) =
      some (.int (xa * 2 ^ sh)) := by
  refine exactVal_app2_int rfl ha (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, Width.bits]
  rw [Int.toNat_natCast, Nat.min_eq_left (by omega)]
  congr 1; exact Int.emod_eq_of_lt (mul_nonneg h0 (by positivity)) hlt

private theorem exactVal_sub32_mod {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {xa xb : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) (hb : exactVal env M₀ b = some (.int xb))
    (ha0 : 0 ≤ xa) (ha31 : xa < 2 ^ 31) (hb0 : 0 ≤ xb) (hb31 : xb < 2 ^ 31) :
    exactVal env M₀ (.app2 (.ibin .sub { basic := .s, width := .w32 }) a b) =
      some (.int ((xa - xb) % 2 ^ 32)) := by
  refine exactVal_app2_int rfl ha hb ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [↓reduceIte, Width.bits]
  rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega),
      toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]

private theorem srcValue_same_float_num {x y : 𝕜} (h : x = y) :
    SrcValue.Same (decodeVal (.float .fp32) (.num .fp32 (x : ExtReal 𝕜))) (SrcValue.real (y : ExtReal 𝕜)) := by
  rw [h]; simp [decodeVal, SrcType.decode, SrcValue.Same, FP.ofVal]

/-! ## 2. `CoreFacts` & Isolated `o` / `dout` `.w32` Memory Loads (Zero `Structural` Dependency) -/

private structure CoreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (i : (memSpec (𝕜 := 𝕜)).In sz) : Prop where
  h_clear   : sz.clear = true
  h_cl_in   : i.Clear_dQaccum = true
  hgy       : L.nctaid.y = sz.B
  hgz       : L.nctaid.z = sz.H
  hB_lt     : sz.B < 2 ^ 16
  hH_lt     : sz.H < 2 ^ 16
  hcx_lim   : L.nctaid.x < 2 ^ 31
  hgx       : (L.nctaid.x : ℤ) = (paramInt L 180 .w32 + 63) / 64
  hload_224 : MemRead.load L.param 224 .w64 = some (.int (paramInt L 224 .w64))
  hload_180 : MemRead.load L.param 180 .w32 = some (.int (paramInt L 180 .w32))
  hload_192 : MemRead.load L.param 192 .w32 = some (.int (paramInt L 192 .w32))
  hload_196 : MemRead.load L.param 196 .w32 = some (.int (paramInt L 196 .w32))
  hload_464 : MemRead.load L.param 464 .w8  = some (.int (paramInt L 464 .w8))
  hload_112 : MemRead.load L.param 112 .w64 = some (.int (paramInt L 112 .w64))
  hload_128 : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hload_136 : MemRead.load L.param 136 .w64 = some (.int (paramInt L 136 .w64))
  hload_144 : MemRead.load L.param 144 .w64 = some (.int (paramInt L 144 .w64))
  hload_472 : MemRead.load L.param 472 .w64 = some (.int (paramInt L 472 .w64))
  hload_528 : MemRead.load L.param 528 .w64 = some (.int (paramInt L 528 .w64))
  hload_536 : MemRead.load L.param 536 .w64 = some (.int (paramInt L 536 .w64))
  hload_544 : MemRead.load L.param 544 .w64 = some (.int (paramInt L 544 .w64))
  hp112_b   : 0 ≤ paramInt L 112 .w64 ∧ paramInt L 112 .w64 < 2 ^ 64
  hp472_b   : 0 ≤ paramInt L 472 .w64 ∧ paramInt L 472 .w64 < 2 ^ 64
  hD        : paramInt L 192 .w32 = (sz.D : ℤ)
  hD_bounds : 96 < sz.D ∧ sz.D ≤ 128 ∧ sz.D % 8 = 0
  hunpad    : paramInt L 464 .w8 = if paramInt L 224 .w64 = 0 then 0 else 1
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
  ho_load   : ∀ (b : Fin sz.B) (row : Fin (sz.seqlen_q b)) (h : Fin sz.H) (col : ℕ)
      (hc0 : col < sz.D) (hc1 : col + 1 < sz.D) (heven : col % 2 = 0) (bat : ℤ),
      (paramInt L 224 .w64 = 0 → bat = (b : ℤ) * paramInt L 128 .w64) →
      (paramInt L 224 .w64 ≠ 0 → ∃ cu0 : ℤ,
      MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int cu0) ∧
        0 ≤ cu0 ∧ cu0 < 2 ^ 31 ∧ bat = cu0 * paramInt L 136 .w64) →
      let addr := paramInt L 112 .w64 + 2 * (bat + (row : ℤ) * paramInt L 136 .w64 + (h : ℤ) * paramInt L 144 .w64 + (col : ℤ))
      0 ≤ addr ∧ addr < 2 ^ 64 ∧
      MemRead.load M₀ addr.toNat .w32 =
        some (.pair (.num .bf16 (i.o b row h ⟨col, hc0⟩ : ExtReal 𝕜))
                    (.num .bf16 (i.o b row h ⟨col + 1, hc1⟩ : ExtReal 𝕜)))
  hdo_load  : ∀ (b : Fin sz.B) (row : Fin (sz.seqlen_q b)) (h : Fin sz.H) (col : ℕ)
      (hc0 : col < sz.D) (hc1 : col + 1 < sz.D) (heven : col % 2 = 0) (bat : ℤ),
      (paramInt L 224 .w64 = 0 → bat = (b : ℤ) * paramInt L 528 .w64) →
      (paramInt L 224 .w64 ≠ 0 → ∃ cu0 : ℤ,
      MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int cu0) ∧
        0 ≤ cu0 ∧ cu0 < 2 ^ 31 ∧ bat = cu0 * paramInt L 536 .w64) →
      let addr := paramInt L 472 .w64 + 2 * (bat + (row : ℤ) * paramInt L 536 .w64 + (h : ℤ) * paramInt L 544 .w64 + (col : ℤ))
      0 ≤ addr ∧ addr < 2 ^ 64 ∧
      MemRead.load M₀ addr.toNat .w32 =
        some (.pair (.num .bf16 (i.dout b row h ⟨col, hc0⟩ : ExtReal 𝕜))
                    (.num .bf16 (i.dout b row h ⟨col + 1, hc1⟩ : ExtReal 𝕜)))

set_option maxHeartbeats 1200000 in
private theorem extract_bf16_w16_o {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : flash_bwd_dot_do_o_kernel_In 𝕜 sz.B sz.H sz.D sz.seqlen_q}
    (hcl : sz.clear = true)
    (hvim : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hp224_m : MemRead.intAt? L.param 224 .w64 = some (paramInt L 224 .w64))
    (hp112_m : MemRead.intAt? L.param 112 .w64 = some (paramInt L 112 .w64))
    (hp128_m : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64))
    (hp136_m : MemRead.intAt? L.param 136 .w64 = some (paramInt L 136 .w64))
    (hp144_m : MemRead.intAt? L.param 144 .w64 = some (paramInt L 144 .w64))
    (h224_nn : 0 ≤ paramInt L 224 .w64)
    (hs128 : signedBits .w64 (paramInt L 128 .w64) = paramInt L 128 .w64)
    (hs136 : signedBits .w64 (paramInt L 136 .w64) = paramInt L 136 .w64)
    (hs144 : signedBits .w64 (paramInt L 144 .w64) = paramInt L 144 .w64)
    (b : Fin sz.B) (row : Fin (sz.seqlen_q b)) (h : Fin sz.H) (d : Fin sz.D) (bat : ℤ)
    (hbat0 : paramInt L 224 .w64 = 0 → bat = (b : ℤ) * paramInt L 128 .w64)
    (hbat1 : paramInt L 224 .w64 ≠ 0 → ∃ cu0 : ℤ,
      MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int cu0) ∧
      0 ≤ cu0 ∧ cu0 < 2 ^ 31 ∧ bat = cu0 * paramInt L 136 .w64) :
    let addr := paramInt L 112 .w64 + 2 * (bat + (row : ℤ) * paramInt L 136 .w64 + (h : ℤ) * paramInt L 144 .w64 + (d : ℤ))
    0 ≤ addr ∧ addr + 2 ≤ 2 ^ 64 ∧
    MemRead.load M₀ addr.toNat .w16 = some (.num .bf16 (i.o b row h d : ExtReal 𝕜)) := by
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_dot_do_o_kernel_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre hvim
  rw [hcl] at hpre hvim
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons] at hLow
  have hraw := hLow.1 ⟨b, row, h, d, ()⟩
  clear hLow
  have hmem_o := (hvim _ rfl).1 _ (List.mem_cons_self ..) _ rfl ⟨b, row, h, d, ()⟩
  clear hvim
  dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
    Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα] at hmem_o
  have hev_addr : eval binding params L M₀
      (Layout.Expr.var "params.o_ptr" +
        ((Layout.Expr.var "params.cu_seqlens_q").ite
          ((Layout.Expr.var "params.cu_seqlens_q")[b] * Layout.Expr.var "params.o_row_stride")
          (↑(b : ℕ) * Layout.Expr.var "params.o_batch_stride") +
          ↑(row : ℕ) * Layout.Expr.var "params.o_row_stride" +
          ↑(h : ℕ) * Layout.Expr.var "params.o_head_stride" + ↑(d : ℕ))) =
      some (.pointer (paramInt L 112 .w64 + 2 * (bat + (row : ℤ) * paramInt L 136 .w64 + (h : ℤ) * paramInt L 144 .w64 + (d : ℤ)))
        (.float .bf16)) := by
    by_cases hcu : paramInt L 224 .w64 = 0
    · rw [hbat0 hcu]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        hp224_m, hp112_m, hp128_m, hp136_m, hp144_m, hcu, hs128, hs136, hs144,
        SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.bf16]
      ring
    · obtain ⟨cu0, hcu0_l, hcu0_nn, hcu0_lt, hbat_eq⟩ := hbat1 hcu
      rw [hbat_eq]
      have hcu0_intAt : MemRead.intAt? M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some cu0 := by
        simp [MemRead.intAt?, hcu0_l]
      have hp0 : ¬ (paramInt L 224 .w64 + (b : ℤ) * 4 < 0) := by omega
      have hcu0_sb : signedBits .w32 cu0 = cu0 := signedBits_w32_of_lt hcu0_lt
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        hp224_m, hp112_m, hp128_m, hp136_m, hp144_m, hcu, hp0, hcu0_intAt, hcu0_sb,
        hs128, hs136, hs144,
        SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.bf16]
      ring
  have hbnds := hmem_o _ (.float .bf16) .w16 hev_addr rfl
  simp only [Width.bytes] at hbnds
  refine ⟨hbnds.1, hbnds.2, ?_⟩
  have hnn : ¬ (paramInt L 112 .w64 + 2 * (bat + (row : ℤ) * paramInt L 136 .w64 + (h : ℤ) * paramInt L 144 .w64 + (d : ℤ)) < 0) := by omega
  dsimp only [GetElem.getElem] at hev_addr
  simp only [Spec.Lowering.read, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
    Spec.Shape.at, Spec.Lowering.tensor_nil, cast_eq, Option.map_some, deref] at hraw
  rw [hev_addr] at hraw
  lowered_simp [hnn, SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.bf16] at hraw
  set addr := paramInt L 112 .w64 + 2 * (bat + (row : ℤ) * paramInt L 136 .w64 + (h : ℤ) * paramInt L 144 .w64 + (d : ℤ))
  exact hraw

set_option maxHeartbeats 1200000 in
private theorem extract_bf16_w16_dout {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : flash_bwd_dot_do_o_kernel_In 𝕜 sz.B sz.H sz.D sz.seqlen_q}
    (hcl : sz.clear = true)
    (hvim : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hp224_m : MemRead.intAt? L.param 224 .w64 = some (paramInt L 224 .w64))
    (hp472_m : MemRead.intAt? L.param 472 .w64 = some (paramInt L 472 .w64))
    (hp528_m : MemRead.intAt? L.param 528 .w64 = some (paramInt L 528 .w64))
    (hp536_m : MemRead.intAt? L.param 536 .w64 = some (paramInt L 536 .w64))
    (hp544_m : MemRead.intAt? L.param 544 .w64 = some (paramInt L 544 .w64))
    (h224_nn : 0 ≤ paramInt L 224 .w64)
    (hs528 : signedBits .w64 (paramInt L 528 .w64) = paramInt L 528 .w64)
    (hs536 : signedBits .w64 (paramInt L 536 .w64) = paramInt L 536 .w64)
    (hs544 : signedBits .w64 (paramInt L 544 .w64) = paramInt L 544 .w64)
    (b : Fin sz.B) (row : Fin (sz.seqlen_q b)) (h : Fin sz.H) (d : Fin sz.D) (bat : ℤ)
    (hbat0 : paramInt L 224 .w64 = 0 → bat = (b : ℤ) * paramInt L 528 .w64)
    (hbat1 : paramInt L 224 .w64 ≠ 0 → ∃ cu0 : ℤ,
      MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int cu0) ∧
      0 ≤ cu0 ∧ cu0 < 2 ^ 31 ∧ bat = cu0 * paramInt L 536 .w64) :
    let addr := paramInt L 472 .w64 + 2 * (bat + (row : ℤ) * paramInt L 536 .w64 + (h : ℤ) * paramInt L 544 .w64 + (d : ℤ))
    0 ≤ addr ∧ addr + 2 ≤ 2 ^ 64 ∧
    MemRead.load M₀ addr.toNat .w16 = some (.num .bf16 (i.dout b row h d : ExtReal 𝕜)) := by
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_dot_do_o_kernel_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre hvim
  rw [hcl] at hpre hvim
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons] at hLow
  have hraw := hLow.2.1 ⟨b, row, h, d, ()⟩
  clear hLow
  have hmem_do := (hvim _ rfl).1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ rfl ⟨b, row, h, d, ()⟩
  clear hvim
  dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
    Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα] at hmem_do
  have hev_addr : eval binding params L M₀
      (Layout.Expr.var "params.do_ptr" +
        ((Layout.Expr.var "params.cu_seqlens_q").ite
          ((Layout.Expr.var "params.cu_seqlens_q")[b] * Layout.Expr.var "params.do_row_stride")
          (↑(b : ℕ) * Layout.Expr.var "params.do_batch_stride") +
          ↑(row : ℕ) * Layout.Expr.var "params.do_row_stride" +
          ↑(h : ℕ) * Layout.Expr.var "params.do_head_stride" + ↑(d : ℕ))) =
      some (.pointer (paramInt L 472 .w64 + 2 * (bat + (row : ℤ) * paramInt L 536 .w64 + (h : ℤ) * paramInt L 544 .w64 + (d : ℤ)))
        (.float .bf16)) := by
    by_cases hcu : paramInt L 224 .w64 = 0
    · rw [hbat0 hcu]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        hp224_m, hp472_m, hp528_m, hp536_m, hp544_m, hcu, hs528, hs536, hs544,
        SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.bf16]
      ring
    · obtain ⟨cu0, hcu0_l, hcu0_nn, hcu0_lt, hbat_eq⟩ := hbat1 hcu
      rw [hbat_eq]
      have hcu0_intAt : MemRead.intAt? M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some cu0 := by
        simp [MemRead.intAt?, hcu0_l]
      have hp0 : ¬ (paramInt L 224 .w64 + (b : ℤ) * 4 < 0) := by omega
      have hcu0_sb : signedBits .w32 cu0 = cu0 := signedBits_w32_of_lt hcu0_lt
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        hp224_m, hp472_m, hp528_m, hp536_m, hp544_m, hcu, hp0, hcu0_intAt, hcu0_sb,
        hs528, hs536, hs544,
        SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.bf16]
      ring
  have hbnds := hmem_do _ (.float .bf16) .w16 hev_addr rfl
  simp only [Width.bytes] at hbnds
  refine ⟨hbnds.1, hbnds.2, ?_⟩
  have hnn : ¬ (paramInt L 472 .w64 + 2 * (bat + (row : ℤ) * paramInt L 536 .w64 + (h : ℤ) * paramInt L 544 .w64 + (d : ℤ)) < 0) := by omega
  dsimp only [GetElem.getElem] at hev_addr
  simp only [Spec.Lowering.read, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
    Spec.Shape.at, Spec.Lowering.tensor_nil, cast_eq, Option.map_some, deref] at hraw
  rw [hev_addr] at hraw
  lowered_simp [hnn, SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.bf16] at hraw
  set addr := paramInt L 472 .w64 + 2 * (bat + (row : ℤ) * paramInt L 536 .w64 + (h : ℤ) * paramInt L 544 .w64 + (d : ℤ))
  exact hraw

set_option maxHeartbeats 2000000 in
private theorem extract_coreFacts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hM : MemIntFits M₀)
    (hcells : MemRead.CellsDisjoint M₀)
    (hspec : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hcx_pos : 0 < L.nctaid.x) :
    CoreFacts L M₀ sz i := by
  have hpre_orig := hpre
  have hvim : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ := (hspec.2.2.2.2.2 sz s i hpre).1
  have p224 := hL.intParam_facts (off := 224) (w := .w64) (by decide) (by decide)
  have p180 := hL.intParam_facts (off := 180) (w := .w32) (by decide) (by decide)
  have p192 := hL.intParam_facts (off := 192) (w := .w32) (by decide) (by decide)
  have p196 := hL.intParam_facts (off := 196) (w := .w32) (by decide) (by decide)
  have p464 := hL.intParam_facts (off := 464) (w := .w8)  (by decide) (by decide)
  have p112 := hL.intParam_facts (off := 112) (w := .w64) (by decide) (by decide)
  have p128 := hL.intParam_facts (off := 128) (w := .w64) (by decide) (by decide)
  have p136 := hL.intParam_facts (off := 136) (w := .w64) (by decide) (by decide)
  have p144 := hL.intParam_facts (off := 144) (w := .w64) (by decide) (by decide)
  have p472 := hL.intParam_facts (off := 472) (w := .w64) (by decide) (by decide)
  have p528 := hL.intParam_facts (off := 528) (w := .w64) (by decide) (by decide)
  have p536 := hL.intParam_facts (off := 536) (w := .w64) (by decide) (by decide)
  have p544 := hL.intParam_facts (off := 544) (w := .w64) (by decide) (by decide)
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
  rcases hLow with ⟨hu1, hu2, h_seqq, h_cl_in, hu3, h_b, h_h, h_d, h_cu_ok, hu4, hu5, h_unpad, hu6, h_cu_mem,
    h_align, hu7, h_str_mod8, h_str_nn, h_pdrop, h_grid, hu8, h_kt2, hu9, hu10⟩
  clear hu1 hu2 hu3 hu4 hu5 hu6 hu7 hu8 hu9 hu10
  have hcl_in_eq : i.Clear_dQaccum = true := by
    have hc := h_cl_in ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hc
    cases hi : i.Clear_dQaccum <;> simp [hi] at hc ⊢
  have hB_mem : ∃ zB, MemRead.intAt? L.param 176 .w32 = some zB ∧ signedBits .w32 zB = (sz.B : ℤ) := by
    have h := h_b ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at h
    cases hm : MemRead.intAt? L.param 176 .w32 with
    | none => simp [hm] at h
    | some zB => simp [hm] at h; exact ⟨zB, rfl, h⟩
  obtain ⟨zB, hzB_mem, hzB_eq⟩ := hB_mem
  have hH_mem : ∃ zH, MemRead.intAt? L.param 96 .w32 = some zH ∧ signedBits .w32 zH = (sz.H : ℤ) := by
    have h := h_h ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at h
    cases hm : MemRead.intAt? L.param 96 .w32 with
    | none => simp [hm] at h
    | some zH => simp [hm] at h; exact ⟨zH, rfl, h⟩
  obtain ⟨zH, hzH_mem, hzH_eq⟩ := hH_mem
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    p224.2.1, p180.2.1, p192.2.1, p464.2.1, hzB_mem, hzH_mem, hzB_eq, hzH_eq] at h_d h_unpad h_grid h_kt2
  have p224_b := p224.2.2; have p180_b := p180.2.2; have p192_b := p192.2.2; have p464_b := p464.2.2
  have p112_b := p112.2.2; have p128_b := p128.2.2; have p136_b := p136.2.2; have p144_b := p144.2.2
  have p472_b := p472.2.2; have p528_b := p528.2.2; have p536_b := p536.2.2; have p544_b := p544.2.2
  simp only [Width.bits, Int.reducePow] at p224_b p180_b p192_b p464_b p112_b p128_b p136_b p144_b p472_b p528_b p536_b p544_b
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at h_d h_unpad h_grid h_kt2
  have h_d_eq : paramInt L 192 .w32 = (sz.D : ℤ) := by omega
  have hD_lt31 : (sz.D : ℤ) < 2147483648 := by omega
  have hD_b : 96 < sz.D ∧ sz.D ≤ 128 ∧ sz.D % 8 = 0 := by
    rw [h_d_eq] at h_kt2
    simp only [hD_lt31, ↓reduceIte] at h_kt2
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
  have hs180 : signedBits .w32 (paramInt L 180 .w32) = paramInt L 180 .w32 := signedBits_w32_of_lt hlq_b.2
  have h_al : paramInt L 112 .w64 % 16 = 0 ∧ paramInt L 472 .w64 % 16 = 0 := by
    have ha := h_align ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p112.2.1, p472.2.1] at ha
    exact ⟨by omega, by omega⟩
  have h_s_nn : 0 ≤ signedBits .w64 (paramInt L 128 .w64) ∧ 0 ≤ signedBits .w64 (paramInt L 136 .w64) ∧
      0 ≤ signedBits .w64 (paramInt L 144 .w64) ∧ 0 ≤ signedBits .w64 (paramInt L 528 .w64) ∧
      0 ≤ signedBits .w64 (paramInt L 536 .w64) ∧ 0 ≤ signedBits .w64 (paramInt L 544 .w64) := by
    have hn := h_str_nn ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      p128.2.1, p136.2.1, p144.2.1, p528.2.1, p536.2.1, p544.2.1] at hn
    exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2⟩
  have hs128 := (signedBits_w64_nonneg p128_b.1 p128_b.2 h_s_nn.1).1
  have hs136 := (signedBits_w64_nonneg p136_b.1 p136_b.2 h_s_nn.2.1).1
  have hs144 := (signedBits_w64_nonneg p144_b.1 p144_b.2 h_s_nn.2.2.1).1
  have hs528 := (signedBits_w64_nonneg p528_b.1 p528_b.2 h_s_nn.2.2.2.1).1
  have hs536 := (signedBits_w64_nonneg p536_b.1 p536_b.2 h_s_nn.2.2.2.2.1).1
  have hs544 := (signedBits_w64_nonneg p544_b.1 p544_b.2 h_s_nn.2.2.2.2.2).1
  have h_s_m8 : paramInt L 128 .w64 % 8 = 0 ∧ paramInt L 136 .w64 % 8 = 0 ∧
      paramInt L 144 .w64 % 8 = 0 ∧ paramInt L 528 .w64 % 8 = 0 ∧
      paramInt L 536 .w64 % 8 = 0 ∧ paramInt L 544 .w64 % 8 = 0 := by
    have hm := h_str_mod8 ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      p128.2.1, p136.2.1, p144.2.1, p528.2.1, p536.2.1, p544.2.1,
      hs128, hs136, hs144, hs528, hs536, hs544] at hm
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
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
          p224.2.1, hzB_mem, hcu, hzB_eq] at h_cu_mem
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
  have ho_load : ∀ (b : Fin sz.B) (row : Fin (sz.seqlen_q b)) (h : Fin sz.H) (col : ℕ)
      (hc0 : col < sz.D) (hc1 : col + 1 < sz.D) (heven : col % 2 = 0) (bat : ℤ),
      (paramInt L 224 .w64 = 0 → bat = (b : ℤ) * paramInt L 128 .w64) →
      (paramInt L 224 .w64 ≠ 0 → ∃ cu0 : ℤ,
      MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int cu0) ∧
        0 ≤ cu0 ∧ cu0 < 2 ^ 31 ∧ bat = cu0 * paramInt L 136 .w64) →
      let addr := paramInt L 112 .w64 + 2 * (bat + (row : ℤ) * paramInt L 136 .w64 + (h : ℤ) * paramInt L 144 .w64 + (col : ℤ))
      0 ≤ addr ∧ addr < 2 ^ 64 ∧
      MemRead.load M₀ addr.toNat .w32 =
        some (.pair (.num .bf16 (i.o b row h ⟨col, hc0⟩ : ExtReal 𝕜))
                    (.num .bf16 (i.o b row h ⟨col + 1, hc1⟩ : ExtReal 𝕜))) := by
    intro b row h col hc0 hc1 heven bat hb0 hb1
    have h0 := extract_bf16_w16_o hcl hvim hpre_orig p224.2.1 p112.2.1 p128.2.1 p136.2.1 p144.2.1
      p224_b.1 hs128 hs136 hs144 b row h ⟨col, hc0⟩ bat hb0 hb1
    have h1 := extract_bf16_w16_o hcl hvim hpre_orig p224.2.1 p112.2.1 p128.2.1 p136.2.1 p144.2.1
      p224_b.1 hs128 hs136 hs144 b row h ⟨col + 1, hc1⟩ bat hb0 hb1
    dsimp only at h0 h1 ⊢
    refine ⟨h0.1, by omega, ?_⟩
    have hbat_m2 : bat % 2 = 0 := by
      by_cases hcu : paramInt L 224 .w64 = 0
      · rw [hb0 hcu, Int.mul_emod, show paramInt L 128 .w64 % 2 = 0 by omega, mul_zero]; rfl
      · obtain ⟨cu0, _, _, _, heq⟩ := hb1 hcu; rw [heq, Int.mul_emod, show paramInt L 136 .w64 % 2 = 0 by omega, mul_zero]; rfl
    have haddr_m4 : (paramInt L 112 .w64 + 2 * (bat + (row : ℤ) * paramInt L 136 .w64 + (h : ℤ) * paramInt L 144 .w64 + (col : ℤ))).toNat % Width.w32.bytes = 0 := by
      have h136_m2 : ((row : ℤ) * paramInt L 136 .w64) % 2 = 0 := by rw [Int.mul_emod, show paramInt L 136 .w64 % 2 = 0 by omega, mul_zero]; rfl
      have h144_m2 : ((h : ℤ) * paramInt L 144 .w64) % 2 = 0 := by rw [Int.mul_emod, show paramInt L 144 .w64 % 2 = 0 by omega, mul_zero]; rfl
      have htot4 : (paramInt L 112 .w64 + 2 * (bat + (row : ℤ) * paramInt L 136 .w64 + (h : ℤ) * paramInt L 144 .w64 + (col : ℤ))) % 4 = 0 := by omega
      simp only [Width.bytes]; omega
    have hnext : (paramInt L 112 .w64 + 2 * (bat + (row : ℤ) * paramInt L 136 .w64 + (h : ℤ) * paramInt L 144 .w64 + ((col + 1 : ℕ) : ℤ))).toNat =
        (paramInt L 112 .w64 + 2 * (bat + (row : ℤ) * paramInt L 136 .w64 + (h : ℤ) * paramInt L 144 .w64 + (col : ℤ))).toNat + Width.w16.bytes := by
      simp only [Width.bytes]; push_cast; omega
    rw [hnext] at h1
    exact MemRead.load_double_of_halves hcells (show Width.w16.double? = some .w32 from rfl) haddr_m4 h0.2.2 h1.2.2
  have hdo_load : ∀ (b : Fin sz.B) (row : Fin (sz.seqlen_q b)) (h : Fin sz.H) (col : ℕ)
      (hc0 : col < sz.D) (hc1 : col + 1 < sz.D) (heven : col % 2 = 0) (bat : ℤ),
      (paramInt L 224 .w64 = 0 → bat = (b : ℤ) * paramInt L 528 .w64) →
      (paramInt L 224 .w64 ≠ 0 → ∃ cu0 : ℤ,
      MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int cu0) ∧
        0 ≤ cu0 ∧ cu0 < 2 ^ 31 ∧ bat = cu0 * paramInt L 536 .w64) →
      let addr := paramInt L 472 .w64 + 2 * (bat + (row : ℤ) * paramInt L 536 .w64 + (h : ℤ) * paramInt L 544 .w64 + (col : ℤ))
      0 ≤ addr ∧ addr < 2 ^ 64 ∧
      MemRead.load M₀ addr.toNat .w32 =
        some (.pair (.num .bf16 (i.dout b row h ⟨col, hc0⟩ : ExtReal 𝕜))
                    (.num .bf16 (i.dout b row h ⟨col + 1, hc1⟩ : ExtReal 𝕜))) := by
    intro b row h col hc0 hc1 heven bat hb0 hb1
    have h0 := extract_bf16_w16_dout hcl hvim hpre_orig p224.2.1 p472.2.1 p528.2.1 p536.2.1 p544.2.1
      p224_b.1 hs528 hs536 hs544 b row h ⟨col, hc0⟩ bat hb0 hb1
    have h1 := extract_bf16_w16_dout hcl hvim hpre_orig p224.2.1 p472.2.1 p528.2.1 p536.2.1 p544.2.1
      p224_b.1 hs528 hs536 hs544 b row h ⟨col + 1, hc1⟩ bat hb0 hb1
    dsimp only at h0 h1 ⊢
    refine ⟨h0.1, by omega, ?_⟩
    have hbat_m2 : bat % 2 = 0 := by
      by_cases hcu : paramInt L 224 .w64 = 0
      · rw [hb0 hcu, Int.mul_emod, show paramInt L 528 .w64 % 2 = 0 by omega, mul_zero]; rfl
      · obtain ⟨cu0, _, _, _, heq⟩ := hb1 hcu; rw [heq, Int.mul_emod, show paramInt L 536 .w64 % 2 = 0 by omega, mul_zero]; rfl
    have haddr_m4 : (paramInt L 472 .w64 + 2 * (bat + (row : ℤ) * paramInt L 536 .w64 + (h : ℤ) * paramInt L 544 .w64 + (col : ℤ))).toNat % Width.w32.bytes = 0 := by
      have h536_m2 : ((row : ℤ) * paramInt L 536 .w64) % 2 = 0 := by rw [Int.mul_emod, show paramInt L 536 .w64 % 2 = 0 by omega, mul_zero]; rfl
      have h544_m2 : ((h : ℤ) * paramInt L 544 .w64) % 2 = 0 := by rw [Int.mul_emod, show paramInt L 544 .w64 % 2 = 0 by omega, mul_zero]; rfl
      have htot4 : (paramInt L 472 .w64 + 2 * (bat + (row : ℤ) * paramInt L 536 .w64 + (h : ℤ) * paramInt L 544 .w64 + (col : ℤ))) % 4 = 0 := by omega
      simp only [Width.bytes]; omega
    have hnext : (paramInt L 472 .w64 + 2 * (bat + (row : ℤ) * paramInt L 536 .w64 + (h : ℤ) * paramInt L 544 .w64 + ((col + 1 : ℕ) : ℤ))).toNat =
        (paramInt L 472 .w64 + 2 * (bat + (row : ℤ) * paramInt L 536 .w64 + (h : ℤ) * paramInt L 544 .w64 + (col : ℤ))).toNat + Width.w16.bytes := by
      simp only [Width.bytes]; push_cast; omega
    rw [hnext] at h1
    exact MemRead.load_double_of_halves hcells (show Width.w16.double? = some .w32 from rfl) haddr_m4 h0.2.2 h1.2.2
  exact ⟨hcl, hcl_in_eq, hgy_eq, hgz_eq, by omega, by omega, hcx_lim, hgx_eq,
    p224.1, p180.1, p192.1, p196.1, p464.1, p112.1, p128.1, p136.1, p144.1, p472.1, p528.1, p536.1, p544.1,
    p112_b, p472_b,
    h_d_eq, hD_b, h_unpad_eq, hlq_b, p224_b, h_seq_all, hpdrop, ho_load, hdo_load⟩

/-! ## 3. Reflective 64-Bit Linear Address Decomposer (`addrDecompLeaves`) -/

private def lookupAtom (atoms : List (SymTerm × Nat)) (x : SymTerm) : Option Nat :=
  match atoms.find? (fun p => symEq p.1 x) with
  | some (_, k) => some k
  | none => none

private def atomToTuple : Nat → Option (Nat × Nat × Nat × Nat × Nat × List SymTerm)
  | 0 => some (1, 0, 0, 0, 0, [])
  | 1 => some (0, 1, 0, 0, 0, [])
  | 2 => some (0, 0, 1, 0, 0, [])
  | 3 => some (0, 0, 0, 1, 0, [])
  | 4 => some (0, 0, 0, 0, 1, [])
  | _ => none

private def addrDecompLeaves (atoms : List (SymTerm × Nat)) :
    SymTerm → Option (Nat × Nat × Nat × Nat × Nat × List SymTerm)
  | .app2 (.ibin .add { basic := bas, width := .w64 }) a b =>
    match lookupAtom atoms (.app2 (.ibin .add { basic := bas, width := .w64 }) a b) with
    | some k => atomToTuple k
    | none =>
      match addrDecompLeaves atoms a, addrDecompLeaves atoms b with
      | some (a0, a1, a2, a3, a4, la), some (b0, b1, b2, b3, b4, lb) =>
        some (a0 + b0, a1 + b1, a2 + b2, a3 + b3, a4 + b4, la ++ lb)
      | _, _ => none
  | x =>
    match lookupAtom atoms x with
    | some k => atomToTuple k
    | none => some (0, 0, 0, 0, 0, [x])

private def evalPureLeavesAt (t0 : Nat) : List SymTerm → Option ℤ
  | [] => some 0
  | x :: xs =>
    match evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none) x with
    | some z =>
      match evalPureLeavesAt t0 xs with
      | some rest => if 0 ≤ z && z < 2 ^ 64 then some (z + rest) else none
      | none => none
    | none => none

private def checkAddrCol (atoms : List (SymTerm × Nat)) (col : Nat) (x : SymTerm) : Bool :=
  match addrDecompLeaves atoms x with
  | some (1, 1, 1, 1, 1, leaves) =>
    (List.range 32).all fun w => evalPureLeavesAt (8 * w) leaves == some ((2 * col : Nat) : ℤ)
  | _ => false

private theorem exactVal_of_lookupAtom {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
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

private theorem exactVal_of_addrDecompLeaves {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {atoms : List (SymTerm × Nat)} {t0 : Nat} {v : Nat → ℤ}
    (htid : env .tid = some (.int t0))
    (hatoms : ∀ p ∈ atoms, exactVal env M₀ p.1 = some (.int (v p.2 % 2 ^ 64))) :
    ∀ {x : SymTerm} {c0 c1 c2 c3 c4 : Nat} {leaves : List SymTerm} {ac : ℤ},
      addrDecompLeaves atoms x = some (c0, c1, c2, c3, c4, leaves) →
      evalPureLeavesAt t0 leaves = some ac →
      exactVal env M₀ x = some (.int (((c0 : ℤ) * v 0 + (c1 : ℤ) * v 1 + (c2 : ℤ) * v 2 +
        (c3 : ℤ) * v 3 + (c4 : ℤ) * v 4 + ac) % 2 ^ 64)) := by
  have hlu_case : ∀ {x : SymTerm} {k c0 c1 c2 c3 c4 : Nat} {leaves : List SymTerm} {ac : ℤ},
      lookupAtom atoms x = some k →
      atomToTuple k = some (c0, c1, c2, c3, c4, leaves) →
      evalPureLeavesAt t0 leaves = some ac →
      exactVal env M₀ x = some (.int (((c0 : ℤ) * v 0 + (c1 : ℤ) * v 1 + (c2 : ℤ) * v 2 +
        (c3 : ℤ) * v 3 + (c4 : ℤ) * v 4 + ac) % 2 ^ 64)) := by
    intro x k c0 c1 c2 c3 c4 leaves ac hlu hm hev
    have hv := exactVal_of_lookupAtom hatoms hlu
    rcases k with _ | _ | _ | _ | _ | k <;> simp only [atomToTuple, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hm
    · rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; simp [evalPureLeavesAt] at hev; subst hev; simpa using hv
    · rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; simp [evalPureLeavesAt] at hev; subst hev; simpa using hv
    · rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; simp [evalPureLeavesAt] at hev; subst hev; simpa using hv
    · rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; simp [evalPureLeavesAt] at hev; subst hev; simpa using hv
    · rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; simp [evalPureLeavesAt] at hev; subst hev; simpa using hv
  have hleaf_case : ∀ {x : SymTerm} {c0 c1 c2 c3 c4 : Nat} {leaves : List SymTerm} {ac : ℤ},
      some (0, 0, 0, 0, 0, [x]) = some (c0, c1, c2, c3, c4, leaves) →
      evalPureLeavesAt t0 leaves = some ac →
      exactVal env M₀ x = some (.int (((c0 : ℤ) * v 0 + (c1 : ℤ) * v 1 + (c2 : ℤ) * v 2 +
        (c3 : ℤ) * v 3 + (c4 : ℤ) * v 4 + ac) % 2 ^ 64)) := by
    intro x c0 c1 c2 c3 c4 leaves ac hm hev
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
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
    intro c0 c1 c2 c3 c4 leaves ac hdec hev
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
          rcases ra with ⟨a0, a1, a2, a3, a4, la⟩
          cases hb : addrDecompLeaves atoms b with
          | none => rw [ha, hb] at hdec; simp at hdec
          | some rb =>
            rcases rb with ⟨b0, b1, b2, b3, b4, lb⟩
            simp only [ha, hb, Option.some.injEq, Prod.mk.injEq] at hdec
            rcases hdec with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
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
    intro c0 c1 c2 c3 c4 leaves ac hdec hev
    dsimp only [addrDecompLeaves] at hdec
    cases hlu : lookupAtom atoms _ with
    | some k => rw [hlu] at hdec; exact hlu_case hlu hdec hev
    | none => rw [hlu] at hdec; exact hleaf_case hdec hev

private theorem exactVal_of_checkAddrCol {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {atoms : List (SymTerm × Nat)} {t col : Nat} {v : Nat → ℤ} {x : SymTerm}
    (htid : env .tid = some (.int t)) (ht : t < 256) (ht_mod : t % 8 = 0)
    (hatoms : ∀ p ∈ atoms, exactVal env M₀ p.1 = some (.int (v p.2 % 2 ^ 64)))
    (hchk : checkAddrCol atoms col x = true) :
    exactVal env M₀ x = some (.int ((v 0 + v 1 + v 2 + v 3 + v 4 + 2 * (col : ℤ)) % 2 ^ 64)) := by
  unfold checkAddrCol at hchk
  cases hdec : addrDecompLeaves atoms x with
  | none => rw [hdec] at hchk; simp at hchk
  | some r =>
    rcases r with ⟨c0, c1, c2, c3, c4, leaves⟩
    rw [hdec] at hchk
    rcases c0 with _ | _ | c0; · simp at hchk
    swap; · simp at hchk
    rcases c1 with _ | _ | c1; · simp at hchk
    swap; · simp at hchk
    rcases c2 with _ | _ | c2; · simp at hchk
    swap; · simp at hchk
    rcases c3 with _ | _ | c3; · simp at hchk
    swap; · simp at hchk
    rcases c4 with _ | _ | c4; · simp at hchk
    swap; · simp at hchk
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
    have hw := hchk (t / 8) (by omega)
    rw [show 8 * (t / 8) = t by omega] at hw
    have hex := exactVal_of_addrDecompLeaves htid hatoms hdec hw
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hex

/-! ## 4. Exact `t_0..t_7`, Row-Diff Terms, Write Guard, Write Indices, & Address Atoms -/

private theorem eval_core_terms {cuts : CutVal} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : (memSpec (𝕜 := 𝕜)).In sz} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (cf : CoreFacts L M₀ sz i)
    (hbase : ∀ v : Var, v ≠ .iter 0 → isCallTableVar v = false → isThreadLocalSreg v = false →
      env v = cutIterEnv cuts L cid t none 0 v)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) :
    let b : Fin sz.B := ⟨cid.y, hcy⟩
    exactVal env M₀ t_7 = some (.int ((64 * cid.x : Nat) : ℤ)) ∧
    exactVal env M₀ t_6 = some (.int (sz.seqlen_q b : ℤ)) ∧
    exactVal env M₀ t_24 = some (.int (((sz.seqlen_q b : ℤ) - (64 * cid.x : ℤ)) % 2 ^ 32)) ∧
    exactVal env M₀ t_86 = some (.int (((sz.seqlen_q b : ℤ) - (64 * cid.x : ℤ)) % 2 ^ 32)) ∧
    exactVal env M₀ t_3 = some (.int (if paramInt L 224 .w64 = 0 then 1 else 0)) ∧
    exactVal env M₀ t_39 = some (.int (if paramInt L 224 .w64 = 0 then 0 else 1)) ∧
  (paramInt L 224 .w64 ≠ 0 → ∃ cu0 : ℤ,
      MemRead.load M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some (.int cu0) ∧
      0 ≤ cu0 ∧ cu0 < 2 ^ 31 ∧
      exactVal env M₀ t_4 = some (.int cu0) ∧
      exactVal env M₀ t_5 = some (.int cu0) ∧
      exactVal env M₀ t_37 = some (.int cu0) ∧
      exactVal env M₀ t_38 = some (.int cu0)) := by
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
  have ht7 : exactVal env M₀ t_7 = some (.int ((64 * cid.x : Nat) : ℤ)) := by
    unfold t_7
    have h := exactVal_shl32_lit (bas := .b) 6 (by decide) hcx_v (by positivity) (by omega)
    simpa only [Nat.cast_ofNat, show (cid.x : ℤ) * 2 ^ 6 = ((64 * cid.x : Nat) : ℤ) by push_cast; ring] using h
  have ht7s : exactVal env M₀ (.app2 (.shl { basic := .s, width := .w32 }) (.var (.sreg .ctaidX)) (.const 6)) =
      some (.int ((64 * cid.x : Nat) : ℤ)) := by
    have h := exactVal_shl32_lit (bas := .s) 6 (by decide) hcx_v (by positivity) (by omega)
    simpa only [Nat.cast_ofNat, show (cid.x : ℤ) * 2 ^ 6 = ((64 * cid.x : Nat) : ℤ) by push_cast; ring] using h
  have ht0 : exactVal env M₀ t_0 = some (.int (if paramInt L 224 .w64 ≠ 0 then 1 else 0)) := by
    unfold t_0; exact exactVal_setp_s64_ne_zero hp224_v cf.hp224_b.1 cf.hp224_b.2
  have ht3 : exactVal env M₀ t_3 = some (.int (if paramInt L 224 .w64 = 0 then 1 else 0)) := by
    unfold t_3; exact exactVal_setp_s64_zero hp224_v cf.hp224_b.1 cf.hp224_b.2
  by_cases hcu : paramInt L 224 .w64 = 0
  · simp only [hcu, ne_eq, not_true_eq_false, ↓reduceIte] at ht0 ht3 ⊢
    have ht6 : exactVal env M₀ t_6 = some (.int (sz.seqlen_q b : ℤ)) := by
      unfold t_6; rw [exactVal_selp_false ht0 (by decide), hp180_v, (cf.h_seqq b).1 hcu]
    have hseq_lt : (sz.seqlen_q b : ℤ) < 2 ^ 31 := by rw [(cf.h_seqq b).1 hcu]; exact cf.hlq.2
    have hdiff1 : exactVal env M₀ t_24 = some (.int (((sz.seqlen_q b : ℤ) - (64 * cid.x : ℤ)) % 2 ^ 32)) := by
      unfold t_24
      have h := exactVal_sub32_mod ht6 ht7 (Nat.cast_nonneg _) hseq_lt (Nat.cast_nonneg _) (by omega)
      simpa [Nat.cast_mul, Nat.cast_ofNat] using h
    have hdiff2 : exactVal env M₀ t_86 = some (.int (((sz.seqlen_q b : ℤ) - (64 * cid.x : ℤ)) % 2 ^ 32)) := by
      unfold t_86
      have hs1 : exactVal env M₀ (.app3 .selp t_0 (.app2 (.ibin .add { basic := .s, width := .w32 }) (.app1 (.initCell .w32) (.app2 (.ibin .add { basic := .b, width := .w64 }) (.app2 (.ibin .add { basic := .b, width := .w64 }) t_1 (.var (.param 224 .w64))) (.const 4))) (.app3 .selp t_3 (.const 1) (.const 0))) (.var (.param 180 .w32))) = some (.int (sz.seqlen_q b : ℤ)) := by
        rw [exactVal_selp_false ht0 (by decide), hp180_v, (cf.h_seqq b).1 hcu]
      have hsub1 := exactVal_sub32_mod hs1 ht7s (Nat.cast_nonneg _) hseq_lt (Nat.cast_nonneg _) (by omega)
      have hs2 : exactVal env M₀ (.app3 .selp t_0 (.app3 .selp t_3 (.const 0) t_37) (.const 0)) = some (.int 0) := by
        rw [exactVal_selp_false ht0 (by decide)]; rfl
      refine exactVal_app2_int rfl hsub1 hs2 ?_
      dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [↓reduceIte, Width.bits]
      have hts0 : toSigned .w32 0 = 0 := rfl
      rw [hts0, sub_zero]
      have hts_mod : ∀ z : ℤ, toSigned .w32 (z % 2 ^ 32) % 2 ^ 32 = z % 2 ^ 32 := fun z => by
        unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]
        by_cases h : 2147483648 ≤ z % 4294967296
        · simp only [h, ↓reduceIte]
          rw [show z % 4294967296 - 4294967296 = z % 4294967296 + (-1) * 4294967296 by ring, Int.add_mul_emod_self_right, Int.emod_emod]
        · simp only [h, ↓reduceIte]; exact Int.emod_emod ..
      congr 1; rw [hts_mod]; push_cast; rfl
    have hcu_sel : exactVal env M₀ t_38 = some (.int 4294967295) := by
      unfold t_38; rw [exactVal_selp_true ht3]; rfl
    have hcu_ne : exactVal env M₀ t_39 = some (.int 0) := by
      unfold t_39; exact exactVal_app2_int rfl hcu_sel (exactVal_const _ _ _) (by decide)
    exact ⟨ht7, ht6, hdiff1, hdiff2, ht3, hcu_ne, False.elim⟩
  · simp only [hcu, ne_eq, not_false_eq_true, ↓reduceIte] at ht0 ht3 ⊢
    obtain ⟨cu0, cu1, hl0, hl1, hcu0_0, hcu01, hcu1_lt, hdiff, hseq_le, hbound⟩ := (cf.h_seqq b).2 hcu
    have hb_eq : (b : ℤ) = (cid.y : ℤ) := rfl
    rw [hb_eq] at hl0 hl1 hbound
    have hp224_0 := cf.hp224_b.1
    have ht1 : exactVal env M₀ t_1 = some (.int ((cid.y : ℤ) * 4)) :=
      exactVal_mulWide_u32 hcy_v (exactVal_const env M₀ 4) (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    have ht2 : exactVal env M₀ t_2 = some (.int (paramInt L 224 .w64 + (cid.y : ℤ) * 4)) := by
      unfold t_2
      have h := exactVal_add_w64_mod (bas := .s) hp224_v ht1
      rwa [Int.emod_eq_of_lt (by omega) (by omega)] at h
    have ht2_alt : exactVal env M₀ (.app2 (.ibin .add { basic := .s, width := .w64 }) t_1 (.var (.param 224 .w64))) =
        some (.int (paramInt L 224 .w64 + (cid.y : ℤ) * 4)) := by
      have h := exactVal_add_w64_mod (bas := .s) ht1 hp224_v
      rw [add_comm] at h; rwa [Int.emod_eq_of_lt (by omega) (by omega)] at h
    have ht4 : exactVal env M₀ t_4 = some (.int cu0) := by
      unfold t_4; rw [exactVal_initCell ht2 (by omega)]; exact hl0
    have hcu_raw : exactVal env M₀ t_37 = some (.int cu0) := by
      unfold t_37; rw [exactVal_initCell ht2_alt (by omega)]; exact hl0
    have ht5 : exactVal env M₀ t_5 = some (.int cu0) := by
      unfold t_5; rw [exactVal_selp_false ht3 (by decide)]; exact ht4
    have hcu_sel : exactVal env M₀ t_38 = some (.int cu0) := by
      unfold t_38; rw [exactVal_selp_false ht3 (by decide)]; exact hcu_raw
    have ht2_p4 : exactVal env M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_2 (.const 4)) =
        some (.int (paramInt L 224 .w64 + ((cid.y : ℤ) + 1) * 4)) := by
      have h := exactVal_add_w64_mod (bas := .b) ht2 (exactVal_const env M₀ 4)
      rw [show paramInt L 224 .w64 + (cid.y : ℤ) * 4 + 4 = paramInt L 224 .w64 + ((cid.y : ℤ) + 1) * 4 by ring,
          Int.emod_eq_of_lt (by omega) (by omega)] at h
      exact h
    have ht2_alt_p4 : exactVal env M₀ (.app2 (.ibin .add { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .b, width := .w64 }) t_1 (.var (.param 224 .w64))) (.const 4)) =
        some (.int (paramInt L 224 .w64 + ((cid.y : ℤ) + 1) * 4)) := by
      have ha := exactVal_add_w64_mod (bas := .b) ht1 hp224_v
      rw [add_comm, Int.emod_eq_of_lt (by omega) (by omega)] at ha
      have h := exactVal_add_w64_mod (bas := .b) ha (exactVal_const env M₀ 4)
      rw [show paramInt L 224 .w64 + (cid.y : ℤ) * 4 + 4 = paramInt L 224 .w64 + ((cid.y : ℤ) + 1) * 4 by ring,
          Int.emod_eq_of_lt (by omega) (by omega)] at h
      exact h
    have hload_cu1 : exactVal env M₀ (.app1 (.initCell .w32) (.app2 (.ibin .add { basic := .b, width := .w64 }) t_2 (.const 4))) =
        some (.int cu1) := by
      rw [exactVal_initCell ht2_p4 (by omega)]; exact hl1
    have hload_cu1_alt : exactVal env M₀ (.app1 (.initCell .w32) (.app2 (.ibin .add { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .b, width := .w64 }) t_1 (.var (.param 224 .w64))) (.const 4))) =
        some (.int cu1) := by
      rw [exactVal_initCell ht2_alt_p4 (by omega)]; exact hl1
    have ht6 : exactVal env M₀ t_6 = some (.int (sz.seqlen_q b : ℤ)) := by
      unfold t_6; rw [exactVal_selp_true ht0]
      have h := exactVal_sub32_mod hload_cu1 ht5 (by omega) hcu1_lt hcu0_0 (by omega)
      rwa [hdiff, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at h
    have hseq_lt : (sz.seqlen_q b : ℤ) < 2 ^ 31 := by omega
    have hdiff1 : exactVal env M₀ t_24 = some (.int (((sz.seqlen_q b : ℤ) - (64 * cid.x : ℤ)) % 2 ^ 32)) := by
      unfold t_24
      have h := exactVal_sub32_mod ht6 ht7 (Nat.cast_nonneg _) hseq_lt (Nat.cast_nonneg _) (by omega)
      simpa [Nat.cast_mul, Nat.cast_ofNat] using h
    have hdiff2 : exactVal env M₀ t_86 = some (.int (((sz.seqlen_q b : ℤ) - (64 * cid.x : ℤ)) % 2 ^ 32)) := by
      unfold t_86
      have hs0 : exactVal env M₀ (.app3 .selp t_3 (.const 1) (.const 0)) = some (.int 0) := by
        rw [exactVal_selp_false ht3 (by decide)]; rfl
      have ha_cu1 : exactVal env M₀ (.app2 (.ibin .add { basic := .s, width := .w32 }) (.app1 (.initCell .w32) (.app2 (.ibin .add { basic := .b, width := .w64 }) (.app2 (.ibin .add { basic := .b, width := .w64 }) t_1 (.var (.param 224 .w64))) (.const 4))) (.app3 .selp t_3 (.const 1) (.const 0))) = some (.int cu1) := by
        refine exactVal_app2_int rfl hload_cu1_alt hs0 ?_
        dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [↓reduceIte, Width.bits]
        rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega), toSigned_of_lt (w := .w32) (by decide)]
        congr 1; rw [add_zero, Int.emod_eq_of_lt (by omega) (by omega)]
      have hs1 : exactVal env M₀ (.app3 .selp t_0 (.app2 (.ibin .add { basic := .s, width := .w32 }) (.app1 (.initCell .w32) (.app2 (.ibin .add { basic := .b, width := .w64 }) (.app2 (.ibin .add { basic := .b, width := .w64 }) t_1 (.var (.param 224 .w64))) (.const 4))) (.app3 .selp t_3 (.const 1) (.const 0))) (.var (.param 180 .w32))) = some (.int cu1) := by
        rw [exactVal_selp_true ht0]; exact ha_cu1
      have hsub1 := exactVal_sub32_mod hs1 ht7s (by omega) hcu1_lt (Nat.cast_nonneg _) (by omega)
      have hs2_in : exactVal env M₀ (.app3 .selp t_3 (.const 0) t_37) = some (.int cu0) := by
        rw [exactVal_selp_false ht3 (by decide)]; exact hcu_raw
      have hs2 : exactVal env M₀ (.app3 .selp t_0 (.app3 .selp t_3 (.const 0) t_37) (.const 0)) = some (.int cu0) := by
        rw [exactVal_selp_true ht0]; exact hs2_in
      refine exactVal_app2_int rfl hsub1 hs2 ?_
      dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [↓reduceIte, Width.bits]
      have hts_mod : ∀ z : ℤ, toSigned .w32 (z % 2 ^ 32) % 2 ^ 32 = z % 2 ^ 32 := fun z => by
        unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]
        by_cases h : 2147483648 ≤ z % 4294967296
        · simp only [h, ↓reduceIte]
          rw [show z % 4294967296 - 4294967296 = z % 4294967296 + (-1) * 4294967296 by ring, Int.add_mul_emod_self_right, Int.emod_emod]
        · simp only [h, ↓reduceIte]; exact Int.emod_emod ..
      rw [toSigned_of_lt (w := .w32) (x := cu0) (by simp [Width.bits]; omega)]
      congr 1
      rw [Int.sub_emod, hts_mod, ← Int.sub_emod]
      congr 1; push_cast; omega
    have hcu_ne : exactVal env M₀ t_39 = some (.int 1) := by
      unfold t_39
      refine exactVal_app2_int rfl hcu_sel (exactVal_const _ _ _) ?_
      dsimp only [Fn2.eval, Cmp.eval, ITy.read]; simp only [↓reduceIte]
      rw [toSigned_of_lt (w := .w32) (x := cu0) (by simp [Width.bits]; omega)]
      have hne : cu0 ≠ toSigned .w32 4294967295 := by unfold toSigned; simp [Width.bits]; omega
      simp [hne]
    exact ⟨ht7, ht6, hdiff1, hdiff2, ht3, hcu_ne, fun _ => ⟨cu0, hl0, hcu0_0, hcu1_lt.trans_le' hcu01, ht4, ht5, hcu_raw, hcu_sel⟩⟩

private theorem write_guard_facts {cuts : CutVal} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : (memSpec (𝕜 := 𝕜)).In sz} {cid : Dim3} {t : Nat}
    (cf : CoreFacts L M₀ sz i)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    (hguard : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ t_9) :
    64 * cid.x < sz.seqlen_q ⟨cid.y, hcy⟩ ∧ t % 8 = 0 := by
  set envW := cutIterEnv cuts L cid t none 0
  set b : Fin sz.B := ⟨cid.y, hcy⟩
  have hg_ex : exactVal envW M₀ t_9 = some (.int 1) := by
    rw [exactVal, readExp_of_noMathOps rfl]; exact hguard
  have hcore := eval_core_terms (cuts := cuts) (t := t) (env := envW) cf (fun _ _ _ _ => rfl) hcx hcy hcz
  have hseq_lt : (sz.seqlen_q b : ℤ) < 2 ^ 31 := by
    by_cases hcu : paramInt L 224 .w64 = 0
    · rw [(cf.h_seqq b).1 hcu]; exact cf.hlq.2
    · obtain ⟨_, _, _, _, _, _, _, _, hle, _⟩ := (cf.h_seqq b).2 hcu; omega
  have hcx_lt : ((64 * cid.x : Nat) : ℤ) < 2 ^ 31 := by have := cf.hgx; have := cf.hlq; omega
  have hle := exactVal_setp_s32 (c := .le) hcore.2.1 hcore.1 (Nat.cast_nonneg _) hseq_lt (Nat.cast_nonneg _) hcx_lt
  have hp1 : exactVal envW M₀ (.app1 .pnot (.app2 (.setp .le { basic := .s, width := .w32 }) t_6 t_7)) =
      some (.int (if ¬ ((sz.seqlen_q b : ℤ) ≤ ((64 * cid.x : Nat) : ℤ)) then 1 else 0)) := by
    have h := exactVal_pnot hle (by split_ifs <;> simp)
    simpa [Cmp.eval] using h
  have htid_v : exactVal envW M₀ (.var .tid) = some (.int t) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hand7 := exactVal_and_b32_c (m := 7) htid_v (by omega) (by decide)
  have hne0 := exactVal_setp_s32 (c := .ne) hand7 (exactVal_const envW M₀ 0)
    (Nat.cast_nonneg _) (by have := Nat.and_le_right (n := t) (m := 7); omega) (by decide) (by decide)
  have hp2 : exactVal envW M₀ (.app1 .pnot (.app2 (.setp .ne { basic := .s, width := .w32 })
      (.app2 (.ibin .and { basic := .b, width := .w32 }) (.var .tid) (.const 7)) (.const 0))) =
      some (.int (if ¬ (((t &&& 7 : Nat) : ℤ) ≠ 0) then 1 else 0)) := by
    have h := exactVal_pnot hne0 (by split_ifs <;> simp)
    simpa [Cmp.eval] using h
  have hg_ev : exactVal envW M₀ t_9 =
      some (.int (if (if ¬ ((sz.seqlen_q b : ℤ) ≤ ((64 * cid.x : Nat) : ℤ)) then (1 : ℤ) else 0) = 1 ∧
                     (if ¬ (((t &&& 7 : Nat) : ℤ) ≠ 0) then (1 : ℤ) else 0) = 1 then 1 else 0)) := by
    unfold t_9 t_8
    exact exactVal_pbin_and hp1 hp2
  rw [hg_ev] at hg_ex
  injection hg_ex with hv
  injection hv with hzi
  by_cases h1 : ¬ ((sz.seqlen_q b : ℤ) ≤ ((64 * cid.x : Nat) : ℤ))
  · by_cases h2 : ¬ (((t &&& 7 : Nat) : ℤ) ≠ 0)
    · have ht_and0 : t &&& 7 = 0 := by omega
      have ht_m8 : t % 8 = 0 := by
        have h := Nat.and_two_pow_sub_one_eq_mod t 3
        simp only [show 2 ^ 3 - 1 = 7 from rfl, show 2 ^ 3 = 8 from rfl] at h
        rw [← h]; exact ht_and0
      exact ⟨by omega, ht_m8⟩
    · simp [h1, h2] at hzi; omega
  · simp [h1] at hzi; omega

private theorem write_indices_at {cuts : CutVal} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : (memSpec (𝕜 := 𝕜)).In sz} {cid : Dim3} {t j : Nat}
    (cf : CoreFacts L M₀ sz i)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256) (hj : j < 2) :
    ((summary.writes[j]'(by simp [summary]; omega)).elem.indices.mapM
      (evalInt (cutIterEnv cuts L cid t none 0) M₀)) =
      some [(cid.y : ℤ), (cid.z : ℤ), ((64 * cid.x + 32 * j + t / 8 : Nat) : ℤ)] := by
  set envW := cutIterEnv cuts L cid t none 0
  have hB_lt := cf.hB_lt; have hH_lt := cf.hH_lt
  have hcx_le : (64 * cid.x : ℤ) < 2 ^ 31 := by have := cf.hgx; have := cf.hlq; omega
  have hcore := eval_core_terms (cuts := cuts) (t := t) (env := envW) cf (fun _ _ _ _ => rfl) hcx hcy hcz
  have htid_v : exactVal envW M₀ (.var .tid) = some (.int t) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcx_v : exactVal envW M₀ (.var (.sreg .ctaidX)) = some (.int cid.x) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcy_v : exactVal envW M₀ (.var (.sreg .ctaidY)) = some (.int cid.y) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcz_v : exactVal envW M₀ (.var (.sreg .ctaidZ)) = some (.int cid.z) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hp464_v : exactVal envW M₀ (.var (.param 464 .w8)) = some (.int (paramInt L 464 .w8)) := by
    rw [exactVal_var]; simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_464]
  have hunpad_b : 0 ≤ paramInt L 464 .w8 ∧ paramInt L 464 .w8 < 2 ^ 64 := by
    rw [cf.hunpad]; split_ifs <;> omega
  have h_unpad : exactVal envW M₀ t_10 = some (.int (if paramInt L 224 .w64 = 0 then 1 else 0)) := by
    unfold t_10
    have h := exactVal_setp_s64_zero hp464_v hunpad_b.1 hunpad_b.2
    rw [cf.hunpad] at h
    by_cases hcu : paramInt L 224 .w64 = 0 <;> simp [hcu] at h ⊢ <;> exact h
  have h_cy64 : exactVal envW M₀ t_11 = some (.int cid.y) := by
    unfold t_11; exact exactVal_cvt_w32_to_w64 (Nat.cast_nonneg _) (by omega) hcy_v
  have h_bidx : exactVal envW M₀ t_12 = some (.int cid.y) := by
    unfold t_12
    by_cases hcu : paramInt L 224 .w64 = 0
    · simp only [hcu, ↓reduceIte] at h_unpad; rw [exactVal_selp_true h_unpad]; exact h_cy64
    · simp only [hcu, ↓reduceIte] at h_unpad; rw [exactVal_selp_false h_unpad (by decide)]; exact hcy_v
  have h_hidx : exactVal envW M₀ t_13 = some (.int cid.z) := by
    unfold t_13; exact exactVal_cvt_w32_to_w64 (Nat.cast_nonneg _) (by omega) hcz_v
  have h_cx64 : exactVal envW M₀ t_14 = some (.int ((64 * cid.x : Nat) : ℤ)) := by
    unfold t_14
    have hcx64 := exactVal_cvt_w32_to_w64 (s1 := true) (s2 := false) (Nat.cast_nonneg _) (by omega) hcx_v
    have hm := exactVal_mulLo_s64_mod hcx64 (exactVal_const envW M₀ 64)
    rw [show ((cid.x : ℤ) * 64) % 2 ^ 64 = ((64 * cid.x : Nat) : ℤ) by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; ring] at hm
    exact hm
  have h_tdiv8 : exactVal envW M₀ t_15 = some (.int ((t / 8 : Nat) : ℤ)) := by
    unfold t_15
    have h := exactVal_shr_u32_c 3 htid_v (by omega) (by decide)
    simpa [Nat.shiftRight_eq_div_pow] using h
  have h_tdiv8_64 : exactVal envW M₀ t_16 = some (.int ((t / 8 : Nat) : ℤ)) := by
    unfold t_16; exact exactVal_cvt_w32_to_w64 (Nat.cast_nonneg _) (by omega) h_tdiv8
  have h_eval_idx2 : ∀ (isW1 : Bool) (idx2 : SymTerm),
      idx2 = (if !isW1 then
        .app3 .selp t_10
          (.app2 (.ibin .add { basic := .s, width := .w64 }) t_14 t_16)
          (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.app2 (.ibin .add { basic := .s, width := .w64 })
            (.app2 (.ibin .add { basic := .s, width := .w64 })
              (.app2 (.ibin .add { basic := .s, width := .w64 })
                  (.app2 (.ibin .add { basic := .s, width := .w64 }) t_17 t_14)
                  t_18) t_22) t_23) t_16)
      else
        .app3 .selp t_10
          (.app2 (.ibin .add { basic := .s, width := .w64 })
            (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const 32) t_14) t_16)
          (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.app2 (.ibin .add { basic := .s, width := .w64 })
            (.app2 (.ibin .add { basic := .s, width := .w64 })
              (.app2 (.ibin .add { basic := .s, width := .w64 })
                (.app2 (.ibin .add { basic := .s, width := .w64 })
                    (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const 32) t_17) t_14)
                  t_18) t_22) t_23) t_16)) →
      exactVal envW M₀ idx2 = some (.int ((64 * cid.x + (if isW1 then 32 else 0) + t / 8 : Nat) : ℤ)) := by
    intro isW1 idx2 hidx2
    subst hidx2
    by_cases hcu : paramInt L 224 .w64 = 0
    · simp only [hcu, ↓reduceIte] at h_unpad
      cases isW1
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
        rw [exactVal_selp_true h_unpad]
        have h := exactVal_add_w64_mod (bas := .s) h_cx64 h_tdiv8_64
        rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
        simpa [Nat.cast_add] using h
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [exactVal_selp_true h_unpad]
        have h1 := exactVal_add_w64_mod (bas := .s) (exactVal_const envW M₀ 32) h_cx64
        have h2 := exactVal_add_w64_mod (bas := .s) h1 h_tdiv8_64
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod] at h2
        rw [show (32 + ((64 * cid.x : Nat) : ℤ) + ((t / 8 : Nat) : ℤ)) % 2 ^ 64 = ((64 * cid.x + 32 + t / 8 : Nat) : ℤ) by
          rw [Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; omega] at h2
        exact h2
    · simp only [hcu, ↓reduceIte] at h_unpad
      have ht3_0 := hcore.2.2.2.2.1; simp only [hcu, ↓reduceIte] at ht3_0
      obtain ⟨cu0, _, hcu0_0, hcu0_lt, ht4, ht5, _, _⟩ := hcore.2.2.2.2.2.2 hcu
      have hm128 : exactVal envW M₀ t_17 = some (.int (((cid.y : ℤ) * (-128)) % 2 ^ 64)) := by
        unfold t_17; exact exactVal_mulLo_s64_mod hcy_v (exactVal_const envW M₀ (-128))
      have hp128 : exactVal envW M₀ t_23 = some (.int (((cid.y : ℤ) * 128) % 2 ^ 64)) := by
        unfold t_23; exact exactVal_mulLo_s64_mod h_cy64 (exactVal_const envW M₀ 128)
      have hpad1 : exactVal envW M₀ t_18 = some (.int cu0) := by
        unfold t_18
        have hcmp : exactVal envW M₀ (.app2 (.setp .eq { basic := .s, width := .w32 }) t_5 (.const 4294967295)) = some (.int 0) := by
          refine exactVal_app2_int rfl ht5 (exactVal_const _ _ _) ?_
          dsimp only [Fn2.eval, Cmp.eval, ITy.read]; simp only [↓reduceIte]
          rw [toSigned_of_lt (w := .w32) (x := cu0) (by simp [Width.bits]; omega)]
          have hne : cu0 ≠ toSigned .w32 4294967295 := by unfold toSigned; simp [Width.bits]; omega
          simp [hne]
        have hsel : exactVal envW M₀ (.app3 .selp (.app2 (.setp .eq { basic := .s, width := .w32 }) t_5 (.const 4294967295))
            (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 196 .w32)) (.var (.sreg .ctaidY))) t_5) = some (.int cu0) := by
          rw [exactVal_selp_false hcmp (by decide)]; exact ht5
        exact exactVal_cvt_w32_to_w64 hcu0_0 hcu0_lt hsel
      have hpad2 : exactVal envW M₀ t_22 = some (.int ((cu0 * (-1)) % 2 ^ 64)) := by
        unfold t_22 t_19 t_20
        have hpnot : exactVal envW M₀ (.app1 .pnot t_3) = some (.int 1) := by
          have h := exactVal_pnot ht3_0 (Or.inl rfl); simpa using h
        have hcu0_64 := exactVal_cvt_w32_to_w64 (s1 := true) (s2 := false) hcu0_0 hcu0_lt ht4
        have hsel : exactVal envW M₀ (.app3 .selp (.app1 .pnot t_3) (.app1 (.cvt true .w32 false .w64 .w64) t_4)
            (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.sreg .ctaidY)) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.param 196 .w32))))) = some (.int cu0) := by
          rw [exactVal_selp_true hpnot]; exact hcu0_64
        exact exactVal_mulLo_s64_mod hsel (exactVal_const envW M₀ (-1))
      cases isW1
      · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
        rw [exactVal_selp_false h_unpad (by decide)]
        have s1 := exactVal_add_w64_mod (bas := .s) hm128 h_cx64
        have s2 := exactVal_add_w64_mod (bas := .s) s1 hpad1
        have s3 := exactVal_add_w64_mod (bas := .s) s2 hpad2
        have s4 := exactVal_add_w64_mod (bas := .s) s3 hp128
        have s5 := exactVal_add_w64_mod (bas := .s) s4 h_tdiv8_64
        rw [s5]; congr 2
        have hmod : (((((((cid.y : ℤ) * (-128)) % 2 ^ 64 + ((64 * cid.x : Nat) : ℤ)) % 2 ^ 64 + cu0) % 2 ^ 64 + (cu0 * (-1)) % 2 ^ 64) % 2 ^ 64 + ((cid.y : ℤ) * 128) % 2 ^ 64) % 2 ^ 64 + ((t / 8 : Nat) : ℤ)) % 2 ^ 64 =
            (((64 * cid.x : Nat) : ℤ) + ((t / 8 : Nat) : ℤ)) % 2 ^ 64 := by
          have ha : ∀ a b : ℤ, (a % 2 ^ 64 + b) % 2 ^ 64 = (a + b) % 2 ^ 64 := fun a b => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
          have hb : ∀ a b : ℤ, (a + b % 2 ^ 64) % 2 ^ 64 = (a + b) % 2 ^ 64 := fun a b => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
          simp only [ha, hb]; congr 1; ring
        rw [hmod, Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; omega
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [exactVal_selp_false h_unpad (by decide)]
        have s0 := exactVal_add_w64_mod (bas := .s) (exactVal_const envW M₀ 32) hm128
        have s1 := exactVal_add_w64_mod (bas := .s) s0 h_cx64
        have s2 := exactVal_add_w64_mod (bas := .s) s1 hpad1
        have s3 := exactVal_add_w64_mod (bas := .s) s2 hpad2
        have s4 := exactVal_add_w64_mod (bas := .s) s3 hp128
        have s5 := exactVal_add_w64_mod (bas := .s) s4 h_tdiv8_64
        rw [s5]; congr 2
        have hmod : (((((((32 + ((cid.y : ℤ) * (-128)) % 2 ^ 64) % 2 ^ 64 + ((64 * cid.x : Nat) : ℤ)) % 2 ^ 64 + cu0) % 2 ^ 64 + (cu0 * (-1)) % 2 ^ 64) % 2 ^ 64 + ((cid.y : ℤ) * 128) % 2 ^ 64) % 2 ^ 64 + ((t / 8 : Nat) : ℤ)) % 2 ^ 64) =
            (32 + ((64 * cid.x : Nat) : ℤ) + ((t / 8 : Nat) : ℤ)) % 2 ^ 64 := by
          have ha : ∀ a b : ℤ, (a % 2 ^ 64 + b) % 2 ^ 64 = (a + b) % 2 ^ 64 := fun a b => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
          have hb : ∀ a b : ℤ, (a + b % 2 ^ 64) % 2 ^ 64 = (a + b) % 2 ^ 64 := fun a b => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
          simp only [ha, hb]; congr 1; ring
        rw [hmod, Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; omega
  have to_ei : ∀ {x : SymTerm} {z : ℤ}, noMathOps x = true → exactVal envW M₀ x = some (.int z) →
      evalInt envW M₀ x = some z := fun hnm hx => by
    rw [exactVal, readExp_of_noMathOps hnm] at hx; simp [evalInt, hx]
  have hb_i := to_ei (by decide) h_bidx
  have hh_i := to_ei (by decide) h_hidx
  rcases j with _ | _ | j
  · have hi2 := to_ei (by decide) (h_eval_idx2 false _ rfl)
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hi2
    change ([t_12, t_13, _].mapM (evalInt envW M₀)) = _
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, hb_i, hh_i, hi2, Option.bind_some, Option.pure_def]
    simp
  · have hi2 := to_ei (by decide) (h_eval_idx2 true _ rfl)
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hi2
    change ([t_12, t_13, _].mapM (evalInt envW M₀)) = _
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, hb_i, hh_i, hi2, Option.bind_some, Option.pure_def]
  · omega

/-! ## 5. Reflective 64-Pair Table, Address Atoms, & Exact 8-Block FP Evaluation -/

private def doAtomsW0 : List (SymTerm × Nat) :=
  [
  ((SymTerm.var (Var.param 472 (Width.w64))), 0),
  ((SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) t_29 (SymTerm.const 1)), 1),
  ((SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) t_29 (SymTerm.const 1)), 1),
  ((SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) t_31 (SymTerm.const 1)), 2),
  ((SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) t_31 (SymTerm.const 1)), 2),
  (t_36, 3),
  (t_70, 3),
  (t_44, 4),
  (t_69, 4)
]

private def oAtomsW0 : List (SymTerm × Nat) :=
  [
  ((SymTerm.var (Var.param 112 (Width.w64))), 0),
  ((SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) t_51 (SymTerm.const 1)), 1),
  (t_72, 1),
  (t_54, 2),
  (t_73, 2),
  ((SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) t_55 (SymTerm.const 1)), 3),
  (t_75, 3),
  ((SymTerm.app3 Fn3.selp t_39 (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) t_49 (SymTerm.const 1)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) t_50 (SymTerm.const 1))), 4),
  (t_74, 4)
]

private def doAtomsW1 : List (SymTerm × Nat) :=
  [
  ((SymTerm.var (Var.param 472 (Width.w64))), 0),
  ((SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) t_29 (SymTerm.const 1)), 1),
  ((SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) t_29 (SymTerm.const 1)), 1),
  ((SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) t_31 (SymTerm.const 1)), 2),
  ((SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) t_31 (SymTerm.const 1)), 2),
  (t_290, 3),
  ((SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) t_289 (SymTerm.const 1)), 3),
  (t_44, 4),
  (t_69, 4)
]

private def oAtomsW1 : List (SymTerm × Nat) :=
  [
  ((SymTerm.var (Var.param 112 (Width.w64))), 0),
  ((SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) t_51 (SymTerm.const 1)), 1),
  (t_72, 1),
  (t_54, 2),
  (t_73, 2),
  ((SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) t_292 (SymTerm.const 1)), 3),
  ((SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) t_292 (SymTerm.const 1)), 3),
  ((SymTerm.app3 Fn3.selp t_39 (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) t_49 (SymTerm.const 1)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) t_50 (SymTerm.const 1))), 4),
  (t_74, 4)
]

private def pairsW0 : List (SymTerm × SymTerm × Nat) :=
  [
  (t_48, t_57, 70),
  (t_59, t_60, 68),
  (t_62, t_63, 66),
  (t_65, t_66, 64),
  (t_71, t_76, 6),
  (t_77, t_78, 4),
  (t_79, t_80, 2),
  (t_83, t_85, 0),
  (t_96, t_97, 102),
  (t_99, t_100, 100),
  (t_102, t_103, 98),
  (t_105, t_106, 96),
  (t_109, t_110, 38),
  (t_112, t_113, 36),
  (t_115, t_116, 34),
  (t_118, t_119, 32),
  (t_129, t_130, 86),
  (t_132, t_133, 84),
  (t_135, t_136, 82),
  (t_138, t_139, 80),
  (t_142, t_143, 22),
  (t_145, t_146, 20),
  (t_148, t_149, 18),
  (t_151, t_152, 16),
  (t_158, t_159, 118),
  (t_161, t_162, 116),
  (t_164, t_165, 114),
  (t_167, t_168, 112),
  (t_171, t_172, 54),
  (t_174, t_175, 52),
  (t_177, t_178, 50),
  (t_180, t_181, 48),
  (t_184, t_185, 78),
  (t_187, t_188, 76),
  (t_190, t_191, 74),
  (t_193, t_194, 72),
  (t_197, t_198, 14),
  (t_200, t_201, 12),
  (t_203, t_204, 10),
  (t_206, t_207, 8),
  (t_210, t_211, 110),
  (t_213, t_214, 108),
  (t_216, t_217, 106),
  (t_219, t_220, 104),
  (t_223, t_224, 46),
  (t_226, t_227, 44),
  (t_229, t_230, 42),
  (t_232, t_233, 40),
  (t_236, t_237, 94),
  (t_239, t_240, 92),
  (t_242, t_243, 90),
  (t_245, t_246, 88),
  (t_249, t_250, 30),
  (t_252, t_253, 28),
  (t_255, t_256, 26),
  (t_258, t_259, 24),
  (t_263, t_264, 126),
  (t_266, t_267, 124),
  (t_269, t_270, 122),
  (t_272, t_273, 120),
  (t_276, t_277, 62),
  (t_279, t_280, 60),
  (t_282, t_283, 58),
  (t_285, t_286, 56)
]

private def pairsW1 : List (SymTerm × SymTerm × Nat) :=
  [
  (t_291, t_294, 70),
  (t_295, t_296, 68),
  (t_297, t_298, 66),
  (t_300, t_302, 64),
  (t_304, t_306, 6),
  (t_307, t_308, 4),
  (t_309, t_310, 2),
  (t_311, t_313, 0),
  (t_315, t_316, 102),
  (t_317, t_318, 100),
  (t_319, t_320, 98),
  (t_321, t_322, 96),
  (t_323, t_324, 38),
  (t_325, t_326, 36),
  (t_327, t_328, 34),
  (t_329, t_330, 32),
  (t_331, t_332, 86),
  (t_333, t_334, 84),
  (t_335, t_336, 82),
  (t_337, t_338, 80),
  (t_339, t_340, 22),
  (t_341, t_342, 20),
  (t_343, t_344, 18),
  (t_345, t_346, 16),
  (t_347, t_348, 118),
  (t_349, t_350, 116),
  (t_351, t_352, 114),
  (t_353, t_354, 112),
  (t_355, t_356, 54),
  (t_357, t_358, 52),
  (t_359, t_360, 50),
  (t_361, t_362, 48),
  (t_363, t_364, 78),
  (t_365, t_366, 76),
  (t_367, t_368, 74),
  (t_369, t_370, 72),
  (t_371, t_372, 14),
  (t_373, t_374, 12),
  (t_375, t_376, 10),
  (t_377, t_378, 8),
  (t_379, t_380, 110),
  (t_381, t_382, 108),
  (t_383, t_384, 106),
  (t_385, t_386, 104),
  (t_387, t_388, 46),
  (t_389, t_390, 44),
  (t_391, t_392, 42),
  (t_393, t_394, 40),
  (t_395, t_396, 94),
  (t_397, t_398, 92),
  (t_399, t_400, 90),
  (t_401, t_402, 88),
  (t_403, t_404, 30),
  (t_405, t_406, 28),
  (t_407, t_408, 26),
  (t_409, t_410, 24),
  (t_411, t_412, 126),
  (t_413, t_414, 124),
  (t_415, t_416, 122),
  (t_417, t_418, 120),
  (t_419, t_420, 62),
  (t_421, t_422, 60),
  (t_423, t_424, 58),
  (t_425, t_426, 56)
]

private def checkRowGuard (rowOff : Nat) (rg : SymTerm) : Bool :=
  match rg with
  | .app2 (.setp .ge { basic := .s, width := .w32 }) lhs rhs =>
    (symEq rhs t_24 || symEq rhs t_86) &&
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

private def checkSelpLoad (rowOff col : Nat) (atoms : List (SymTerm × Nat)) (u : SymTerm) : Bool :=
  match u with
  | .app3 .selp rg (.const 0) (.app3 .selp cg (.const 0) (.app1 (.initCell .w32) addr)) =>
    checkRowGuard rowOff rg && checkColGuard (col / 8 * 8) cg && checkAddrCol atoms col addr
  | _ => false

private def fmaMod : FMods := { rnd := none, ftz := true, sat := false, approx := false, full := false }

private def mkHi (x : SymTerm) : SymTerm :=
  .app2 (.ibin .and { basic := .b, width := .w32 }) x (.const 4294901760)

private def mkLo (x : SymTerm) : SymTerm :=
  .app2 (.shl { basic := .b, width := .w32 }) x (.const 16)

private def mkDot16Pairs : List (SymTerm × SymTerm × Nat) → SymTerm
  | [] => .const 0
  | [(a, b, _)] =>
    .app3 (.ffma fmaMod .f32) (mkLo a) (mkLo b)
      (.app2 (.fbin .mul fmaMod .f32) (mkHi a) (mkHi b))
  | (a, b, _) :: rest =>
    .app3 (.ffma fmaMod .f32) (mkHi a) (mkHi b)
      (.app3 (.ffma fmaMod .f32) (mkLo a) (mkLo b) (mkDot16Pairs rest))

private def mkFullValue (ps : List (SymTerm × SymTerm × Nat)) : SymTerm :=
  let blk (k : Nat) : SymTerm := mkDot16Pairs ((ps.drop (8 * k)).take 8)
  .app2 (.fbin .mul fmaMod .f32) (.var (.param 372 .w32))
    (.app2 (.fbin .add fmaMod .f32)
    (.app2 (.fbin .add fmaMod .f32)
        (.app2 (.fbin .add fmaMod .f32) (blk 0) (blk 1))
        (.app2 (.fbin .add fmaMod .f32) (blk 2) (blk 3)))
    (.app2 (.fbin .add fmaMod .f32)
        (.app2 (.fbin .add fmaMod .f32) (blk 4) (blk 5))
        (.app2 (.fbin .add fmaMod .f32) (blk 6) (blk 7))))

private theorem w0_table_ok :
    (symEq w_0.value (mkFullValue pairsW0) &&
     pairsW0.all fun (ta, tb, col) =>
       checkSelpLoad 0 col doAtomsW0 ta && checkSelpLoad 0 col oAtomsW0 tb) = true := by
  decide

private theorem w1_table_ok :
    (symEq w_1.value (mkFullValue pairsW1) &&
     pairsW1.all fun (ta, tb, col) =>
       checkSelpLoad 32 col doAtomsW1 ta && checkSelpLoad 32 col oAtomsW1 tb) = true := by
  decide

private def rowColVal {sz : Sizes} (b : Fin sz.B) (h : Fin sz.H)
    (T : (b : Fin sz.B) → Tensor 𝕜 [sz.seqlen_q b, sz.H, sz.D]) (row col : Nat) : 𝕜 :=
  if hr : row < sz.seqlen_q b then if hc : col < sz.D then T b ⟨row, hr⟩ h ⟨col, hc⟩ else 0 else 0

private theorem eval_of_checkRowGuard {cuts : CutVal} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : (memSpec (𝕜 := 𝕜)).In sz} {cid : Dim3} {t rowOff : Nat} {env : Var → Option (Val 𝕜)} {rg : SymTerm}
    (cf : CoreFacts L M₀ sz i)
    (hbase : ∀ v : Var, v ≠ .iter 0 → isCallTableVar v = false → isThreadLocalSreg v = false →
      env v = cutIterEnv cuts L cid t none 0 v)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256) (ht_mod : t % 8 = 0)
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
              have hw_ev := beq_iff_eq.mp (List.all_eq_true.mp hall (t / 8) (List.mem_range.mpr (by omega)))
              rw [show 8 * (t / 8) = t by omega] at hw_ev
              have htid_env : env .tid = some (.int t) := by
                rw [hbase _ (by decide) rfl rfl]; simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
              have hv_tid : ∀ v z, (if v == .tid then some (t : ℤ) else none) = some z → env v = some (.int z) := by
                intro v z h; split_ifs at h with hv; cases h; rw [beq_iff_eq.mp hv]; exact htid_env
              have hlhs := exactVal_of_evalPureIntOver (M₀ := M₀) hv_tid (fun _ _ h => by cases h) hw_ev
              have hcore := eval_core_terms cf hbase hcx hcy hcz
              have hrhs_val : exactVal env M₀ rhs = some (.int (((sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) - (64 * cid.x : ℤ)) % 2 ^ 32)) := by
                rcases hrhs_or with hr1 | hr2
                · rw [symEq_eq hr1]; exact hcore.2.2.1
                · rw [symEq_eq hr2]; exact hcore.2.2.2.1
              have hseq_lt31 : (sz.seqlen_q ⟨cid.y, hcy⟩ : ℤ) < 2 ^ 31 := by
                by_cases hcu : paramInt L 224 .w64 = 0
                · rw [(cf.h_seqq ⟨cid.y, hcy⟩).1 hcu]; exact cf.hlq.2
                · obtain ⟨_, _, _, _, _, _, _, _, hle, _⟩ := (cf.h_seqq ⟨cid.y, hcy⟩).2 hcu; omega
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
    {i : (memSpec (𝕜 := 𝕜)).In sz} {cid : Dim3} {t colVal : Nat} {env : Var → Option (Val 𝕜)} {cg : SymTerm}
    (cf : CoreFacts L M₀ sz i)
    (hbase : ∀ v : Var, v ≠ .iter 0 → isCallTableVar v = false → isThreadLocalSreg v = false →
      env v = cutIterEnv cuts L cid t none 0 v)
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
                rw [hbase _ (by decide) rfl rfl]; simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
              have hv_tid : ∀ v z, (if v == .tid then some (t : ℤ) else none) = some z → env v = some (.int z) := by
                intro v z h; split_ifs at h with hv; cases h; rw [beq_iff_eq.mp hv]; exact htid_env
              have hlhs := exactVal_of_evalPureIntOver (M₀ := M₀) hv_tid (fun _ _ h => by cases h) hw_ev
              have hp192 : exactVal env M₀ (.var (.param 192 .w32)) = some (.int (sz.D : ℤ)) := by
                rw [exactVal_var, hbase _ (by decide) rfl rfl]; simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_192, cf.hD]
              have := cf.hD_bounds
              have h := exactVal_setp_s32 (c := .ge) hlhs hp192 (Nat.cast_nonneg _) (by omega) (Nat.cast_nonneg _) (by omega)
              have hiff : ((sz.D : ℤ) ≤ (colVal : ℤ)) ↔ (colVal ≥ sz.D) := by omega
              simpa [Cmp.eval, hiff] using h
            | _ => simp at hchk
          | _ => simp at hchk
      | _ => simp at hchk
    | _ => simp at hchk
  | _ => simp [hcg] at hchk

private theorem eval_atoms_all {cuts : CutVal} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : (memSpec (𝕜 := 𝕜)).In sz} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (cf : CoreFacts L M₀ sz i)
    (hbase : ∀ v : Var, v ≠ .iter 0 → isCallTableVar v = false → isThreadLocalSreg v = false →
      env v = cutIterEnv cuts L cid t none 0 v)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256) :
    ∃ batDo batO : ℤ,
      (paramInt L 224 .w64 = 0 → batDo = (cid.y : ℤ) * paramInt L 528 .w64 ∧ batO = (cid.y : ℤ) * paramInt L 128 .w64) ∧
      (paramInt L 224 .w64 ≠ 0 → ∃ cu0 : ℤ,
      MemRead.load M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some (.int cu0) ∧
      0 ≤ cu0 ∧ cu0 < 2 ^ 31 ∧
        batDo = cu0 * paramInt L 536 .w64 ∧ batO = cu0 * paramInt L 136 .w64) ∧
      (∀ p ∈ doAtomsW0, exactVal env M₀ p.1 = some (.int (
        (match p.2 with
         | 0 => paramInt L 472 .w64
         | 1 => 2 * ((64 * cid.x : Nat) : ℤ) * paramInt L 536 .w64
         | 2 => 2 * (cid.z : ℤ) * paramInt L 544 .w64
         | 3 => 2 * ((t / 8 : Nat) : ℤ) * paramInt L 536 .w64
         | _ => 2 * batDo) % 2 ^ 64))) ∧
      (∀ p ∈ oAtomsW0, exactVal env M₀ p.1 = some (.int (
        (match p.2 with
         | 0 => paramInt L 112 .w64
         | 1 => 2 * ((64 * cid.x : Nat) : ℤ) * paramInt L 136 .w64
         | 2 => 2 * (cid.z : ℤ) * paramInt L 144 .w64
         | 3 => 2 * ((t / 8 : Nat) : ℤ) * paramInt L 136 .w64
         | _ => 2 * batO) % 2 ^ 64))) ∧
      (∀ p ∈ doAtomsW1, exactVal env M₀ p.1 = some (.int (
        (match p.2 with
         | 0 => paramInt L 472 .w64
         | 1 => 2 * ((64 * cid.x : Nat) : ℤ) * paramInt L 536 .w64
         | 2 => 2 * (cid.z : ℤ) * paramInt L 544 .w64
         | 3 => 2 * ((32 + t / 8 : Nat) : ℤ) * paramInt L 536 .w64
         | _ => 2 * batDo) % 2 ^ 64))) ∧
      (∀ p ∈ oAtomsW1, exactVal env M₀ p.1 = some (.int (
        (match p.2 with
         | 0 => paramInt L 112 .w64
         | 1 => 2 * ((64 * cid.x : Nat) : ℤ) * paramInt L 136 .w64
         | 2 => 2 * (cid.z : ℤ) * paramInt L 144 .w64
         | 3 => 2 * ((32 + t / 8 : Nat) : ℤ) * paramInt L 136 .w64
         | _ => 2 * batO) % 2 ^ 64))) := by
  have hB_lt := cf.hB_lt; have hH_lt := cf.hH_lt
  have hcx_le : (64 * cid.x : ℤ) < 2 ^ 31 := by have := cf.hgx; have := cf.hlq; omega
  have hcore := eval_core_terms cf hbase hcx hcy hcz
  have htid_v : exactVal env M₀ (.var .tid) = some (.int t) := by
    rw [exactVal_var, hbase _ (by decide) rfl rfl]; simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcy_v : exactVal env M₀ (.var (.sreg .ctaidY)) = some (.int cid.y) := by
    rw [exactVal_var, hbase _ (by decide) rfl rfl]; simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcz_v : exactVal env M₀ (.var (.sreg .ctaidZ)) = some (.int cid.z) := by
    rw [exactVal_var, hbase _ (by decide) rfl rfl]; simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hp472 : exactVal env M₀ (.var (.param 472 .w64)) = some (.int (paramInt L 472 .w64)) := by
    rw [exactVal_var, hbase _ (by decide) rfl rfl]; simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_472]
  have hp528 : exactVal env M₀ (.var (.param 528 .w64)) = some (.int (paramInt L 528 .w64)) := by
    rw [exactVal_var, hbase _ (by decide) rfl rfl]; simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_528]
  have hp536 : exactVal env M₀ (.var (.param 536 .w64)) = some (.int (paramInt L 536 .w64)) := by
    rw [exactVal_var, hbase _ (by decide) rfl rfl]; simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_536]
  have hp544 : exactVal env M₀ (.var (.param 544 .w64)) = some (.int (paramInt L 544 .w64)) := by
    rw [exactVal_var, hbase _ (by decide) rfl rfl]; simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_544]
  have hp112 : exactVal env M₀ (.var (.param 112 .w64)) = some (.int (paramInt L 112 .w64)) := by
    rw [exactVal_var, hbase _ (by decide) rfl rfl]; simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_112]
  have hp128 : exactVal env M₀ (.var (.param 128 .w64)) = some (.int (paramInt L 128 .w64)) := by
    rw [exactVal_var, hbase _ (by decide) rfl rfl]; simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_128]
  have hp136 : exactVal env M₀ (.var (.param 136 .w64)) = some (.int (paramInt L 136 .w64)) := by
    rw [exactVal_var, hbase _ (by decide) rfl rfl]; simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_136]
  have hp144 : exactVal env M₀ (.var (.param 144 .w64)) = some (.int (paramInt L 144 .w64)) := by
    rw [exactVal_var, hbase _ (by decide) rfl rfl]; simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_144]
  have hp472_m : exactVal env M₀ (.var (.param 472 .w64)) = some (.int (paramInt L 472 .w64 % 2 ^ 64)) := by
    rw [hp472, Int.emod_eq_of_lt cf.hp472_b.1 cf.hp472_b.2]
  have hp112_m : exactVal env M₀ (.var (.param 112 .w64)) = some (.int (paramInt L 112 .w64 % 2 ^ 64)) := by
    rw [hp112, Int.emod_eq_of_lt cf.hp112_b.1 cf.hp112_b.2]
  have hmul2_mod : ∀ a b : ℤ, (2 * ((a * b) % 2 ^ 64)) % 2 ^ 64 = (2 * b * a) % 2 ^ 64 := fun a b => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; congr 1; ring
  have hmul2_mod' : ∀ a b : ℤ, (2 * ((b * a) % 2 ^ 64)) % 2 ^ 64 = (2 * b * a) % 2 ^ 64 := fun a b => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; congr 1; ring
  have h_cx64_u : exactVal env M₀ t_28 = some (.int ((64 * cid.x : Nat) : ℤ)) := by
    unfold t_28; exact exactVal_cvt_w32_to_w64 (Nat.cast_nonneg _) (by omega) hcore.1
  have h_cz_u : exactVal env M₀ t_30 = some (.int cid.z) := by
    unfold t_30; exact exactVal_cvt_w32_to_w64 (Nat.cast_nonneg _) (by omega) hcz_v
  have h_cy_u : exactVal env M₀ t_42 = some (.int cid.y) := by
    unfold t_42; exact exactVal_cvt_w32_to_w64 (Nat.cast_nonneg _) (by omega) hcy_v
  have h_row0_u : exactVal env M₀ t_34 = some (.int ((t / 8 : Nat) : ℤ)) := by
    unfold t_34
    have hs := exactVal_shr_u64_c 3 htid_v (by omega) (by decide)
    have ha := exactVal_and_b64_c (m := 31) hs (by omega) (by decide)
    have heq : (t >>> 3) &&& 31 = t / 8 := by
      rw [Nat.shiftRight_eq_div_pow, show 2 ^ 3 = 8 from rfl]
      have h := Nat.and_two_pow_sub_one_eq_mod (t / 8) 5
      simp only [show 2 ^ 5 - 1 = 31 from rfl, show 2 ^ 5 = 32 from rfl] at h
      rw [h]; exact Nat.mod_eq_of_lt (by omega)
    rwa [heq] at ha
  have h_row32_u : exactVal env M₀ t_288 = some (.int ((32 + t / 8 : Nat) : ℤ)) := by
    unfold t_288
    have h := exactVal_add_w64_mod (bas := .u) (exactVal_const env M₀ 32) h_row0_u
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
    simpa [Nat.cast_add] using h
  -- dout bx, hz, r0, r32
  have h_do_bx : exactVal env M₀ t_29 = some (.int ((paramInt L 536 .w64 * ((64 * cid.x : Nat) : ℤ)) % 2 ^ 64)) := by
    unfold t_29; exact exactVal_mulLo_s64_mod hp536 h_cx64_u
  have h_do_bx_b : exactVal env M₀ (.app2 (.shl { basic := .b, width := .w64 }) t_29 (.const 1)) =
      some (.int ((2 * ((64 * cid.x : Nat) : ℤ) * paramInt L 536 .w64) % 2 ^ 64)) := by
    rw [exactVal_shl_w64_1 h_do_bx, hmul2_mod]
  have h_do_bx_s : exactVal env M₀ (.app2 (.shl { basic := .s, width := .w64 }) t_29 (.const 1)) =
      some (.int ((2 * ((64 * cid.x : Nat) : ℤ) * paramInt L 536 .w64) % 2 ^ 64)) := by
    rw [exactVal_shl_w64_1 h_do_bx, hmul2_mod]
  have h_do_hz : exactVal env M₀ t_31 = some (.int ((paramInt L 544 .w64 * (cid.z : ℤ)) % 2 ^ 64)) := by
    unfold t_31; exact exactVal_mulLo_s64_mod hp544 h_cz_u
  have h_do_hz_b : exactVal env M₀ (.app2 (.shl { basic := .b, width := .w64 }) t_31 (.const 1)) =
      some (.int ((2 * (cid.z : ℤ) * paramInt L 544 .w64) % 2 ^ 64)) := by
    rw [exactVal_shl_w64_1 h_do_hz, hmul2_mod]
  have h_do_hz_s : exactVal env M₀ (.app2 (.shl { basic := .s, width := .w64 }) t_31 (.const 1)) =
      some (.int ((2 * (cid.z : ℤ) * paramInt L 544 .w64) % 2 ^ 64)) := by
    rw [exactVal_shl_w64_1 h_do_hz, hmul2_mod]
  have h_do_r0 : exactVal env M₀ t_35 = some (.int ((paramInt L 536 .w64 * ((t / 8 : Nat) : ℤ)) % 2 ^ 64)) := by
    unfold t_35; exact exactVal_mulLo_s64_mod hp536 h_row0_u
  have h_do_r0_b : exactVal env M₀ t_36 = some (.int ((2 * ((t / 8 : Nat) : ℤ) * paramInt L 536 .w64) % 2 ^ 64)) := by
    unfold t_36; rw [exactVal_shl_w64_1 h_do_r0, hmul2_mod]
  have h_do_r0_s : exactVal env M₀ t_70 = some (.int ((2 * ((t / 8 : Nat) : ℤ) * paramInt L 536 .w64) % 2 ^ 64)) := by
    unfold t_70; rw [exactVal_shl_w64_1 h_do_r0, hmul2_mod]
  have h_do_r32 : exactVal env M₀ t_289 = some (.int ((((32 + t / 8 : Nat) : ℤ) * paramInt L 536 .w64) % 2 ^ 64)) := by
    unfold t_289; exact exactVal_mulLo_s64_mod h_row32_u hp536
  have h_do_r32_b : exactVal env M₀ t_290 = some (.int ((2 * ((32 + t / 8 : Nat) : ℤ) * paramInt L 536 .w64) % 2 ^ 64)) := by
    unfold t_290; rw [exactVal_shl_w64_1 h_do_r32, hmul2_mod']
  have h_do_r32_s : exactVal env M₀ (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) t_289 (SymTerm.const 1)) = some (.int ((2 * ((32 + t / 8 : Nat) : ℤ) * paramInt L 536 .w64) % 2 ^ 64)) := by
    rw [exactVal_shl_w64_1 h_do_r32, hmul2_mod']
  -- o bx, hz, r0, r32
  have h_o_bx : exactVal env M₀ t_51 = some (.int ((paramInt L 136 .w64 * ((64 * cid.x : Nat) : ℤ)) % 2 ^ 64)) := by
    unfold t_51; exact exactVal_mulLo_s64_mod hp136 h_cx64_u
  have h_o_bx_b : exactVal env M₀ (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) t_51 (SymTerm.const 1)) = some (.int ((2 * ((64 * cid.x : Nat) : ℤ) * paramInt L 136 .w64) % 2 ^ 64)) := by
    rw [exactVal_shl_w64_1 h_o_bx, hmul2_mod]
  have h_o_bx_s : exactVal env M₀ t_72 = some (.int ((2 * ((64 * cid.x : Nat) : ℤ) * paramInt L 136 .w64) % 2 ^ 64)) := by
    unfold t_72; rw [exactVal_shl_w64_1 h_o_bx, hmul2_mod]
  have h_o_hz : exactVal env M₀ t_53 = some (.int ((paramInt L 144 .w64 * (cid.z : ℤ)) % 2 ^ 64)) := by
    unfold t_53; exact exactVal_mulLo_s64_mod hp144 h_cz_u
  have h_o_hz_b : exactVal env M₀ t_54 = some (.int ((2 * (cid.z : ℤ) * paramInt L 144 .w64) % 2 ^ 64)) := by
    unfold t_54; rw [exactVal_shl_w64_1 h_o_hz, hmul2_mod]
  have h_o_hz_s : exactVal env M₀ t_73 = some (.int ((2 * (cid.z : ℤ) * paramInt L 144 .w64) % 2 ^ 64)) := by
    unfold t_73; rw [exactVal_shl_w64_1 h_o_hz, hmul2_mod]
  have h_o_r0 : exactVal env M₀ t_55 = some (.int ((paramInt L 136 .w64 * ((t / 8 : Nat) : ℤ)) % 2 ^ 64)) := by
    unfold t_55; exact exactVal_mulLo_s64_mod hp136 h_row0_u
  have h_o_r0_b : exactVal env M₀ (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) t_55 (SymTerm.const 1)) = some (.int ((2 * ((t / 8 : Nat) : ℤ) * paramInt L 136 .w64) % 2 ^ 64)) := by
    rw [exactVal_shl_w64_1 h_o_r0, hmul2_mod]
  have h_o_r0_s : exactVal env M₀ t_75 = some (.int ((2 * ((t / 8 : Nat) : ℤ) * paramInt L 136 .w64) % 2 ^ 64)) := by
    unfold t_75; rw [exactVal_shl_w64_1 h_o_r0, hmul2_mod]
  have h_o_r32 : exactVal env M₀ t_292 = some (.int ((((32 + t / 8 : Nat) : ℤ) * paramInt L 136 .w64) % 2 ^ 64)) := by
    unfold t_292; exact exactVal_mulLo_s64_mod h_row32_u hp136
  have h_o_r32_b : exactVal env M₀ (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) t_292 (SymTerm.const 1)) = some (.int ((2 * ((32 + t / 8 : Nat) : ℤ) * paramInt L 136 .w64) % 2 ^ 64)) := by
    rw [exactVal_shl_w64_1 h_o_r32, hmul2_mod']
  have h_o_r32_s : exactVal env M₀ (SymTerm.app2 (Fn2.shl { basic := Basic.s, width := Width.w64 }) t_292 (SymTerm.const 1)) = some (.int ((2 * ((32 + t / 8 : Nat) : ℤ) * paramInt L 136 .w64) % 2 ^ 64)) := by
    rw [exactVal_shl_w64_1 h_o_r32, hmul2_mod']
  -- batch atoms (case split on `paramInt L 224 .w64 = 0`)
  have h_bat : ∃ batDo batO : ℤ,
      (paramInt L 224 .w64 = 0 → batDo = (cid.y : ℤ) * paramInt L 528 .w64 ∧ batO = (cid.y : ℤ) * paramInt L 128 .w64) ∧
      (paramInt L 224 .w64 ≠ 0 → ∃ cu0 : ℤ,
      MemRead.load M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some (.int cu0) ∧
      0 ≤ cu0 ∧ cu0 < 2 ^ 31 ∧
        batDo = cu0 * paramInt L 536 .w64 ∧ batO = cu0 * paramInt L 136 .w64) ∧
      exactVal env M₀ t_44 = some (.int ((2 * batDo) % 2 ^ 64)) ∧
      exactVal env M₀ t_69 = some (.int ((2 * batDo) % 2 ^ 64)) ∧
      exactVal env M₀ (SymTerm.app3 Fn3.selp t_39 (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) t_49 (SymTerm.const 1)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) t_50 (SymTerm.const 1)))  = some (.int ((2 * batO) % 2 ^ 64)) ∧
      exactVal env M₀ t_74  = some (.int ((2 * batO) % 2 ^ 64)) := by
    have hcu_ne := hcore.2.2.2.2.2.1
    by_cases hcu : paramInt L 224 .w64 = 0
    · simp only [hcu, ↓reduceIte] at hcu_ne
      have h_do_bs : exactVal env M₀ t_43 = some (.int ((paramInt L 528 .w64 * (cid.y : ℤ)) % 2 ^ 64)) := by
        unfold t_43; exact exactVal_mulLo_s64_mod hp528 h_cy_u
      have h_o_bs : exactVal env M₀ t_50 = some (.int ((paramInt L 128 .w64 * (cid.y : ℤ)) % 2 ^ 64)) := by
        unfold t_50; exact exactVal_mulLo_s64_mod hp128 h_cy_u
      refine ⟨(cid.y : ℤ) * paramInt L 528 .w64, (cid.y : ℤ) * paramInt L 128 .w64,
        fun _ => ⟨rfl, rfl⟩, fun hne => absurd hcu hne, ?_, ?_, ?_, ?_⟩
      · unfold t_44; rw [exactVal_selp_false hcu_ne (by decide), exactVal_shl_w64_1 h_do_bs, hmul2_mod]; congr 2; ring
      · unfold t_69; rw [exactVal_selp_false hcu_ne (by decide), exactVal_shl_w64_1 h_do_bs, hmul2_mod]; congr 2; ring
      · rw [exactVal_selp_false hcu_ne (by decide), exactVal_shl_w64_1 h_o_bs, hmul2_mod]; congr 2; ring
      · unfold t_74; rw [exactVal_selp_false hcu_ne (by decide), exactVal_shl_w64_1 h_o_bs, hmul2_mod]; congr 2; ring
    · simp only [hcu, ↓reduceIte] at hcu_ne
      obtain ⟨cu0, hl0, hcu0_0, hcu0_lt, _, _, _, hcu_sel⟩ := hcore.2.2.2.2.2.2 hcu
      have h_cu_u : exactVal env M₀ t_40 = some (.int cu0) := by
        unfold t_40; exact exactVal_cvt_w32_to_w64 hcu0_0 hcu0_lt hcu_sel
      have h_do_cu : exactVal env M₀ t_41 = some (.int ((paramInt L 536 .w64 * cu0) % 2 ^ 64)) := by
        unfold t_41; exact exactVal_mulLo_s64_mod hp536 h_cu_u
      have h_o_cu : exactVal env M₀ t_49 = some (.int ((paramInt L 136 .w64 * cu0) % 2 ^ 64)) := by
        unfold t_49; exact exactVal_mulLo_s64_mod hp136 h_cu_u
      refine ⟨cu0 * paramInt L 536 .w64, cu0 * paramInt L 136 .w64,
        fun hz => absurd hz hcu, fun _ => ⟨cu0, hl0, hcu0_0, hcu0_lt, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
      · unfold t_44; rw [exactVal_selp_true hcu_ne, exactVal_shl_w64_1 h_do_cu, hmul2_mod]; congr 2; ring
      · unfold t_69; rw [exactVal_selp_true hcu_ne, exactVal_shl_w64_1 h_do_cu, hmul2_mod]; congr 2; ring
      · rw [exactVal_selp_true hcu_ne, exactVal_shl_w64_1 h_o_cu, hmul2_mod]; congr 2; ring
      · unfold t_74; rw [exactVal_selp_true hcu_ne, exactVal_shl_w64_1 h_o_cu, hmul2_mod]; congr 2; ring
  obtain ⟨batDo, batO, hb0, hb1, hdo_bb, hdo_bs, ho_bb, ho_bs⟩ := h_bat
  refine ⟨batDo, batO, hb0, hb1, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp only [doAtomsW0, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hp472_m | exact h_do_bx_b | exact h_do_bx_s | exact h_do_hz_b | exact h_do_hz_s | exact h_do_r0_b | exact h_do_r0_s | exact hdo_bb | exact hdo_bs
  · intro p hp; simp only [oAtomsW0, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hp112_m | exact h_o_bx_b | exact h_o_bx_s | exact h_o_hz_b | exact h_o_hz_s | exact h_o_r0_b | exact h_o_r0_s | exact ho_bb | exact ho_bs
  · intro p hp; simp only [doAtomsW1, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hp472_m | exact h_do_bx_b | exact h_do_bx_s | exact h_do_hz_b | exact h_do_hz_s | exact h_do_r32_b | exact h_do_r32_s | exact hdo_bb | exact hdo_bs
  · intro p hp; simp only [oAtomsW1, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hp112_m | exact h_o_bx_b | exact h_o_bx_s | exact h_o_hz_b | exact h_o_hz_s | exact h_o_r32_b | exact h_o_r32_s | exact ho_bb | exact ho_bs

private theorem parse_checkSelpLoad {rowOff col : Nat} {atoms : List (SymTerm × Nat)} {u : SymTerm}
    (h : checkSelpLoad rowOff col atoms u = true) :
    ∃ rg cg addr, u = .app3 .selp rg (.const 0) (.app3 .selp cg (.const 0) (.app1 (.initCell .w32) addr)) ∧
      checkRowGuard rowOff rg = true ∧ checkColGuard (col / 8 * 8) cg = true ∧ checkAddrCol atoms col addr = true := by
  unfold checkSelpLoad at h
  split at h
  · simp only [Bool.and_eq_true] at h; exact ⟨_, _, _, rfl, h.1.1, h.1.2, h.2⟩
  · simp at h

private theorem eval_of_checkSelpLoad {cuts : CutVal} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : (memSpec (𝕜 := 𝕜)).In sz} {cid : Dim3} {t rowOff col : Nat}
    {env : Var → Option (Val 𝕜)} {atoms : List (SymTerm × Nat)} {u : SymTerm}
    {isDout : Bool} {bat : ℤ}
    (cf : CoreFacts L M₀ sz i)
    (hbase : ∀ v : Var, v ≠ .iter 0 → isCallTableVar v = false → isThreadLocalSreg v = false →
      env v = cutIterEnv cuts L cid t none 0 v)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256) (ht_mod : t % 8 = 0)
    (hrow_ge : 64 * cid.x < sz.seqlen_q ⟨cid.y, hcy⟩) (hroff : rowOff = 0 ∨ rowOff = 32)
    (hcol_lt : col < 128) (hcol_ev : col % 2 = 0)
    (hbat0 : paramInt L 224 .w64 = 0 → bat = (cid.y : ℤ) * (if isDout then paramInt L 528 .w64 else paramInt L 128 .w64))
    (hbat1 : paramInt L 224 .w64 ≠ 0 → ∃ cu0 : ℤ,
      MemRead.load M₀ (paramInt L 224 .w64 + (cid.y : ℤ) * 4).toNat .w32 = some (.int cu0) ∧
      0 ≤ cu0 ∧ cu0 < 2 ^ 31 ∧ bat = cu0 * (if isDout then paramInt L 536 .w64 else paramInt L 136 .w64))
    (hatoms : ∀ p ∈ atoms, exactVal env M₀ p.1 = some (.int (
    (match p.2 with
       | 0 => if isDout then paramInt L 472 .w64 else paramInt L 112 .w64
       | 1 => 2 * ((64 * cid.x : Nat) : ℤ) * (if isDout then paramInt L 536 .w64 else paramInt L 136 .w64)
       | 2 => 2 * (cid.z : ℤ) * (if isDout then paramInt L 544 .w64 else paramInt L 144 .w64)
       | 3 => 2 * ((rowOff + t / 8 : Nat) : ℤ) * (if isDout then paramInt L 536 .w64 else paramInt L 136 .w64)
       | _ => 2 * bat) % 2 ^ 64)))
    (hchk : checkSelpLoad rowOff col atoms u = true) :
    let b : Fin sz.B := ⟨cid.y, hcy⟩
    let h : Fin sz.H := ⟨cid.z, hcz⟩
    let row : Nat := 64 * cid.x + rowOff + t / 8
    let T := if isDout then i.dout else i.o
    (∃ rlo : Val 𝕜, exactVal env M₀ (mkLo u) = some rlo ∧ FP.ofVal .fp32 rlo = some ((rowColVal b h T row col : 𝕜) : ExtReal 𝕜)) ∧
    (∃ rhi : Val 𝕜, exactVal env M₀ (mkHi u) = some rhi ∧ FP.ofVal .fp32 rhi = some ((rowColVal b h T row (col + 1) : 𝕜) : ExtReal 𝕜)) := by
  intro b h row T
  obtain ⟨rg, cg, addr, rfl, hrg_chk, hcg_chk, had_chk⟩ := parse_checkSelpLoad hchk
  have htid_env : env .tid = some (.int t) := by
    rw [hbase _ (by decide) rfl rfl]; simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hrg := eval_of_checkRowGuard cf hbase hcx hcy hcz ht ht_mod hrow_ge (by omega) hrg_chk
  have hcg := eval_of_checkColGuard cf hbase ht ht_mod (by omega) hcg_chk
  by_cases hrow : row < sz.seqlen_q b
  · have hrg0 : exactVal env M₀ rg = some (.int 0) := by
      rw [hrg]; simp [show ¬ (64 * cid.x + rowOff + t / 8 ≥ sz.seqlen_q ⟨cid.y, hcy⟩) by exact fun hge => hrow.not_ge hge]
    by_cases hcol : col / 8 * 8 < sz.D
    · have hD_m8 := cf.hD_bounds.2.2
      have hc0 : col < sz.D := by omega
      have hc1 : col + 1 < sz.D := by omega
      have hcg0 : exactVal env M₀ cg = some (.int 0) := by
        rw [hcg]; simp [show ¬ (col / 8 * 8 ≥ sz.D) by omega]
      let v : Nat → ℤ := fun k => match k with
        | 0 => if isDout then paramInt L 472 .w64 else paramInt L 112 .w64
        | 1 => 2 * ((64 * cid.x : Nat) : ℤ) * (if isDout then paramInt L 536 .w64 else paramInt L 136 .w64)
        | 2 => 2 * (cid.z : ℤ) * (if isDout then paramInt L 544 .w64 else paramInt L 144 .w64)
        | 3 => 2 * ((rowOff + t / 8 : Nat) : ℤ) * (if isDout then paramInt L 536 .w64 else paramInt L 136 .w64)
        | _ => 2 * bat
      have haddr_ev := exactVal_of_checkAddrCol (v := v) htid_env ht ht_mod hatoms had_chk
      have hload_pair : 0 ≤ v 0 + v 1 + v 2 + v 3 + v 4 + 2 * (col : ℤ) ∧
          v 0 + v 1 + v 2 + v 3 + v 4 + 2 * (col : ℤ) < 2 ^ 64 ∧
          MemRead.load M₀ (v 0 + v 1 + v 2 + v 3 + v 4 + 2 * (col : ℤ)).toNat .w32 =
            some (.pair (.num .bf16 (T b ⟨row, hrow⟩ h ⟨col, hc0⟩ : ExtReal 𝕜))
                        (.num .bf16 (T b ⟨row, hrow⟩ h ⟨col + 1, hc1⟩ : ExtReal 𝕜))) := by
        cases isDout
        · have hlo := cf.ho_load b ⟨row, hrow⟩ h col hc0 hc1 hcol_ev bat
            (by intro hz; simpa using hbat0 hz) (by intro hne; simpa using hbat1 hne)
          have hsum_eq : v 0 + v 1 + v 2 + v 3 + v 4 + 2 * (col : ℤ) =
              paramInt L 112 .w64 + 2 * (bat + ((⟨row, hrow⟩ : Fin (sz.seqlen_q b)) : ℤ) * paramInt L 136 .w64 + (h : ℤ) * paramInt L 144 .w64 + (col : ℤ)) := by
            dsimp only [v, row, h]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Bool.false_eq_true, ↓reduceIte]; ring
          simpa [hsum_eq, T] using hlo
        · have hdo := cf.hdo_load b ⟨row, hrow⟩ h col hc0 hc1 hcol_ev bat
            (by intro hz; simpa using hbat0 hz) (by intro hne; simpa using hbat1 hne)
          have hsum_eq : v 0 + v 1 + v 2 + v 3 + v 4 + 2 * (col : ℤ) =
              paramInt L 472 .w64 + 2 * (bat + ((⟨row, hrow⟩ : Fin (sz.seqlen_q b)) : ℤ) * paramInt L 536 .w64 + (h : ℤ) * paramInt L 544 .w64 + (col : ℤ)) := by
            dsimp only [v, row, h]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Bool.false_eq_true, ↓reduceIte]; ring
          simpa [hsum_eq, T] using hdo
      rw [Int.emod_eq_of_lt hload_pair.1 hload_pair.2.1] at haddr_ev
      have hu_val : exactVal env M₀ (.app3 .selp rg (.const 0) (.app3 .selp cg (.const 0) (.app1 (.initCell .w32) addr))) =
          some (.pair (.num .bf16 (T b ⟨row, hrow⟩ h ⟨col, hc0⟩ : ExtReal 𝕜))
                      (.num .bf16 (T b ⟨row, hrow⟩ h ⟨col + 1, hc1⟩ : ExtReal 𝕜))) := by
        rw [exactVal_selp_false hrg0 (by decide), exactVal_selp_false hcg0 (by decide),
            exactVal_initCell haddr_ev hload_pair.1, hload_pair.2.2]
      constructor
      · obtain ⟨r, hr, hfp⟩ := exactVal_bf16x2_shl_lo hu_val (Or.inl ⟨_, rfl⟩)
        exact ⟨r, hr, by rw [hfp]; simp [rowColVal, hrow, hc0]⟩
      · obtain ⟨r, hr, hfp⟩ := exactVal_bf16x2_and_hi hu_val (Or.inl ⟨_, rfl⟩)
        exact ⟨r, hr, by rw [hfp]; simp [rowColVal, hrow, hc1]⟩
    · have hD_m8 := cf.hD_bounds.2.2
      have hcg1 : exactVal env M₀ cg = some (.int 1) := by
        rw [hcg]; simp [show col / 8 * 8 ≥ sz.D by omega]
      have hu_zero : exactVal env M₀ (.app3 .selp rg (.const 0) (.app3 .selp cg (.const 0) (.app1 (.initCell .w32) addr))) = some (.int 0) := by
        rw [exactVal_selp_false hrg0 (by decide), exactVal_selp_true hcg1]; rfl
      constructor
      · obtain ⟨r, hr, hfp⟩ := exactVal_bf16x2_shl_lo hu_zero (Or.inr ⟨rfl, rfl⟩)
        exact ⟨r, hr, by rw [hfp]; simp [rowColVal, show ¬ (col < sz.D) by omega]⟩
      · obtain ⟨r, hr, hfp⟩ := exactVal_bf16x2_and_hi hu_zero (Or.inr ⟨rfl, rfl⟩)
        exact ⟨r, hr, by rw [hfp]; simp [rowColVal, show ¬ (col + 1 < sz.D) by omega]⟩
  · have hrg1 : exactVal env M₀ rg = some (.int 1) := by
      rw [hrg]; simp [show 64 * cid.x + rowOff + t / 8 ≥ sz.seqlen_q ⟨cid.y, hcy⟩ by exact Nat.le_of_not_lt hrow]
    have hu_zero : exactVal env M₀ (.app3 .selp rg (.const 0) (.app3 .selp cg (.const 0) (.app1 (.initCell .w32) addr))) = some (.int 0) := by
      rw [exactVal_selp_true hrg1]; rfl
    constructor
    · obtain ⟨r, hr, hfp⟩ := exactVal_bf16x2_shl_lo hu_zero (Or.inr ⟨rfl, rfl⟩)
      exact ⟨r, hr, by rw [hfp]; simp [rowColVal, hrow]⟩
    · obtain ⟨r, hr, hfp⟩ := exactVal_bf16x2_and_hi hu_zero (Or.inr ⟨rfl, rfl⟩)
      exact ⟨r, hr, by rw [hfp]; simp [rowColVal, hrow]⟩
private theorem eval_mkDot16Pairs {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {f : Nat → 𝕜} {g : Nat → 𝕜}
    (ps : List (SymTerm × SymTerm × Nat)) (hne : ps ≠ [])
    (hpairs : ∀ p ∈ ps,
      (∃ r, exactVal env M₀ (mkLo p.1) = some r ∧ FP.ofVal .fp32 r = some ((f p.2.2 : 𝕜) : ExtReal 𝕜)) ∧
      (∃ r, exactVal env M₀ (mkHi p.1) = some r ∧ FP.ofVal .fp32 r = some ((f (p.2.2 + 1) : 𝕜) : ExtReal 𝕜)) ∧
      (∃ r, exactVal env M₀ (mkLo p.2.1) = some r ∧ FP.ofVal .fp32 r = some ((g p.2.2 : 𝕜) : ExtReal 𝕜)) ∧
      (∃ r, exactVal env M₀ (mkHi p.2.1) = some r ∧ FP.ofVal .fp32 r = some ((g (p.2.2 + 1) : 𝕜) : ExtReal 𝕜))) :
    exactVal env M₀ (mkDot16Pairs ps) =
      some (.num .fp32 (((ps.map fun p => f p.2.2 * g p.2.2 + f (p.2.2 + 1) * g (p.2.2 + 1)).sum : 𝕜) : ExtReal 𝕜)) := by
  induction ps with
  | nil => exact absurd rfl hne
  | cons p rest ih =>
    rcases p with ⟨ta, tb, col⟩
    have hp0 := hpairs (ta, tb, col) (List.mem_cons_self ..)
    obtain ⟨⟨ral, hral, hfal⟩, ⟨rah, hrah, hfah⟩, ⟨rbl, hrbl, hfbl⟩, ⟨rbh, hrbh, hfbh⟩⟩ := hp0
    cases rest with
    | nil =>
      dsimp only [mkDot16Pairs, List.map, List.sum_cons, List.sum_nil, add_zero]
      have hmul := exactVal_fbin_mul_f32 (m := fmaMod) rfl rfl hrah hrbh hfah hfbh
      have hfma := exactVal_ffma_f32 (m := fmaMod) rfl rfl hral hrbl hmul hfal hfbl rfl
      rw [hfma]; congr 2; exact congrArg (fun x : 𝕜 => (x : ExtReal 𝕜)) (by ring)
    | cons p2 rest2 =>
      have ih' := ih (List.cons_ne_nil p2 rest2) (fun q hq => hpairs q (List.mem_cons_of_mem _ hq))
      dsimp only [mkDot16Pairs]
      have h1 := exactVal_ffma_f32 (m := fmaMod) rfl rfl hral hrbl ih' hfal hfbl rfl
      have h2 := exactVal_ffma_f32 (m := fmaMod) rfl rfl hrah hrbh h1 hfah hfbh rfl
      rw [h2]; congr 2
      simp only [List.map_cons, List.sum_cons]
      exact congrArg (fun x : 𝕜 => (x : ExtReal 𝕜)) (by ring)

private theorem sum_pairs_eq_range128 (f : Nat → 𝕜) :
    let cols : List Nat := (pairsW0.map fun p => p.2.2)
    let blkSum (k : Nat) : 𝕜 := ((cols.drop (8 * k)).take 8 |>.map fun c => f c + f (c + 1)).sum
    ((blkSum 0 + blkSum 1) + (blkSum 2 + blkSum 3)) + ((blkSum 4 + blkSum 5) + (blkSum 6 + blkSum 7)) =
      ∑ col ∈ Finset.range 128, f col := by
  intro cols blkSum
  have hcol_list : cols =
      [70, 68, 66, 64, 6, 4, 2, 0,
       102, 100, 98, 96, 38, 36, 34, 32,
       86, 84, 82, 80, 22, 20, 18, 16,
       118, 116, 114, 112, 54, 52, 50, 48,
       78, 76, 74, 72, 14, 12, 10, 8,
       110, 108, 106, 104, 46, 44, 42, 40,
       94, 92, 90, 88, 30, 28, 26, 24,
       126, 124, 122, 120, 62, 60, 58, 56] := rfl
  have hgrp : ∀ a : Nat,
      (f (a + 6) + f (a + 7)) + ((f (a + 4) + f (a + 5)) + ((f (a + 2) + f (a + 3)) + (f a + f (a + 1)))) =
      ∑ c ∈ Finset.range 8, f (a + c) := fun a => by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  have h8x8 : ∀ off : Nat,
      ∑ m ∈ Finset.range 8, ∑ c ∈ Finset.range 8, f (off + 8 * m + c) = ∑ k ∈ Finset.range 64, f (off + k) := fun off => by
    have hgo : ∀ n : Nat, ∑ m ∈ Finset.range n, ∑ c ∈ Finset.range 8, f (off + 8 * m + c) = ∑ k ∈ Finset.range (8 * n), f (off + k) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, show 8 * (n + 1) = 8 * n + 8 by omega, Finset.sum_range_add]
        simp only [Nat.add_assoc]
    exact hgo 8
  have h128 : ∑ col ∈ Finset.range 128, f col =
      (∑ m ∈ Finset.range 8, ∑ c ∈ Finset.range 8, f (0 + 8 * m + c)) +
      (∑ m ∈ Finset.range 8, ∑ c ∈ Finset.range 8, f (64 + 8 * m + c)) := by
    rw [h8x8 0, h8x8 64, show (128 : Nat) = 64 + 64 from rfl, Finset.sum_range_add]
    simp only [Nat.zero_add]
  rw [h128]
  dsimp only [blkSum]
  rw [hcol_list]
  simp only [List.drop, List.take, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h0  := hgrp 0;  have h8  := hgrp 8;  have h16 := hgrp 16; have h24 := hgrp 24
  have h32 := hgrp 32; have h40 := hgrp 40; have h48 := hgrp 48; have h56 := hgrp 56
  have h64 := hgrp 64; have h72 := hgrp 72; have h80 := hgrp 80; have h88 := hgrp 88
  have h96 := hgrp 96; have h104 := hgrp 104; have h112 := hgrp 112; have h120 := hgrp 120
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.add_zero] at h0 h8 h16 h24 h32 h40 h48 h56 h64 h72 h80 h88 h96 h104 h112 h120 ⊢
  linarith

private theorem pairsW1_cols_eq : (pairsW1.map fun p => p.2.2) = (pairsW0.map fun p => p.2.2) := rfl

private theorem eval_write_val
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t j : Nat}
    (cf : CoreFacts L M₀ sz i)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < sz.B) (hcz : cid.z < sz.H) (ht : t < 256)
    (hrow_ge : 64 * cid.x < sz.seqlen_q ⟨cid.y, hcy⟩)
    (ht_mod : t % 8 = 0) (hj : j < 2)
    (hbase : ∀ v : Var, v ≠ .iter 0 → isCallTableVar v = false → isThreadLocalSreg v = false →
      env v = cutIterEnv cuts L cid t none 0 v) :
    let b : Fin sz.B := ⟨cid.y, hcy⟩
    let h : Fin sz.H := ⟨cid.z, hcz⟩
    let row : Nat := 64 * cid.x + 32 * j + t / 8
    exactVal env M₀ (summary.writes[j]'(by simp [summary]; omega)).value =
      some (.num .fp32 (((∑ col ∈ Finset.range 128, rowColVal b h i.dout row col * rowColVal b h i.o row col : 𝕜) : ExtReal 𝕜))) := by
  intro b h row
  obtain ⟨batDo, batO, hb0, hb1, hatDo0, hatO0, hatDo1, hatO1⟩ := eval_atoms_all cf hbase hcx hcy hcz ht
  obtain ⟨vp, hvp_ld, hvp_fp⟩ := cf.hp_drop
  have hp372 : exactVal env M₀ (.var (.param 372 .w32)) = some vp := by
    rw [exactVal_var, hbase _ (by decide) rfl rfl]; simp [cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, hvp_ld]
  have hcol_props : ∀ col ∈ (pairsW0.map fun p => p.2.2), col < 128 ∧ col % 2 = 0 := by
    have hall : (pairsW0.all fun p => decide (p.2.2 < 128 ∧ p.2.2 % 2 = 0)) = true := by decide
    intro col hmem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
    exact of_decide_eq_true (List.all_eq_true.mp hall p hp)
  have heval_full : ∀ (rowOff : Nat) (hroff : rowOff = 0 ∨ rowOff = 32)
      (ps : List (SymTerm × SymTerm × Nat)) (atDo atO : List (SymTerm × Nat)),
      ps.length = 64 →
      (ps.map fun p => p.2.2) = (pairsW0.map fun p => p.2.2) →
      (ps.all fun (ta, tb, col) => checkSelpLoad rowOff col atDo ta && checkSelpLoad rowOff col atO tb) = true →
      (∀ p ∈ atDo, exactVal env M₀ p.1 = some (.int (
        (match p.2 with
         | 0 => paramInt L 472 .w64
         | 1 => 2 * ((64 * cid.x : Nat) : ℤ) * paramInt L 536 .w64
         | 2 => 2 * (cid.z : ℤ) * paramInt L 544 .w64
         | 3 => 2 * ((rowOff + t / 8 : Nat) : ℤ) * paramInt L 536 .w64
         | _ => 2 * batDo) % 2 ^ 64))) →
      (∀ p ∈ atO, exactVal env M₀ p.1 = some (.int (
        (match p.2 with
         | 0 => paramInt L 112 .w64
         | 1 => 2 * ((64 * cid.x : Nat) : ℤ) * paramInt L 136 .w64
         | 2 => 2 * (cid.z : ℤ) * paramInt L 144 .w64
         | 3 => 2 * ((rowOff + t / 8 : Nat) : ℤ) * paramInt L 136 .w64
         | _ => 2 * batO) % 2 ^ 64))) →
      exactVal env M₀ (mkFullValue ps) =
        some (.num .fp32 (((∑ col ∈ Finset.range 128,
          rowColVal b h i.dout (64 * cid.x + rowOff + t / 8) col *
          rowColVal b h i.o (64 * cid.x + rowOff + t / 8) col : 𝕜) : ExtReal 𝕜))) := by
    intro rowOff hroff ps atDo atO hlen hcols hall hatDo hatO
    have hpair_ev : ∀ p ∈ ps,
        (∃ r, exactVal env M₀ (mkLo p.1) = some r ∧ FP.ofVal .fp32 r = some ((rowColVal b h i.dout (64 * cid.x + rowOff + t / 8) p.2.2 : 𝕜) : ExtReal 𝕜)) ∧
        (∃ r, exactVal env M₀ (mkHi p.1) = some r ∧ FP.ofVal .fp32 r = some ((rowColVal b h i.dout (64 * cid.x + rowOff + t / 8) (p.2.2 + 1) : 𝕜) : ExtReal 𝕜)) ∧
        (∃ r, exactVal env M₀ (mkLo p.2.1) = some r ∧ FP.ofVal .fp32 r = some ((rowColVal b h i.o (64 * cid.x + rowOff + t / 8) p.2.2 : 𝕜) : ExtReal 𝕜)) ∧
        (∃ r, exactVal env M₀ (mkHi p.2.1) = some r ∧ FP.ofVal .fp32 r = some ((rowColVal b h i.o (64 * cid.x + rowOff + t / 8) (p.2.2 + 1) : 𝕜) : ExtReal 𝕜)) := by
      intro p hp
      have hchk := List.all_eq_true.mp hall p hp
      simp only [Bool.and_eq_true] at hchk
      have hcmem : p.2.2 ∈ (pairsW0.map fun q => q.2.2) := by
        rw [← hcols]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
      obtain ⟨hclt, hcev⟩ := hcol_props p.2.2 hcmem
      have hdo := eval_of_checkSelpLoad (isDout := true) (bat := batDo) cf hbase hcx hcy hcz ht ht_mod hrow_ge hroff hclt hcev
        (fun hz => (hb0 hz).1) (fun hne => by obtain ⟨cu0, hl0, h0, hlt, hd, _⟩ := hb1 hne; exact ⟨cu0, hl0, h0, hlt, hd⟩) hatDo hchk.1
      have ho := eval_of_checkSelpLoad (isDout := false) (bat := batO) cf hbase hcx hcy hcz ht ht_mod hrow_ge hroff hclt hcev
        (fun hz => (hb0 hz).2) (fun hne => by obtain ⟨cu0, hl0, h0, hlt, _, ho⟩ := hb1 hne; exact ⟨cu0, hl0, h0, hlt, ho⟩) hatO hchk.2
      exact ⟨hdo.1, hdo.2, ho.1, ho.2⟩
    have hblk : ∀ k : Nat, k < 8 →
        let sl := (ps.drop (8 * k)).take 8
        exactVal env M₀ (mkDot16Pairs sl) =
          some (.num .fp32 (((((pairsW0.map fun p => p.2.2).drop (8 * k)).take 8 |>.map fun c =>
            rowColVal b h i.dout (64 * cid.x + rowOff + t / 8) c * rowColVal b h i.o (64 * cid.x + rowOff + t / 8) c +
            rowColVal b h i.dout (64 * cid.x + rowOff + t / 8) (c + 1) * rowColVal b h i.o (64 * cid.x + rowOff + t / 8) (c + 1)).sum : 𝕜) : ExtReal 𝕜)) := by
      intro k hk sl
      have hsl_ne : sl ≠ [] := by
        intro hemp
        have h1 : sl.length = 0 := by rw [hemp]; rfl
        simp only [sl, List.length_take, List.length_drop, hlen] at h1
        omega
      have hsl_sub : ∀ p ∈ sl, p ∈ ps := fun p hp => List.mem_of_mem_drop (List.mem_of_mem_take hp)
      have hev := eval_mkDot16Pairs sl hsl_ne (fun p hp => hpair_ev p (hsl_sub p hp))
      rw [hev]; congr 3
      dsimp only [sl]
      rw [← hcols, List.map_take, List.map_drop, List.map_take, List.map_drop, List.map_map]
      rfl
    have b0 := hblk 0 (by decide); have b1 := hblk 1 (by decide)
    have b2 := hblk 2 (by decide); have b3 := hblk 3 (by decide)
    have b4 := hblk 4 (by decide); have b5 := hblk 5 (by decide)
    have b6 := hblk 6 (by decide); have b7 := hblk 7 (by decide)
    have a01 := exactVal_fbin_add_f32 (m := fmaMod) rfl b0 b1 rfl rfl
    have a23 := exactVal_fbin_add_f32 (m := fmaMod) rfl b2 b3 rfl rfl
    have a45 := exactVal_fbin_add_f32 (m := fmaMod) rfl b4 b5 rfl rfl
    have a67 := exactVal_fbin_add_f32 (m := fmaMod) rfl b6 b7 rfl rfl
    have aL  := exactVal_fbin_add_f32 (m := fmaMod) rfl a01 a23 rfl rfl
    have aR  := exactVal_fbin_add_f32 (m := fmaMod) rfl a45 a67 rfl rfl
    have aT  := exactVal_fbin_add_f32 (m := fmaMod) rfl aL aR rfl rfl
    have hfin := exactVal_fbin_mul_f32 (m := fmaMod) rfl rfl hp372 aT hvp_fp rfl
    dsimp only [mkFullValue]
    rw [hfin, one_mul]
    congr 2
    exact congrArg (fun x : 𝕜 => (x : ExtReal 𝕜))
      (sum_pairs_eq_range128 (fun c => rowColVal b h i.dout (64 * cid.x + rowOff + t / 8) c * rowColVal b h i.o (64 * cid.x + rowOff + t / 8) c))
  rcases j with _ | _ | j
  · have hok := w0_table_ok; simp only [Bool.and_eq_true] at hok
    change exactVal env M₀ w_0.value = _
    rw [symEq_eq hok.1]
    simpa [row] using heval_full 0 (Or.inl rfl) pairsW0 doAtomsW0 oAtomsW0 rfl rfl hok.2 (by simpa using hatDo0) (by simpa using hatO0)
  · have hok := w1_table_ok; simp only [Bool.and_eq_true] at hok
    change exactVal env M₀ w_1.value = _
    rw [symEq_eq hok.1]
    simpa [row] using heval_full 32 (Or.inr rfl) pairsW1 doAtomsW1 oAtomsW1 rfl pairsW1_cols_eq hok.2 (by simpa using hatDo1) (by simpa using hatO1)
  · omega

/-! ## 6. Top-Level Unconditional Decoupled Functional Correctness Theorem -/

set_option maxHeartbeats 2000000 in
/-- Standalone, decoupled, release-clean (`ProofCore`-only, zero `Structural/`, zero `Numerics/`)
unconditional Functional Correctness (`summary.AllFinalValues`) for
  `FA-2/flash_bwd_dot_do_o_kernel` (`sm100_eb7de73db1`, sm100, `Clear_dQaccum = true`). -/
theorem final_values :
    summary.AllFinalValues (memSpec (𝕜 := 𝕜)) := by
  intro j hj L M₀ sz s i cuts env _hsafe hL hM hcells hspec hpre _hcuts cid t iter
    hgrid hiter hguard hbase _hruns layout hlay view hview idx hidx
  have hj_lim : j < 34 := by simpa [summary] using hj
  have cf := extract_coreFacts hL hM hcells hspec hpre (Nat.zero_lt_of_lt hgrid.1)
  by_cases hj2 : j < 2
  · have hcx_lt : cid.x < L.nctaid.x := hgrid.1
    have hcy_lt : cid.y < sz.B := by rw [← cf.hgy]; exact hgrid.2.1
    have hcz_lt : cid.z < sz.H := by rw [← cf.hgz]; exact hgrid.2.2.1
    have ht_lt : t < 256 := by simpa [show summary.ntid = 256 from rfl] using hgrid.2.2.2
    have hw_meta : (summary.writes[j]'hj).loop = none ∧
        (summary.writes[j]'hj).guard = t_9 ∧
        (summary.writes[j]'hj).elem.view = 0 ∧
        (summary.writes[j]'hj).span = 1 := by
      rcases j with _ | _ | j <;> first | (exact ⟨rfl, rfl, rfl, rfl⟩) | omega
    have hiter0 : iter = 0 := by rw [hw_meta.1] at hiter; exact hiter
    subst hiter0
    rw [hw_meta.1] at hguard hbase hidx
    rw [hw_meta.2.1] at hguard
    obtain ⟨hrow_ge, ht_mod⟩ := write_guard_facts cf hcx_lt hcy_lt hcz_lt ht_lt hguard
    have hidx_eq := write_indices_at (cuts := cuts) (L := L) (M₀ := M₀) cf hcx_lt hcy_lt hcz_lt ht_lt hj2
    dsimp only [ViewElem.indicesAt] at hidx; rw [hidx_eq] at hidx; cases hidx
    have hbase' : ∀ v : Var, v ≠ .iter 0 → isCallTableVar v = false → isThreadLocalSreg v = false →
        env v = cutIterEnv cuts L cid t none 0 v := by
      intro v hne hv _
      rw [hbase v hv]
      exact writeBaseEnv_eq_cutIterEnv_of_ne_iter0 hne
    have hpv := eval_write_val cf hcx_lt hcy_lt hcz_lt ht_lt hrow_ge ht_mod hj2 hbase'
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
  · -- `2 ≤ j < 34`: `dq_accum` zero-clearing writes (`view = 1`, `span = 1`, `loop = none`, `value = .const 0`)
    have hall_clr : ((List.range 32).all fun d =>
        match summary.writes[d + 2]? with
        | some w => w.elem.view == 1 && w.span == 1 && w.loop.isNone && symEq w.value (.const 0)
        | none => false) = true := by decide
    have hd_lt : j - 2 < 32 := by omega
    have hclr := List.all_eq_true.mp hall_clr (j - 2) (List.mem_range.mpr hd_lt)
    have hj_eq : j - 2 + 2 = j := by omega
    rw [hj_eq, List.getElem?_eq_getElem hj] at hclr
    simp only [Bool.and_eq_true, beq_iff_eq] at hclr
    have hw_vw : (summary.writes[j]'hj).elem.view = 1 := hclr.1.1.1
    have hw_sp : (summary.writes[j]'hj).span = 1 := hclr.1.1.2
    have hw_val : (summary.writes[j]'hj).value = .const 0 := symEq_eq hclr.2
    refine ⟨.int 0, by rw [hw_val]; exact exactVal_const env M₀ 0, ?_⟩
    intro k hk e _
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
    refine ⟨.int 0, valElementOf_span1 (.int 0), fun f_l _ p target hev => ?_⟩
    rcases e with ⟨be, ie, he', de, ⟨⟩⟩
    dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_bwd_dot_do_o_kernel_spec,
      Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
      Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, cast_eq] at hev ⊢
    rw [htarget_fp32 _ p target hev, cf.h_cl_in]
    simp only [↓reduceIte, Spec.Lowering.srcValue_real]
    exact srcValue_same_float_ofVal FP.ofVal_fp32_int_zero rfl

end Helpers
#print axioms final_values

end FA_2.flash_bwd_dot_do_o_kernel.sm100_eb7de73db1.Functional
