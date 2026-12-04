import FA2.flash_bwd_convert_dq_kernel.sm100_92dafa3090.Internal.Functional.Summary
import Reconstruct.FinalValue

/-!
# Standalone, Decoupled, Release-Clean Functional Proof (`FinalValues`) for
`flash_bwd_convert_dq_kernel` (`sm100_92dafa3090`, sm100)

Pure `ProofCore`-only (zero `Structural/`, zero `Numerics/`, zero `Check`, zero `ErrorBound`,
zero SMT, zero `sorryAx`, zero `native_decide`) functional correctness proof establishing that
all 8 global stores (`w_0..w_7`) of `flash_bwd_convert_dq_kernel` (`sm100_92dafa3090`) evaluate in exact
PTX semantics (`exactVal`) to `(flash_bwd_convert_dq_kernel_spec).f_math`:

`dq[b, i, h, d] = scale_softmax_rp_dropout * ∑ s : Fin Nsplit, dq_accum[s, b, i, h, d]`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.Numerics
open PtxSem.Symbolic.Reconstruct.FinalValue
open _ZN5flash27flash_bwd_convert_dq_kernelI23Flash_bwd_kernel_traitsILi128ELi64ELi128ELi8ELi2ELi4ELi2ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi8ES3_EEEEvNS_16Flash_bwd_paramsEi
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template
  (flash_bwd_convert_dq_kernel_spec dqAccumRow dqAccumCol)

namespace FA_2.flash_bwd_convert_dq_kernel.sm100_92dafa3090.Functional

private def asNumerics : KernelNumericsSummary :=
  { ntid := summary.ntid, inputViews := [], inputRanges := [], floatParams := [],
    intParams := [], sregRanges := [],
    readDefs := summary.readDefs, familyDefs := summary.familyDefs,
    wgDefs := summary.wgDefs, folds := summary.folds, writes := [] }

private theorem exactDefsRun_asNumerics {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (h : summary.ExactDefsRun env M₀) : asNumerics.ExactDefsRun env M₀ := by
  refine ⟨h.1, h.2.1, fun f hf hth t => ?_, h.2.2.2⟩
  have hd : f.depth = 0 := by
    have hall : (summary.folds.all fun f => f.depth == 0) = true := rfl
    exact beq_iff_eq.mp (List.all_eq_true.mp hall f hf)
  have hf' := h.2.2.1 f hf hth t
  rw [hd] at hf' ⊢
  exact hf'

/-! ## 1. Pure Finite Swizzle & `dq_accum` Read/Write Bijection (Kernel-Checked `by decide`) -/

private def t41Val (tid : Nat) : Nat :=
  let t29 := tid <<< 3
  let t40 := ((t29 &&& 504) ^^^ (tid &&& 56)) ||| (t29 &&& 7680)
  t40 + t40

private def swizInvNat (x : Nat) : Nat :=
  let b (k : Nat) : Nat := (x >>> k) &&& 1
  let b7 := b 7
  let b8 := b 8
  (b 2) ^^^ (b 3 <<< 1) ^^^ (b7 <<< 2) ^^^ (b8 <<< 3) ^^^ (b 6 <<< 4) ^^^
    (b 11 <<< 5) ^^^ ((b 4 ^^^ b7) <<< 6) ^^^ ((b 5 ^^^ b8) <<< 7) ^^^ (b 10 <<< 8)

private def swizFwdNat (c0 c4 s : Nat) : Nat :=
  c0 + (s &&& 3) * 4 + ((s >>> 2) &&& 3) * 128 + ((s >>> 4) &&& 1) * c4 +
    ((s >>> 5) &&& 1) * 2048 + ((s >>> 8) &&& 1) * 1024 +
    ((((s >>> 2) + (s >>> 6)) &&& 1) * 16) + ((((s >>> 3) + (s >>> 7)) &&& 1) * 32)

private def readRowBase (q t : Nat) : Nat :=
  let w := (8 * q + t / 32) % 64
  (t % 32) / 4 + ((w % 32) / 16) * 8 + ((w % 8) % 2) * 16 + (w / 32) * 32

private def readColVal (q g t : Nat) : Nat :=
  let w := (8 * q + t / 32) % 16
  w / 8 + ((t % 32) % 4) * 2 + ((w % 8) / 2) * 8 + 32 * g

private def dqAccumRowLocal (i d : Nat) : Nat :=
  (i / 16) % 2 + 2 * ((d / 8) % 4) + 8 * (d % 2) + 16 * ((i / 8) % 2) + 32 * (i / 32)

private def dqAccumColLocal (i d : Nat) : Nat :=
  4 * (i % 8) + (d / 2) % 4 + 32 * (d / 32)

private theorem dqAccum_bijection :
    ((List.range 8).all fun q =>
      (List.range 4).all fun g =>
        (List.range 256).all fun t =>
          let i := readRowBase q t
          let d := readColVal q g t
          decide (i < 64 ∧ d < 128 ∧
                  dqAccumRowLocal i d = 8 * q + t / 32 ∧
                  dqAccumColLocal i d = 32 * g + t % 32)) = true := by decide

private def prodQG (site p' : Nat) : (Nat × Nat) × (Nat × Nat) :=
  match site, p' with
  | 270, 0 => ((0, 0), (1, 0))
  | 270, _ => ((2, 0), (3, 0))
  | 273, 0 => ((0, 1), (1, 1))
  | 273, _ => ((2, 1), (3, 1))
  | 279, 0 => ((0, 2), (1, 2))
  | 279, _ => ((2, 2), (3, 2))
  | 281, 0 => ((0, 3), (1, 3))
  | 281, _ => ((2, 3), (3, 3))
  | 275, 0 => ((4, 0), (5, 0))
  | 275, _ => ((6, 0), (7, 0))
  | 277, 0 => ((4, 1), (5, 1))
  | 277, _ => ((6, 1), (7, 1))
  | 283, 0 => ((4, 2), (5, 2))
  | 283, _ => ((6, 2), (7, 2))
  | _,   0 => ((4, 3), (5, 3))
  | _,   _ => ((6, 3), (7, 3))

private def foldReg (q g : Nat) : Nat :=
  match g, q with
  | 0, 0 => 312 | 0, 1 => 311 | 0, 2 => 310 | 0, 3 => 309
  | 0, 4 => 308 | 0, 5 => 307 | 0, 6 => 306 | 0, _ => 305
  | 1, 0 => 304 | 1, 1 => 303 | 1, 2 => 302 | 1, 3 => 301
  | 1, 4 => 300 | 1, 5 => 299 | 1, 6 => 298 | 1, _ => 297
  | 2, 0 => 296 | 2, 1 => 295 | 2, 2 => 294 | 2, 3 => 293
  | 2, 4 => 292 | 2, 5 => 291 | 2, 6 => 290 | 2, _ => 289
  | _, 0 => 288 | _, 1 => 287 | _, 2 => 286 | _, 3 => 285
  | _, 4 => 284 | _, 5 => 283 | _, 6 => 282 | _, _ => 281

private def writeRowOff (j : Nat) : Nat := if j < 4 then 0 else 32
private def writeColOff (j : Nat) : Nat :=
  match j % 4 with
  | 0 => 0
  | 1 => 4
  | 2 => 64
  | _ => 68

private def swizBranchHit (a x c0 c4 : Nat) : Bool :=
  let s := swizInvNat x
  decide (s < 512 ∧ swizFwdNat c0 c4 s == a)

private def checkW01Half (p add4 tid : Nat) : Bool :=
  let a := t41Val tid + p * 8 + add4
  let m0 := swizBranchHit a a 0 576
  let m1 := swizBranchHit a (a ^^^ 64) 64 448
  let wRow := tid / 8
  let wCol := (tid % 8) * 8 + p * 4 + (if add4 == 0 then 0 else 2)
  let s0 := swizInvNat a
  let s1 := swizInvNat (a ^^^ 64)
  (m0 != m1) &&
  if m0 then
    let ((ql, gl), (qh, gh)) := prodQG 270 ((s0 >>> 8) &&& 1)
    let pt := s0 &&& 255
    decide (pt < 256 ∧ readRowBase ql pt = wRow ∧ readColVal ql gl pt = wCol ∧
            readRowBase qh pt = wRow ∧ readColVal qh gh pt = wCol + 1)
  else
    let ((ql, gl), (qh, gh)) := prodQG 273 ((s1 >>> 8) &&& 1)
    let pt := s1 &&& 255
    decide (pt < 256 ∧ readRowBase ql pt = wRow ∧ readColVal ql gl pt = wCol ∧
            readRowBase qh pt = wRow ∧ readColVal qh gh pt = wCol + 1)

private def checkW23Half (p add4 tid : Nat) : Bool :=
  let a := t41Val tid + 8192 + p * 8 + add4
  let m0 := swizBranchHit a (a - 8192) 8192 576
  let m1 := swizBranchHit a (a ^^^ 8256) 8256 448
  let wRow := tid / 8
  let wCol := 64 + (tid % 8) * 8 + p * 4 + (if add4 == 0 then 0 else 2)
  let s0 := swizInvNat (a - 8192)
  let s1 := swizInvNat (a ^^^ 8256)
  decide (8192 ≤ a) && (m0 != m1) &&
  if m0 then
    let ((ql, gl), (qh, gh)) := prodQG 279 ((s0 >>> 8) &&& 1)
    let pt := s0 &&& 255
    decide (pt < 256 ∧ readRowBase ql pt = wRow ∧ readColVal ql gl pt = wCol ∧
            readRowBase qh pt = wRow ∧ readColVal qh gh pt = wCol + 1)
  else
    let ((ql, gl), (qh, gh)) := prodQG 281 ((s1 >>> 8) &&& 1)
    let pt := s1 &&& 255
    decide (pt < 256 ∧ readRowBase ql pt = wRow ∧ readColVal ql gl pt = wCol ∧
            readRowBase qh pt = wRow ∧ readColVal qh gh pt = wCol + 1)

private def subU64Nat (a c : Nat) : Nat :=
  if c ≤ a then a - c else (2 ^ 64 + a - c) % 2 ^ 64

private def checkW47Half (p0 p1 add4 tid : Nat) : Bool :=
  let a := t41Val tid + p0 * 8 + 4096 + p1 * 8192 + add4
  let x0 := subU64Nat a 4096
  let x1 := a ^^^ 4160
  let x2 := subU64Nat a 8192
  let x3 := a ^^^ 8256
  let x4 := subU64Nat a 12288
  let x5 := a ^^^ 12352
  let m0 := swizBranchHit a (x0 % 2 ^ 32) 4096 576
  let m1 := swizBranchHit a x1 4160 448
  let m2 := swizBranchHit a (x2 % 2 ^ 32) 8192 576
  let m3 := swizBranchHit a x3 8256 448
  let m4 := swizBranchHit a (x4 % 2 ^ 32) 12288 576
  let m5 := swizBranchHit a x5 12352 448
  let wRow := 32 + tid / 8
  let wCol := p1 * 64 + (tid % 8) * 8 + p0 * 4 + (if add4 == 0 then 0 else 2)
  let checkHit (site s : Nat) : Bool :=
    let ((ql, gl), (qh, gh)) := prodQG site ((s >>> 8) &&& 1)
    let pt := s &&& 255
    decide (pt < 256 ∧ readRowBase ql pt = wRow ∧ readColVal ql gl pt = wCol ∧
            readRowBase qh pt = wRow ∧ readColVal qh gh pt = wCol + 1)
  (m0 && !m1 && !m2 && !m3 && !m4 && !m5 && checkHit 275 (swizInvNat (x0 % 2 ^ 32))) ||
  (!m0 && m1 && !m2 && !m3 && !m4 && !m5 && checkHit 277 (swizInvNat x1)) ||
  (!m0 && !m1 && m2 && !m3 && !m4 && !m5 && checkHit 279 (swizInvNat (x2 % 2 ^ 32))) ||
  (!m0 && !m1 && !m2 && m3 && !m4 && !m5 && checkHit 281 (swizInvNat x3)) ||
  (!m0 && !m1 && !m2 && !m3 && m4 && !m5 && checkHit 283 (swizInvNat (x4 % 2 ^ 32))) ||
  (!m0 && !m1 && !m2 && !m3 && !m4 && m5 && checkHit 285 (swizInvNat x5))

private theorem w01_check_all :
    ((List.range 2).all fun p =>
      ([0, 4].all fun add4 =>
        (List.range 256).all fun tid => checkW01Half p add4 tid)) = true := by decide

private theorem w23_check_all :
    ((List.range 2).all fun p =>
      ([0, 4].all fun add4 =>
        (List.range 256).all fun tid => checkW23Half p add4 tid)) = true := by decide

private theorem w47_check_all :
    ((List.range 2).all fun p0 =>
      (List.range 2).all fun p1 =>
        ([0, 4].all fun add4 =>
          (List.range 256).all fun tid => checkW47Half p0 p1 add4 tid)) = true := by decide

private theorem t41_lt : ((List.range 256).all fun tid => decide (t41Val tid < 4096)) = true := by decide

/-! ## 2. General Exact-Value Integer & Bitwise Combinators -/

section Helpers
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem exactVal_of_evalInt_noMath {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {z : ℤ} (hnm : noMathOps x = true) (h : evalInt env M₀ x = some z) :
    exactVal env M₀ x = some (.int z) := by
  rw [exactVal, readExp_of_noMathOps hnm]; exact evalVal_of_evalInt h

private theorem evalInt_of_exactVal_noMath {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {z : ℤ} (hnm : noMathOps x = true) (h : exactVal env M₀ x = some (.int z)) :
    evalInt env M₀ x = some z := by
  rw [exactVal, readExp_of_noMathOps hnm] at h; simp [evalInt, h]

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

private theorem toSigned_of_lt {w : Width} {x : ℤ} (hx : x < 2 ^ (w.bits - 1)) :
    toSigned w x = x := by
  unfold toSigned; split_ifs with h <;> [omega; rfl]

private theorem toSigned_w64_mod (x : ℤ) :
    toSigned .w64 x % 2 ^ 64 = x % 2 ^ 64 := by
  unfold toSigned; split_ifs
  · rw [show x - 2 ^ Width.w64.bits = x + (-1) * 2 ^ 64 by simp [Width.bits]; ring, Int.add_mul_emod_self_right]
  · rfl

private theorem eval_t41_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {tid : Nat}
    (htid : env .tid = some (.int tid)) (hlt : tid < 256) :
    exactVal env M₀ t_41 = some (.int (t41Val tid : ℤ)) := by
  have hok : ((List.range 256).all fun t =>
      evalPureIntOver (fun v => if v == .tid then some (t : ℤ) else none) (fun _ => none) t_41
        == some (t41Val t : ℤ)) = true := by decide
  have ht := beq_iff_eq.mp (List.all_eq_true.mp hok tid (List.mem_range.mpr hlt))
  exact exactVal_of_evalPureIntOver
    (fun v z hv => by split_ifs at hv with h; cases hv; rw [beq_iff_eq.mp h]; exact htid)
    (fun _ _ h => by cases h) ht

private theorem exactVal_shr_u32_c {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {xv k : Nat} (hx : exactVal env M₀ x = some (.int xv)) (hk : k < 32) :
    exactVal env M₀ (.app2 (.shr { basic := .u, width := .w32 }) x (.const k)) =
      some (.int (((xv >>> k) % 2 ^ 32 : Nat) : ℤ)) := by
  refine exactVal_app2_int rfl hx (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, Width.bits, ITy.read]
  simp only [reduceCtorEq, ↓reduceIte, Int.toNat_natCast, Nat.min_eq_left (by omega : k ≤ 32)]
  congr 1; rw [Nat.shiftRight_eq_div_pow]; push_cast; rfl

private theorem exactVal_and_u32_c {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {xv m : Nat} (hx : exactVal env M₀ x = some (.int xv))
    (hxv : xv < 2 ^ 32) (hm : m < 2 ^ 32) :
    exactVal env M₀ (.app2 (.ibin .and { basic := .u, width := .w32 }) x (.const m)) =
      some (.int ((xv &&& m : Nat) : ℤ)) := by
  refine exactVal_app2_int rfl hx (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, Option.map]
  simp only [reduceCtorEq, ↓reduceIte]
  congr 1
  have h1 : (xv : ℤ) % 2 ^ 32 = (xv : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hxv)
  have h2 : (m : ℤ) % 2 ^ 32 = (m : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hm)
  have h3 : xv &&& m < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left hxv
  rw [h1, h2, Int.toNat_natCast, Int.toNat_natCast]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast h3)

private theorem exactVal_shl_u32_c {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {v : Nat} (hx : exactVal env M₀ x = some (.int v))
    (hv : v < 2) (k : Nat) (hk : k < 16) :
    exactVal env M₀ (.app2 (.shl { basic := .u, width := .w32 }) x (.const k)) =
      some (.int ((v <<< k : Nat) : ℤ)) := by
  refine exactVal_app2_int rfl hx (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, Width.bits]
  rw [Int.toNat_natCast, Nat.min_eq_left (by omega)]
  congr 1
  have hlt : v <<< k < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq]
    have hpow : 2 ^ k ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : v * 2 ^ k ≤ 1 * 2 ^ 15 := Nat.mul_le_mul (by omega) hpow
    omega
  rw [show ((v : ℤ) * (2 : ℤ) ^ k) = ((v <<< k : Nat) : ℤ) by rw [Nat.shiftLeft_eq]; push_cast; rfl]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hlt)

private theorem exactVal_xor_u32_n {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {t1 t2 : SymTerm} {v1 v2 : Nat}
    (h1 : v1 < 2 ^ 20) (h2 : v2 < 2 ^ 20)
    (ht1 : exactVal env M₀ t1 = some (.int v1))
    (ht2 : exactVal env M₀ t2 = some (.int v2)) :
    exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) t1 t2) =
      some (.int ((v1 ^^^ v2 : Nat) : ℤ)) := by
  refine exactVal_app2_int rfl ht1 ht2 ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, Option.map]
  simp only [reduceCtorEq, ↓reduceIte]
  congr 1
  have hm1 : (v1 : ℤ) % 2 ^ 32 = (v1 : ℤ) := by omega
  have hm2 : (v2 : ℤ) % 2 ^ 32 = (v2 : ℤ) := by omega
  have hlt : v1 ^^^ v2 < 2 ^ 20 := Nat.xor_lt_two_pow (n := 20) h1 h2
  rw [hm1, hm2, Int.toNat_natCast, Int.toNat_natCast]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)

private theorem exactVal_shr_u64_c {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {sv : Nat} (hx : exactVal env M₀ x = some (.int sv))
    (hsv : sv < 2 ^ 32) (k : Nat) (hk : k < 32) :
    exactVal env M₀ (.app2 (.shr { basic := .u, width := .w64 }) x (.const k)) =
      some (.int ((sv >>> k : Nat) : ℤ)) := by
  refine exactVal_app2_int rfl hx (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, Width.bits, ITy.read]
  simp only [reduceCtorEq, ↓reduceIte, Int.toNat_natCast, Nat.min_eq_left (by omega : k ≤ 64)]
  congr 1
  have hlt : sv >>> k < 2 ^ 32 := lt_of_le_of_lt (Nat.shiftRight_le sv k) hsv
  rw [show ((sv : ℤ) / (2 : ℤ) ^ k) = ((sv >>> k : Nat) : ℤ) by rw [Nat.shiftRight_eq_div_pow]; push_cast; rfl]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)

private theorem exactVal_and_w64_c {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {bas : Basic} {v m : Nat} (hv : v < 2 ^ 32) (hm : m < 2 ^ 32)
    (hx : exactVal env M₀ x = some (.int v)) :
    exactVal env M₀ (.app2 (.ibin .and { basic := bas, width := .w64 }) x (.const m)) =
      some (.int ((v &&& m : Nat) : ℤ)) := by
  refine exactVal_app2_int rfl hx (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Option.map]
  have hv_s : toSigned .w64 (v : ℤ) = (v : ℤ) := toSigned_of_lt (by simp [Width.bits]; omega)
  have hm_s : toSigned .w64 (m : ℤ) = (m : ℤ) := toSigned_of_lt (by simp [Width.bits]; omega)
  have h1 : (v : ℤ) % 2 ^ Width.w64.bits = (v : ℤ) := by simp [Width.bits]; omega
  have h2 : (m : ℤ) % 2 ^ Width.w64.bits = (m : ℤ) := by simp [Width.bits]; omega
  have h3 : v &&& m < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left hv
  have h4 : ((v &&& m : Nat) : ℤ) % 2 ^ Width.w64.bits = ((v &&& m : Nat) : ℤ) := by simp [Width.bits]; omega
  congr 1
  cases bas <;> simp only [reduceCtorEq, ↓reduceIte, hv_s, hm_s, h1, h2, Int.toNat_natCast, h4]

private theorem exactVal_mulLo_u64_c {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {v c : Nat} (hv : v < 2 ^ 31) (hc : c < 2 ^ 31)
    (hx : exactVal env M₀ x = some (.int v)) :
    exactVal env M₀ (.app2 (.ibin .mulLo { basic := .u, width := .w64 }) x (.const c)) =
      some (.int ((v * c : Nat) : ℤ)) := by
  refine exactVal_app2_int rfl hx (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map]
  simp only [reduceCtorEq, ↓reduceIte]
  congr 1
  have hlt : (v : ℤ) * (c : ℤ) < 2 ^ 64 := by nlinarith
  rw [show (v : ℤ) * (c : ℤ) = ((v * c : Nat) : ℤ) by push_cast; rfl]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)

private theorem exactVal_add_u64_n {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {t1 t2 : SymTerm} {v1 v2 : Nat} (h1 : v1 < 2 ^ 62) (h2 : v2 < 2 ^ 62)
    (ht1 : exactVal env M₀ t1 = some (.int v1))
    (ht2 : exactVal env M₀ t2 = some (.int v2)) :
    exactVal env M₀ (.app2 (.ibin .add { basic := .u, width := .w64 }) t1 t2) =
      some (.int ((v1 + v2 : Nat) : ℤ)) := by
  refine exactVal_app2_int rfl ht1 ht2 ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map]
  simp only [reduceCtorEq, ↓reduceIte]
  congr 1
  rw [show (v1 : ℤ) + (v2 : ℤ) = ((v1 + v2 : Nat) : ℤ) by push_cast; rfl]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)

private theorem exactVal_add_b32_n {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {t1 t2 : SymTerm} {v1 v2 : Nat} (h1 : v1 < 2 ^ 30) (h2 : v2 < 2 ^ 30)
    (ht1 : exactVal env M₀ t1 = some (.int v1))
    (ht2 : exactVal env M₀ t2 = some (.int v2)) :
    exactVal env M₀ (.app2 (.ibin .add { basic := .b, width := .w32 }) t1 t2) =
      some (.int ((v1 + v2 : Nat) : ℤ)) := by
  refine exactVal_app2_int rfl ht1 ht2 ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map]
  simp only [reduceCtorEq, ↓reduceIte]
  congr 1
  rw [show (v1 : ℤ) + (v2 : ℤ) = ((v1 + v2 : Nat) : ℤ) by push_cast; rfl]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)

private theorem exactVal_add_s32_const {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {v c : Nat} (hv : v < 2 ^ 30) (hc : c < 2 ^ 30)
    (hx : exactVal env M₀ x = some (.int v)) :
    exactVal env M₀ (.app2 (.ibin .add { basic := .s, width := .w32 }) x (.const c)) =
      some (.int ((v + c : Nat) : ℤ)) := by
  refine exactVal_app2_int rfl hx (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [↓reduceIte]
  rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega),
      toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
  congr 1; simp only [Width.bits]
  rw [show (v : ℤ) + (c : ℤ) = ((v + c : Nat) : ℤ) by push_cast; rfl]
  omega

private theorem exactVal_add_u32_4 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {v : Nat} (hv : v < 2 ^ 30)
    (hx : exactVal env M₀ x = some (.int v)) :
    exactVal env M₀ (.app2 (.ibin .add { basic := .u, width := .w32 }) x (.const 4)) =
      some (.int ((v + 4 : Nat) : ℤ)) := by
  refine exactVal_app2_int rfl hx (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map]
  simp only [reduceCtorEq, ↓reduceIte]
  congr 1
  rw [show (v : ℤ) + 4 = ((v + 4 : Nat) : ℤ) by push_cast; rfl]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)

private theorem exactVal_sub_u64_const {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {v c : Nat} (hv : v < 2 ^ 32) (hc : c < 2 ^ 32)
    (hx : exactVal env M₀ x = some (.int v)) :
    exactVal env M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) x (.const c)) =
      some (.int (subU64Nat v c : ℤ)) := by
  refine exactVal_app2_int rfl hx (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map]
  simp only [reduceCtorEq, ↓reduceIte]
  congr 1; unfold subU64Nat
  split_ifs with h
  · rw [show ((v - c : Nat) : ℤ) = (v : ℤ) - (c : ℤ) by omega]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · have h1 : ((v : ℤ) - (c : ℤ)) % (2 ^ 64 : ℤ) = ((2 ^ 64 + v - c : Nat) : ℤ) % (2 ^ 64 : ℤ) := by
      have : ((2 ^ 64 + v - c : Nat) : ℤ) = (v : ℤ) - (c : ℤ) + 1 * (2 ^ 64 : ℤ) := by omega
      rw [this, Int.add_mul_emod_self_right]
    rw [h1]; push_cast; rfl

private theorem exactVal_xor_u32_const {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {v c : Nat} (hv : v < 2 ^ 20) (hc : c < 2 ^ 20)
    (hx : exactVal env M₀ x = some (.int v)) :
    exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) x (.const c)) =
      some (.int ((v ^^^ c : Nat) : ℤ)) :=
  exactVal_xor_u32_n hv hc hx (exactVal_const _ _ _)

private theorem exactVal_and_u64_const {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {xv m : Nat} (hxv : xv < 2 ^ 32) (hm : m < 2 ^ 32)
    (hx : exactVal env M₀ x = some (.int xv)) :
    exactVal env M₀ (.app2 (.ibin .and { basic := .u, width := .w64 }) x (.const m)) =
      some (.int ((xv &&& m : Nat) : ℤ)) :=
  exactVal_and_w64_c (bas := .u) hxv hm hx

private theorem exactVal_shr_u64_8 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {sv : Nat} (hsv : sv < 512)
    (hx : exactVal env M₀ x = some (.int sv)) :
    exactVal env M₀ (.app2 (.shr { basic := .u, width := .w64 }) x (.const 8)) =
      some (.int ((sv >>> 8 : Nat) : ℤ)) :=
  exactVal_shr_u64_c hx (by omega) 8 (by decide)

private theorem swizInvNat_lt_512 (x : Nat) : swizInvNat x < 512 := by
  unfold swizInvNat
  have hb : ∀ k, ((x >>> k) &&& 1) < 2 := fun k => Nat.lt_succ_of_le Nat.and_le_right
  have hsh : ∀ a k : Nat, a < 2 → k ≤ 8 → a <<< k < 2 ^ 9 := by
    intro a k ha hk; rw [Nat.shiftLeft_eq]
    have hp : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hk
    have hm : a * 2 ^ k ≤ 1 * 2 ^ 8 := Nat.mul_le_mul (by omega) hp
    omega
  have hx1 := Nat.xor_lt_two_pow (n := 1) (hb 4) (hb 7)
  have hx2 := Nat.xor_lt_two_pow (n := 1) (hb 5) (hb 8)
  have c0 : ((x >>> 2) &&& 1) < 2 ^ 9 := lt_trans (hb 2) (by decide)
  have c1 := Nat.xor_lt_two_pow (n := 9) c0 (hsh _ 1 (hb 3) (by decide))
  have c2 := Nat.xor_lt_two_pow (n := 9) c1 (hsh _ 2 (hb 7) (by decide))
  have c3 := Nat.xor_lt_two_pow (n := 9) c2 (hsh _ 3 (hb 8) (by decide))
  have c4 := Nat.xor_lt_two_pow (n := 9) c3 (hsh _ 4 (hb 6) (by decide))
  have c5 := Nat.xor_lt_two_pow (n := 9) c4 (hsh _ 5 (hb 11) (by decide))
  have c6 := Nat.xor_lt_two_pow (n := 9) c5 (hsh _ 6 hx1 (by decide))
  have c7 := Nat.xor_lt_two_pow (n := 9) c6 (hsh _ 7 hx2 (by decide))
  exact Nat.xor_lt_two_pow (n := 9) c7 (hsh _ 8 (hb 10) (by decide))

private theorem shr_mod32_and1 (xv k : Nat) (hk : k < 32) :
    ((xv >>> k) % 2 ^ 32) &&& 1 = ((xv % 2 ^ 32) >>> k) &&& 1 := by
  simp only [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  have hmod2 : ((xv / 2 ^ k) % 2 ^ 32) % 2 = (xv / 2 ^ k) % 2 :=
    Nat.mod_mod_of_dvd _ (by decide)
  rw [hmod2]
  have hpow : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  have hsplit : xv = xv % 2 ^ 32 + 2 ^ k * (2 ^ (32 - k) * (xv / 2 ^ 32)) := by
    have h1 := Nat.mod_add_div xv (2 ^ 32); rw [← mul_assoc, ← hpow, h1]
  have hdiv : xv / 2 ^ k = (xv % 2 ^ 32) / 2 ^ k + 2 ^ (32 - k) * (xv / 2 ^ 32) := by
    conv_lhs => rw [hsplit]
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
  rw [hdiv]
  have hdvd : 2 ∣ 2 ^ (32 - k) := by
    have hge : 1 ≤ 32 - k := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hge
    rw [hm, Nat.pow_succ]; exact ⟨2 ^ m, by ring⟩
  obtain ⟨c, hc⟩ := hdvd
  rw [hc, mul_assoc, Nat.add_mul_mod_self_left]

private theorem exactVal_swizInv_u64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {xv : Nat} (hx : exactVal env M₀ x = some (.int xv)) :
    let b7 := SymTerm.app2 (.ibin .and { basic := .u, width := .w32 }) (SymTerm.app2 (.shr { basic := .u, width := .w32 }) x (.const 7)) (.const 1)
    let b8 := SymTerm.app2 (.ibin .and { basic := .u, width := .w32 }) (SymTerm.app2 (.shr { basic := .u, width := .w32 }) x (.const 8)) (.const 1)
    let invTerm :=
      SymTerm.app2 (.ibin .xor { basic := .u, width := .w32 })
        (SymTerm.app2 (.ibin .xor { basic := .u, width := .w32 })
          (SymTerm.app2 (.ibin .xor { basic := .u, width := .w32 })
            (SymTerm.app2 (.ibin .xor { basic := .u, width := .w32 })
              (SymTerm.app2 (.ibin .xor { basic := .u, width := .w32 })
                (SymTerm.app2 (.ibin .xor { basic := .u, width := .w32 })
                  (SymTerm.app2 (.ibin .xor { basic := .u, width := .w32 })
                    (SymTerm.app2 (.ibin .xor { basic := .u, width := .w32 })
                      (SymTerm.app2 (.shl { basic := .u, width := .w32 }) (SymTerm.app2 (.ibin .and { basic := .u, width := .w32 }) (SymTerm.app2 (.shr { basic := .u, width := .w32 }) x (.const 2)) (.const 1)) (.const 0))
                      (SymTerm.app2 (.shl { basic := .u, width := .w32 }) (SymTerm.app2 (.ibin .and { basic := .u, width := .w32 }) (SymTerm.app2 (.shr { basic := .u, width := .w32 }) x (.const 3)) (.const 1)) (.const 1)))
                    (SymTerm.app2 (.shl { basic := .u, width := .w32 }) b7 (.const 2)))
                  (SymTerm.app2 (.shl { basic := .u, width := .w32 }) b8 (.const 3)))
                (SymTerm.app2 (.shl { basic := .u, width := .w32 }) (SymTerm.app2 (.ibin .and { basic := .u, width := .w32 }) (SymTerm.app2 (.shr { basic := .u, width := .w32 }) x (.const 6)) (.const 1)) (.const 4)))
              (SymTerm.app2 (.shl { basic := .u, width := .w32 }) (SymTerm.app2 (.ibin .and { basic := .u, width := .w32 }) (SymTerm.app2 (.shr { basic := .u, width := .w32 }) x (.const 11)) (.const 1)) (.const 5)))
            (SymTerm.app2 (.shl { basic := .u, width := .w32 }) (SymTerm.app2 (.ibin .xor { basic := .u, width := .w32 }) (SymTerm.app2 (.ibin .and { basic := .u, width := .w32 }) (SymTerm.app2 (.shr { basic := .u, width := .w32 }) x (.const 4)) (.const 1)) b7) (.const 6)))
          (SymTerm.app2 (.shl { basic := .u, width := .w32 }) (SymTerm.app2 (.ibin .xor { basic := .u, width := .w32 }) (SymTerm.app2 (.ibin .and { basic := .u, width := .w32 }) (SymTerm.app2 (.shr { basic := .u, width := .w32 }) x (.const 5)) (.const 1)) b8) (.const 7)))
        (SymTerm.app2 (.shl { basic := .u, width := .w32 }) (SymTerm.app2 (.ibin .and { basic := .u, width := .w32 }) (SymTerm.app2 (.shr { basic := .u, width := .w32 }) x (.const 10)) (.const 1)) (.const 8))
    exactVal env M₀ invTerm = some (.int (swizInvNat (xv % 2 ^ 32) : ℤ)) := by
  set xm := xv % 2 ^ 32
  have hbit : ∀ k : Nat, k < 32 →
      exactVal env M₀ (SymTerm.app2 (.ibin .and { basic := .u, width := .w32 }) (SymTerm.app2 (.shr { basic := .u, width := .w32 }) x (.const k)) (.const 1)) =
        some (.int (((xm >>> k) &&& 1 : Nat) : ℤ)) := by
    intro k hk
    have hshr := exactVal_shr_u32_c hx hk
    have hand := exactVal_and_u32_c (m := 1) hshr (Nat.mod_lt (xv >>> k) (by decide)) (by decide)
    rwa [shr_mod32_and1 xv k hk] at hand
  have hbit_lt : ∀ k, ((xm >>> k) &&& 1) < 2 := fun k => Nat.lt_succ_of_le Nat.and_le_right
  have hxor_lt : ∀ a b : Nat, a < 2 ^ 20 → b < 2 ^ 20 → a ^^^ b < 2 ^ 20 :=
    fun a b ha hb => Nat.xor_lt_two_pow (n := 20) ha hb
  have hshl_lt : ∀ a k : Nat, a < 2 → k ≤ 8 → a <<< k < 2 ^ 20 := by
    intro a k ha hk; rw [Nat.shiftLeft_eq]
    have h1 : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hk
    have h2 : a * 2 ^ k ≤ 1 * 2 ^ 8 := Nat.mul_le_mul (by omega) h1
    omega
  have hb2 := hbit 2 (by decide); have hb3 := hbit 3 (by decide)
  have hb4 := hbit 4 (by decide); have hb5 := hbit 5 (by decide)
  have hb6 := hbit 6 (by decide); have hb7 := hbit 7 (by decide)
  have hb8 := hbit 8 (by decide); have hb10 := hbit 10 (by decide); have hb11 := hbit 11 (by decide)
  have hx47 := exactVal_xor_u32_n (by have := hbit_lt 4; omega) (by have := hbit_lt 7; omega) hb4 hb7
  have hx58 := exactVal_xor_u32_n (by have := hbit_lt 5; omega) (by have := hbit_lt 8; omega) hb5 hb8
  have h47_lt : ((xm >>> 4) &&& 1) ^^^ ((xm >>> 7) &&& 1) < 2 := Nat.xor_lt_two_pow (n := 1) (hbit_lt 4) (hbit_lt 7)
  have h58_lt : ((xm >>> 5) &&& 1) ^^^ ((xm >>> 8) &&& 1) < 2 := Nat.xor_lt_two_pow (n := 1) (hbit_lt 5) (hbit_lt 8)
  have s0 := exactVal_shl_u32_c hb2 (hbit_lt 2) 0 (by decide)
  have s1 := exactVal_shl_u32_c hb3 (hbit_lt 3) 1 (by decide)
  have s2 := exactVal_shl_u32_c hb7 (hbit_lt 7) 2 (by decide)
  have s3 := exactVal_shl_u32_c hb8 (hbit_lt 8) 3 (by decide)
  have s4 := exactVal_shl_u32_c hb6 (hbit_lt 6) 4 (by decide)
  have s5 := exactVal_shl_u32_c hb11 (hbit_lt 11) 5 (by decide)
  have s6 := exactVal_shl_u32_c hx47 h47_lt 6 (by decide)
  have s7 := exactVal_shl_u32_c hx58 h58_lt 7 (by decide)
  have s8 := exactVal_shl_u32_c hb10 (hbit_lt 10) 8 (by decide)
  have hc1_lt := hxor_lt _ _ (hshl_lt _ 0 (hbit_lt 2) (by decide)) (hshl_lt _ 1 (hbit_lt 3) (by decide))
  have hc2_lt := hxor_lt _ _ hc1_lt (hshl_lt _ 2 (hbit_lt 7) (by decide))
  have hc3_lt := hxor_lt _ _ hc2_lt (hshl_lt _ 3 (hbit_lt 8) (by decide))
  have hc4_lt := hxor_lt _ _ hc3_lt (hshl_lt _ 4 (hbit_lt 6) (by decide))
  have hc5_lt := hxor_lt _ _ hc4_lt (hshl_lt _ 5 (hbit_lt 11) (by decide))
  have hc6_lt := hxor_lt _ _ hc5_lt (hshl_lt _ 6 h47_lt (by decide))
  have hc7_lt := hxor_lt _ _ hc6_lt (hshl_lt _ 7 h58_lt (by decide))
  have c1 := exactVal_xor_u32_n (hshl_lt _ 0 (hbit_lt 2) (by decide)) (hshl_lt _ 1 (hbit_lt 3) (by decide)) s0 s1
  have c2 := exactVal_xor_u32_n hc1_lt (hshl_lt _ 2 (hbit_lt 7) (by decide)) c1 s2
  have c3 := exactVal_xor_u32_n hc2_lt (hshl_lt _ 3 (hbit_lt 8) (by decide)) c2 s3
  have c4 := exactVal_xor_u32_n hc3_lt (hshl_lt _ 4 (hbit_lt 6) (by decide)) c3 s4
  have c5 := exactVal_xor_u32_n hc4_lt (hshl_lt _ 5 (hbit_lt 11) (by decide)) c4 s5
  have c6 := exactVal_xor_u32_n hc5_lt (hshl_lt _ 6 h47_lt (by decide)) c5 s6
  have c7 := exactVal_xor_u32_n hc6_lt (hshl_lt _ 7 h58_lt (by decide)) c6 s7
  have c8 := exactVal_xor_u32_n hc7_lt (hshl_lt _ 8 (hbit_lt 10) (by decide)) c7 s8
  simpa [swizInvNat, Nat.shiftLeft_zero] using c8

private theorem exactVal_swizInv {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {xv : Nat} (hx : exactVal env M₀ x = some (.int xv)) (hxv : xv < 2 ^ 32) :
    let b7 := SymTerm.app2 (.ibin .and { basic := .u, width := .w32 }) (SymTerm.app2 (.shr { basic := .u, width := .w32 }) x (.const 7)) (.const 1)
    let b8 := SymTerm.app2 (.ibin .and { basic := .u, width := .w32 }) (SymTerm.app2 (.shr { basic := .u, width := .w32 }) x (.const 8)) (.const 1)
    let invTerm :=
      SymTerm.app2 (.ibin .xor { basic := .u, width := .w32 })
        (SymTerm.app2 (.ibin .xor { basic := .u, width := .w32 })
          (SymTerm.app2 (.ibin .xor { basic := .u, width := .w32 })
            (SymTerm.app2 (.ibin .xor { basic := .u, width := .w32 })
              (SymTerm.app2 (.ibin .xor { basic := .u, width := .w32 })
                (SymTerm.app2 (.ibin .xor { basic := .u, width := .w32 })
                  (SymTerm.app2 (.ibin .xor { basic := .u, width := .w32 })
                    (SymTerm.app2 (.ibin .xor { basic := .u, width := .w32 })
                      (SymTerm.app2 (.shl { basic := .u, width := .w32 }) (SymTerm.app2 (.ibin .and { basic := .u, width := .w32 }) (SymTerm.app2 (.shr { basic := .u, width := .w32 }) x (.const 2)) (.const 1)) (.const 0))
                      (SymTerm.app2 (.shl { basic := .u, width := .w32 }) (SymTerm.app2 (.ibin .and { basic := .u, width := .w32 }) (SymTerm.app2 (.shr { basic := .u, width := .w32 }) x (.const 3)) (.const 1)) (.const 1)))
                    (SymTerm.app2 (.shl { basic := .u, width := .w32 }) b7 (.const 2)))
                  (SymTerm.app2 (.shl { basic := .u, width := .w32 }) b8 (.const 3)))
                (SymTerm.app2 (.shl { basic := .u, width := .w32 }) (SymTerm.app2 (.ibin .and { basic := .u, width := .w32 }) (SymTerm.app2 (.shr { basic := .u, width := .w32 }) x (.const 6)) (.const 1)) (.const 4)))
              (SymTerm.app2 (.shl { basic := .u, width := .w32 }) (SymTerm.app2 (.ibin .and { basic := .u, width := .w32 }) (SymTerm.app2 (.shr { basic := .u, width := .w32 }) x (.const 11)) (.const 1)) (.const 5)))
            (SymTerm.app2 (.shl { basic := .u, width := .w32 }) (SymTerm.app2 (.ibin .xor { basic := .u, width := .w32 }) (SymTerm.app2 (.ibin .and { basic := .u, width := .w32 }) (SymTerm.app2 (.shr { basic := .u, width := .w32 }) x (.const 4)) (.const 1)) b7) (.const 6)))
          (SymTerm.app2 (.shl { basic := .u, width := .w32 }) (SymTerm.app2 (.ibin .xor { basic := .u, width := .w32 }) (SymTerm.app2 (.ibin .and { basic := .u, width := .w32 }) (SymTerm.app2 (.shr { basic := .u, width := .w32 }) x (.const 5)) (.const 1)) b8) (.const 7)))
        (SymTerm.app2 (.shl { basic := .u, width := .w32 }) (SymTerm.app2 (.ibin .and { basic := .u, width := .w32 }) (SymTerm.app2 (.shr { basic := .u, width := .w32 }) x (.const 10)) (.const 1)) (.const 8))
    exactVal env M₀ invTerm = some (.int (swizInvNat xv : ℤ)) := by
  have h := exactVal_swizInv_u64 hx
  rwa [Nat.mod_eq_of_lt hxv] at h

private theorem exactVal_swizFwd0 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {sTerm aTerm : SymTerm} {sv av : Nat}
    (ht25 : exactVal env M₀ t_25 = some (.int 1))
    (hs : exactVal env M₀ sTerm = some (.int sv)) (hslt : sv < 512)
    (ha : exactVal env M₀ aTerm = some (.int av)) (halt : av < 2 ^ 32) :
    let s2 := SymTerm.app2 (.shr { basic := .u, width := .w64 }) sTerm (.const 2)
    let s8 := SymTerm.app2 (.shr { basic := .u, width := .w64 }) sTerm (.const 8)
    let fwdTerm :=
      SymTerm.app2 (.pbin .and)
        (SymTerm.app2 (.pbin .and) t_25
          (SymTerm.app2 (.setp .lt { basic := .u, width := .w64 }) sTerm (.const 512)))
        (SymTerm.app2 (.setp .eq { basic := .s, width := .w64 })
          (SymTerm.app2 (.ibin .add { basic := .u, width := .w64 })
            (SymTerm.app2 (.ibin .add { basic := .u, width := .w64 })
              (SymTerm.app2 (.ibin .add { basic := .u, width := .w64 })
                (SymTerm.app2 (.ibin .add { basic := .u, width := .w64 })
                  (SymTerm.app2 (.ibin .add { basic := .u, width := .w64 })
                    (SymTerm.app2 (.ibin .add { basic := .u, width := .w64 })
                      (SymTerm.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (SymTerm.app2 (.ibin .and { basic := .b, width := .w64 }) sTerm (.const 3)) (.const 4))
                      (SymTerm.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (SymTerm.app2 (.ibin .and { basic := .b, width := .w64 }) s2 (.const 3)) (.const 128)))
                    (SymTerm.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (SymTerm.app2 (.ibin .and { basic := .b, width := .w64 }) (SymTerm.app2 (.shr { basic := .u, width := .w64 }) sTerm (.const 4)) (.const 1)) (.const 576)))
                  (SymTerm.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (SymTerm.app2 (.ibin .and { basic := .b, width := .w64 }) (SymTerm.app2 (.shr { basic := .u, width := .w64 }) sTerm (.const 5)) (.const 1)) (.const 2048)))
                (SymTerm.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (SymTerm.app2 (.ibin .and { basic := .b, width := .w64 }) s8 (.const 1)) (.const 1024)))
              (SymTerm.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (SymTerm.app2 (.ibin .and { basic := .u, width := .w64 }) (SymTerm.app2 (.ibin .add { basic := .u, width := .w64 }) s2 (SymTerm.app2 (.shr { basic := .u, width := .w64 }) sTerm (.const 6))) (.const 1)) (.const 16)))
            (SymTerm.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (SymTerm.app2 (.ibin .and { basic := .u, width := .w64 }) (SymTerm.app2 (.ibin .add { basic := .u, width := .w64 }) (SymTerm.app2 (.shr { basic := .u, width := .w64 }) sTerm (.const 3)) (SymTerm.app2 (.shr { basic := .u, width := .w64 }) sTerm (.const 7))) (.const 1)) (.const 32)))
          aTerm)
    exactVal env M₀ fwdTerm = some (.int (if swizFwdNat 0 576 sv == av then 1 else 0)) := by
  have hsl : ∀ k, sv >>> k < 512 := fun k => lt_of_le_of_lt (Nat.shiftRight_le sv k) hslt
  have hs2 := exactVal_shr_u64_c hs (by omega) 2 (by decide)
  have hs3 := exactVal_shr_u64_c hs (by omega) 3 (by decide)
  have hs4 := exactVal_shr_u64_c hs (by omega) 4 (by decide)
  have hs5 := exactVal_shr_u64_c hs (by omega) 5 (by decide)
  have hs6 := exactVal_shr_u64_c hs (by omega) 6 (by decide)
  have hs7 := exactVal_shr_u64_c hs (by omega) 7 (by decide)
  have hs8 := exactVal_shr_u64_c hs (by omega) 8 (by decide)
  have hm0 := exactVal_mulLo_u64_c (c := 4) (by have := Nat.and_le_right (n := sv) (m := 3); omega) (by decide) (exactVal_and_w64_c (bas := .b) (m := 3) (by omega) (by decide) hs)
  have hm1 := exactVal_mulLo_u64_c (c := 128) (by have := Nat.and_le_right (n := sv >>> 2) (m := 3); omega) (by decide) (exactVal_and_w64_c (bas := .b) (m := 3) (by have := hsl 2; omega) (by decide) hs2)
  have hm2 := exactVal_mulLo_u64_c (c := 576) (by have := Nat.and_le_right (n := sv >>> 4) (m := 1); omega) (by decide) (exactVal_and_w64_c (bas := .b) (m := 1) (by have := hsl 4; omega) (by decide) hs4)
  have hm3 := exactVal_mulLo_u64_c (c := 2048) (by have := Nat.and_le_right (n := sv >>> 5) (m := 1); omega) (by decide) (exactVal_and_w64_c (bas := .b) (m := 1) (by have := hsl 5; omega) (by decide) hs5)
  have hm4 := exactVal_mulLo_u64_c (c := 1024) (by have := Nat.and_le_right (n := sv >>> 8) (m := 1); omega) (by decide) (exactVal_and_w64_c (bas := .b) (m := 1) (by have := hsl 8; omega) (by decide) hs8)
  have h26 := exactVal_add_u64_n (by have := hsl 2; omega) (by have := hsl 6; omega) hs2 hs6
  have hm5 := exactVal_mulLo_u64_c (c := 16) (by have := Nat.and_le_right (n := (sv >>> 2) + (sv >>> 6)) (m := 1); omega) (by decide) (exactVal_and_w64_c (bas := .u) (m := 1) (by have := hsl 2; have := hsl 6; omega) (by decide) h26)
  have h37 := exactVal_add_u64_n (by have := hsl 3; omega) (by have := hsl 7; omega) hs3 hs7
  have hm6 := exactVal_mulLo_u64_c (c := 32) (by have := Nat.and_le_right (n := (sv >>> 3) + (sv >>> 7)) (m := 1); omega) (by decide) (exactVal_and_w64_c (bas := .u) (m := 1) (by have := hsl 3; have := hsl 7; omega) (by decide) h37)
  have hb0 := Nat.and_le_right (n := sv) (m := 3)
  have hb1 := Nat.and_le_right (n := sv >>> 2) (m := 3)
  have hb2 := Nat.and_le_right (n := sv >>> 4) (m := 1)
  have hb3 := Nat.and_le_right (n := sv >>> 5) (m := 1)
  have hb4 := Nat.and_le_right (n := sv >>> 8) (m := 1)
  have hb5 := Nat.and_le_right (n := (sv >>> 2) + (sv >>> 6)) (m := 1)
  have hb6 := Nat.and_le_right (n := (sv >>> 3) + (sv >>> 7)) (m := 1)
  have ha1 := exactVal_add_u64_n (by omega) (by omega) hm0 hm1
  have ha2 := exactVal_add_u64_n (by omega) (by omega) ha1 hm2
  have ha3 := exactVal_add_u64_n (by omega) (by omega) ha2 hm3
  have ha4 := exactVal_add_u64_n (by omega) (by omega) ha3 hm4
  have ha5 := exactVal_add_u64_n (by omega) (by omega) ha4 hm5
  have ha6 := exactVal_add_u64_n (by omega) (by omega) ha5 hm6
  have hlt512 : exactVal env M₀ (SymTerm.app2 (.setp .lt { basic := .u, width := .w64 }) sTerm (.const 512)) = some (.int 1) := by
    refine exactVal_app2_int rfl hs (exactVal_const _ _ _) ?_
    dsimp only [Fn2.eval, Cmp.eval]; simp only [reduceCtorEq, ↓reduceIte]; simp [(by omega : (sv : ℤ) < 512)]
  have hand1 := exactVal_app2_int (f := .pbin .and) rfl ht25 hlt512 rfl
  have hf_eq : ((sv &&& 3) * 4 + ((sv >>> 2) &&& 3) * 128 + ((sv >>> 4) &&& 1) * 576 +
      ((sv >>> 5) &&& 1) * 2048 + ((sv >>> 8) &&& 1) * 1024 +
      (((sv >>> 2) + (sv >>> 6)) &&& 1) * 16 + (((sv >>> 3) + (sv >>> 7)) &&& 1) * 32) =
      swizFwdNat 0 576 sv := by simp [swizFwdNat]
  rw [hf_eq] at ha6
  have hfw_lt : swizFwdNat 0 576 sv < 2 ^ 20 := by simp only [swizFwdNat]; omega
  have heq := exactVal_app2_int (f := .setp .eq { basic := .s, width := .w64 }) rfl ha6 ha
    (z := if swizFwdNat 0 576 sv == av then 1 else 0) (by
      dsimp only [Fn2.eval, Cmp.eval]; simp only [↓reduceIte]
      rw [toSigned_of_lt (w := .w64) (by simp [Width.bits]; omega),
          toSigned_of_lt (w := .w64) (by simp [Width.bits]; omega)]
      congr 1; by_cases h : swizFwdNat 0 576 sv = av <;> simp [h])
  refine exactVal_app2_int rfl hand1 heq ?_
  cases swizFwdNat 0 576 sv == av <;> rfl

private theorem exactVal_swizFwdC {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {sTerm aTerm : SymTerm} {c0 c4 sv av : Nat}
    (hc0 : c0 < 2 ^ 16) (hc4 : c4 < 2 ^ 16)
    (ht25 : exactVal env M₀ t_25 = some (.int 1))
    (hs : exactVal env M₀ sTerm = some (.int sv)) (hslt : sv < 512)
    (ha : exactVal env M₀ aTerm = some (.int av)) (halt : av < 2 ^ 32) :
    let s2 := SymTerm.app2 (.shr { basic := .u, width := .w64 }) sTerm (.const 2)
    let s8 := SymTerm.app2 (.shr { basic := .u, width := .w64 }) sTerm (.const 8)
    let fwdTerm :=
      SymTerm.app2 (.pbin .and)
        (SymTerm.app2 (.pbin .and) t_25
          (SymTerm.app2 (.setp .lt { basic := .u, width := .w64 }) sTerm (.const 512)))
        (SymTerm.app2 (.setp .eq { basic := .s, width := .w64 })
          (SymTerm.app2 (.ibin .add { basic := .u, width := .w64 })
            (SymTerm.app2 (.ibin .add { basic := .u, width := .w64 })
              (SymTerm.app2 (.ibin .add { basic := .u, width := .w64 })
                (SymTerm.app2 (.ibin .add { basic := .u, width := .w64 })
                  (SymTerm.app2 (.ibin .add { basic := .u, width := .w64 })
                    (SymTerm.app2 (.ibin .add { basic := .u, width := .w64 })
                      (SymTerm.app2 (.ibin .add { basic := .u, width := .w64 })
                        (.const c0)
                        (SymTerm.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (SymTerm.app2 (.ibin .and { basic := .b, width := .w64 }) sTerm (.const 3)) (.const 4)))
                      (SymTerm.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (SymTerm.app2 (.ibin .and { basic := .b, width := .w64 }) s2 (.const 3)) (.const 128)))
                    (SymTerm.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (SymTerm.app2 (.ibin .and { basic := .b, width := .w64 }) (SymTerm.app2 (.shr { basic := .u, width := .w64 }) sTerm (.const 4)) (.const 1)) (.const c4)))
                  (SymTerm.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (SymTerm.app2 (.ibin .and { basic := .b, width := .w64 }) (SymTerm.app2 (.shr { basic := .u, width := .w64 }) sTerm (.const 5)) (.const 1)) (.const 2048)))
                (SymTerm.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (SymTerm.app2 (.ibin .and { basic := .b, width := .w64 }) s8 (.const 1)) (.const 1024)))
              (SymTerm.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (SymTerm.app2 (.ibin .and { basic := .u, width := .w64 }) (SymTerm.app2 (.ibin .add { basic := .u, width := .w64 }) s2 (SymTerm.app2 (.shr { basic := .u, width := .w64 }) sTerm (.const 6))) (.const 1)) (.const 16)))
            (SymTerm.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (SymTerm.app2 (.ibin .and { basic := .u, width := .w64 }) (SymTerm.app2 (.ibin .add { basic := .u, width := .w64 }) (SymTerm.app2 (.shr { basic := .u, width := .w64 }) sTerm (.const 3)) (SymTerm.app2 (.shr { basic := .u, width := .w64 }) sTerm (.const 7))) (.const 1)) (.const 32)))
          aTerm)
    exactVal env M₀ fwdTerm = some (.int (if swizFwdNat c0 c4 sv == av then 1 else 0)) := by
  have hsl : ∀ k, sv >>> k < 512 := fun k => lt_of_le_of_lt (Nat.shiftRight_le sv k) hslt
  have hs2 := exactVal_shr_u64_c hs (by omega) 2 (by decide)
  have hs3 := exactVal_shr_u64_c hs (by omega) 3 (by decide)
  have hs4 := exactVal_shr_u64_c hs (by omega) 4 (by decide)
  have hs5 := exactVal_shr_u64_c hs (by omega) 5 (by decide)
  have hs6 := exactVal_shr_u64_c hs (by omega) 6 (by decide)
  have hs7 := exactVal_shr_u64_c hs (by omega) 7 (by decide)
  have hs8 := exactVal_shr_u64_c hs (by omega) 8 (by decide)
  have hb0 := Nat.and_le_right (n := sv) (m := 3)
  have hb1 := Nat.and_le_right (n := sv >>> 2) (m := 3)
  have hb2 := Nat.and_le_right (n := sv >>> 4) (m := 1)
  have hb3 := Nat.and_le_right (n := sv >>> 5) (m := 1)
  have hb4 := Nat.and_le_right (n := sv >>> 8) (m := 1)
  have hb5 := Nat.and_le_right (n := (sv >>> 2) + (sv >>> 6)) (m := 1)
  have hb6 := Nat.and_le_right (n := (sv >>> 3) + (sv >>> 7)) (m := 1)
  have hmul_c4 : ((sv >>> 4) &&& 1) * c4 ≤ 1 * c4 := Nat.mul_le_mul_right c4 hb2
  have hm0 := exactVal_mulLo_u64_c (c := 4) (by omega) (by decide) (exactVal_and_w64_c (bas := .b) (m := 3) (by omega) (by decide) hs)
  have hm1 := exactVal_mulLo_u64_c (c := 128) (by omega) (by decide) (exactVal_and_w64_c (bas := .b) (m := 3) (by have := hsl 2; omega) (by decide) hs2)
  have hm2 := exactVal_mulLo_u64_c (c := c4) (by omega) (by omega) (exactVal_and_w64_c (bas := .b) (m := 1) (by have := hsl 4; omega) (by decide) hs4)
  have hm3 := exactVal_mulLo_u64_c (c := 2048) (by omega) (by decide) (exactVal_and_w64_c (bas := .b) (m := 1) (by have := hsl 5; omega) (by decide) hs5)
  have hm4 := exactVal_mulLo_u64_c (c := 1024) (by omega) (by decide) (exactVal_and_w64_c (bas := .b) (m := 1) (by have := hsl 8; omega) (by decide) hs8)
  have h26 := exactVal_add_u64_n (by have := hsl 2; omega) (by have := hsl 6; omega) hs2 hs6
  have hm5 := exactVal_mulLo_u64_c (c := 16) (by omega) (by decide) (exactVal_and_w64_c (bas := .u) (m := 1) (by have := hsl 2; have := hsl 6; omega) (by decide) h26)
  have h37 := exactVal_add_u64_n (by have := hsl 3; omega) (by have := hsl 7; omega) hs3 hs7
  have hm6 := exactVal_mulLo_u64_c (c := 32) (by omega) (by decide) (exactVal_and_w64_c (bas := .u) (m := 1) (by have := hsl 3; have := hsl 7; omega) (by decide) h37)
  have ha0 := exactVal_add_u64_n (by omega) (by omega) (exactVal_const env M₀ (c0 : ℤ)) hm0
  have ha1 := exactVal_add_u64_n (by omega) (by omega) ha0 hm1
  have ha2 := exactVal_add_u64_n (by omega) (by omega) ha1 hm2
  have ha3 := exactVal_add_u64_n (by omega) (by omega) ha2 hm3
  have ha4 := exactVal_add_u64_n (by omega) (by omega) ha3 hm4
  have ha5 := exactVal_add_u64_n (by omega) (by omega) ha4 hm5
  have ha6 := exactVal_add_u64_n (by omega) (by omega) ha5 hm6
  have hlt512 : exactVal env M₀ (SymTerm.app2 (.setp .lt { basic := .u, width := .w64 }) sTerm (.const 512)) = some (.int 1) := by
    refine exactVal_app2_int rfl hs (exactVal_const _ _ _) ?_
    dsimp only [Fn2.eval, Cmp.eval]; simp only [reduceCtorEq, ↓reduceIte]; simp [(by omega : (sv : ℤ) < 512)]
  have hand1 := exactVal_app2_int (f := .pbin .and) rfl ht25 hlt512 rfl
  have hf_eq : (c0 + (sv &&& 3) * 4 + ((sv >>> 2) &&& 3) * 128 + ((sv >>> 4) &&& 1) * c4 +
      ((sv >>> 5) &&& 1) * 2048 + ((sv >>> 8) &&& 1) * 1024 +
      (((sv >>> 2) + (sv >>> 6)) &&& 1) * 16 + (((sv >>> 3) + (sv >>> 7)) &&& 1) * 32) =
      swizFwdNat c0 c4 sv := rfl
  rw [hf_eq] at ha6
  have hfw_lt : swizFwdNat c0 c4 sv < 2 ^ 20 := by simp only [swizFwdNat]; omega
  have heq := exactVal_app2_int (f := .setp .eq { basic := .s, width := .w64 }) rfl ha6 ha
    (z := if swizFwdNat c0 c4 sv == av then 1 else 0) (by
      dsimp only [Fn2.eval, Cmp.eval]; simp only [↓reduceIte]
      rw [toSigned_of_lt (w := .w64) (by simp [Width.bits]; omega),
          toSigned_of_lt (w := .w64) (by simp [Width.bits]; omega)]
      congr 1; by_cases h : swizFwdNat c0 c4 sv = av <;> simp [h])
  refine exactVal_app2_int rfl hand1 heq ?_
  cases swizFwdNat c0 c4 sv == av <;> rfl

private theorem exactVal_branchCond {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {fwd ptTerm : SymTerm} {m : Bool} {pt tid : Nat}
    (ht25 : exactVal env M₀ t_25 = some (.int 1))
    (hfwd : exactVal env M₀ fwd = some (.int (if m then 1 else 0)))
    (hpt : exactVal env M₀ ptTerm = some (.int pt))
    (htid : env .tid = some (.int tid)) :
    exactVal env M₀
      (SymTerm.app2 (.pbin .or)
        (SymTerm.app2 (.pbin .and) t_25 fwd)
        (SymTerm.app2 (.pbin .and)
          (SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) ptTerm (.var .tid)) fwd)) =
      some (.int (if m then 1 else 0)) := by
  have ha1 : exactVal env M₀ (SymTerm.app2 (.pbin .and) t_25 fwd) =
      some (.int (if m then 1 else 0)) := exactVal_app2_int rfl ht25 hfwd (by cases m <;> rfl)
  have heq : ∃ q : Bool, exactVal env M₀ (SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) ptTerm (.var .tid)) =
      some (.int (if q then 1 else 0)) := by
    refine ⟨decide (toSigned .w64 (pt : ℤ) = toSigned .w64 (tid : ℤ)), exactVal_app2_int rfl hpt (by rw [exactVal_var, htid]) ?_⟩
    simp only [Fn2.eval, Cmp.eval, ITy.read]
    by_cases h : toSigned .w64 (pt : ℤ) = toSigned .w64 (tid : ℤ) <;> simp [h]
  obtain ⟨q, hq⟩ := heq
  have ha2 : exactVal env M₀ (SymTerm.app2 (.pbin .and) (SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) ptTerm (.var .tid)) fwd) =
      some (.int (if q && m then 1 else 0)) := exactVal_app2_int rfl hq hfwd (by cases q <;> cases m <;> rfl)
  exact exactVal_app2_int rfl ha1 ha2 (by cases q <;> cases m <;> rfl)

private theorem exactVal_selp2 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {b0 b1 pt0 pt1 c0 c1 fallback : SymTerm} {m0 m1 : Bool} {p0v p1v : Nat}
    (hb0 : exactVal env M₀ b0 = some (.int (if m0 then 1 else 0)))
    (hb1 : exactVal env M₀ b1 = some (.int (if m1 then 1 else 0)))
    (hpt0 : exactVal env M₀ pt0 = some (.int p0v))
    (hpt1 : exactVal env M₀ pt1 = some (.int p1v))
    (hxor : (m0 != m1) = true) :
    exactVal env M₀
      (SymTerm.app3 .selp
        (SymTerm.app2 (.pbin .and) b0 (SymTerm.app1 .pnot b1)) c0
        (SymTerm.app3 .selp
          (SymTerm.app2 (.pbin .and) b1
            (SymTerm.app2 (.pbin .or) (SymTerm.app1 .pnot b0)
              (SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) pt0 pt1)))
          c1 fallback)) =
      if m0 then exactVal env M₀ c0 else exactVal env M₀ c1 := by
  have hnb0 : exactVal env M₀ (SymTerm.app1 .pnot b0) = some (.int (if !m0 then 1 else 0)) :=
    exactVal_app1_int rfl hb0 (by cases m0 <;> rfl)
  have hnb1 : exactVal env M₀ (SymTerm.app1 .pnot b1) = some (.int (if !m1 then 1 else 0)) :=
    exactVal_app1_int rfl hb1 (by cases m1 <;> rfl)
  have hg0 : exactVal env M₀ (SymTerm.app2 (.pbin .and) b0 (SymTerm.app1 .pnot b1)) =
      some (.int (if m0 && !m1 then 1 else 0)) :=
    exactVal_app2_int rfl hb0 hnb1 (by cases m0 <;> cases m1 <;> rfl)
  cases m0 <;> cases m1
  · simp at hxor
  · simp only [Bool.false_and, ↓reduceIte] at hg0 ⊢
    rw [exactVal_selp_false hg0 (by decide)]
    have heq : ∃ q : Bool, exactVal env M₀ (SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) pt0 pt1) =
        some (.int (if q then 1 else 0)) := by
      refine ⟨decide (toSigned .w64 (p0v : ℤ) = toSigned .w64 (p1v : ℤ)), exactVal_app2_int rfl hpt0 hpt1 ?_⟩
      simp only [Fn2.eval, Cmp.eval, ITy.read]
      by_cases h : toSigned .w64 (p0v : ℤ) = toSigned .w64 (p1v : ℤ) <;> simp [h]
    obtain ⟨q, hq⟩ := heq
    have hor : exactVal env M₀ (SymTerm.app2 (.pbin .or) (SymTerm.app1 .pnot b0) (SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) pt0 pt1)) =
        some (.int 1) := exactVal_app2_int rfl hnb0 hq (by cases q <;> rfl)
    have hg1 : exactVal env M₀ (SymTerm.app2 (.pbin .and) b1 _) = some (.int 1) :=
      exactVal_app2_int rfl hb1 hor rfl
    exact exactVal_selp_true hg1
  · simp only [Bool.not_false, Bool.and_true, ↓reduceIte] at hg0 ⊢
    exact exactVal_selp_true hg0
  · simp at hxor

private theorem exactVal_selp6 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {b0 b1 b2 b3 b4 b5 pt0 pt1 pt2 pt3 pt4 pt5 c0 c1 c2 c3 c4 c5 fb : SymTerm}
    {m0 m1 m2 m3 m4 m5 : Bool} {p0v p1v p2v p3v p4v p5v : Nat}
    (hb0 : exactVal env M₀ b0 = some (.int (if m0 then 1 else 0)))
    (hb1 : exactVal env M₀ b1 = some (.int (if m1 then 1 else 0)))
    (hb2 : exactVal env M₀ b2 = some (.int (if m2 then 1 else 0)))
    (hb3 : exactVal env M₀ b3 = some (.int (if m3 then 1 else 0)))
    (hb4 : exactVal env M₀ b4 = some (.int (if m4 then 1 else 0)))
    (hb5 : exactVal env M₀ b5 = some (.int (if m5 then 1 else 0)))
    (hpt0 : exactVal env M₀ pt0 = some (.int p0v))
    (hpt1 : exactVal env M₀ pt1 = some (.int p1v))
    (hpt2 : exactVal env M₀ pt2 = some (.int p2v))
    (hpt3 : exactVal env M₀ pt3 = some (.int p3v))
    (hpt4 : exactVal env M₀ pt4 = some (.int p4v))
    (hpt5 : exactVal env M₀ pt5 = some (.int p5v))
    (hone :
      ((m0 && !m1 && !m2 && !m3 && !m4 && !m5) ||
       (!m0 && m1 && !m2 && !m3 && !m4 && !m5) ||
       (!m0 && !m1 && m2 && !m3 && !m4 && !m5) ||
       (!m0 && !m1 && !m2 && m3 && !m4 && !m5) ||
       (!m0 && !m1 && !m2 && !m3 && m4 && !m5) ||
       (!m0 && !m1 && !m2 && !m3 && !m4 && m5)) = true) :
    let nb0 := SymTerm.app1 .pnot b0
    let nb1 := SymTerm.app1 .pnot b1
    let nb2 := SymTerm.app1 .pnot b2
    let nb3 := SymTerm.app1 .pnot b3
    let nb4 := SymTerm.app1 .pnot b4
    let nb5 := SymTerm.app1 .pnot b5
    let eq (x y : SymTerm) := SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) x y
    let pand (x y : SymTerm) := SymTerm.app2 (.pbin .and) x y
    let por (x y : SymTerm) := SymTerm.app2 (.pbin .or) x y
    let s5 := SymTerm.app3 .selp (pand (pand (pand (pand (pand b5 (por nb0 (eq pt0 pt5))) (por nb1 (eq pt1 pt5))) (por nb2 (eq pt2 pt5))) (por nb3 (eq pt3 pt5))) (por nb4 (eq pt4 pt5))) c5 fb
    let s4 := SymTerm.app3 .selp (pand (pand (pand (pand (pand b4 (por nb0 (eq pt0 pt4))) (por nb1 (eq pt1 pt4))) (por nb2 (eq pt2 pt4))) (por nb3 (eq pt3 pt4))) nb5) c4 s5
    let s3 := SymTerm.app3 .selp (pand (pand (pand (pand (pand b3 (por nb0 (eq pt0 pt3))) (por nb1 (eq pt1 pt3))) (por nb2 (eq pt2 pt3))) nb4) nb5) c3 s4
    let s2 := SymTerm.app3 .selp (pand (pand (pand (pand (pand b2 (por nb0 (eq pt0 pt2))) (por nb1 (eq pt1 pt2))) nb3) nb4) nb5) c2 s3
    let s1 := SymTerm.app3 .selp (pand (pand (pand (pand (pand b1 (por nb0 (eq pt0 pt1))) nb2) nb3) nb4) nb5) c1 s2
    let s0 := SymTerm.app3 .selp (pand (pand (pand (pand (pand b0 nb1) nb2) nb3) nb4) nb5) c0 s1
    exactVal env M₀ s0 =
      if m0 then exactVal env M₀ c0 else if m1 then exactVal env M₀ c1
      else if m2 then exactVal env M₀ c2 else if m3 then exactVal env M₀ c3
      else if m4 then exactVal env M₀ c4 else exactVal env M₀ c5 := by
  have hpnot : ∀ {b : SymTerm} {m : Bool}, exactVal env M₀ b = some (.int (if m then 1 else 0)) →
      exactVal env M₀ (SymTerm.app1 .pnot b) = some (.int (if !m then 1 else 0)) :=
    fun {_ m} hb => exactVal_app1_int rfl hb (by cases m <;> rfl)
  have hpand : ∀ {x y : SymTerm} {mx my : Bool},
      exactVal env M₀ x = some (.int (if mx then 1 else 0)) →
      exactVal env M₀ y = some (.int (if my then 1 else 0)) →
      exactVal env M₀ (SymTerm.app2 (.pbin .and) x y) = some (.int (if mx && my then 1 else 0)) :=
    fun {_ _ mx my} hx hy => exactVal_app2_int rfl hx hy (by cases mx <;> cases my <;> rfl)
  have hpor : ∀ {x y : SymTerm} {mx my : Bool},
      exactVal env M₀ x = some (.int (if mx then 1 else 0)) →
      exactVal env M₀ y = some (.int (if my then 1 else 0)) →
      exactVal env M₀ (SymTerm.app2 (.pbin .or) x y) = some (.int (if mx || my then 1 else 0)) :=
    fun {_ _ mx my} hx hy => exactVal_app2_int rfl hx hy (by cases mx <;> cases my <;> rfl)
  have heqB : ∀ {x y : SymTerm} {vx vy : Nat},
      exactVal env M₀ x = some (.int vx) → exactVal env M₀ y = some (.int vy) →
      ∃ q : Bool, exactVal env M₀ (SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) x y) =
        some (.int (if q then 1 else 0)) := by
    intro x y vx vy hx hy
    refine ⟨decide (toSigned .w64 (vx : ℤ) = toSigned .w64 (vy : ℤ)), exactVal_app2_int rfl hx hy ?_⟩
    simp only [Fn2.eval, Cmp.eval, ITy.read]
    by_cases h : toSigned .w64 (vx : ℤ) = toSigned .w64 (vy : ℤ) <;> simp [h]
  have hnb0 := hpnot hb0; have hnb1 := hpnot hb1; have hnb2 := hpnot hb2
  have hnb3 := hpnot hb3; have hnb4 := hpnot hb4; have hnb5 := hpnot hb5
  obtain ⟨q01, hq01⟩ := heqB hpt0 hpt1
  obtain ⟨q02, hq02⟩ := heqB hpt0 hpt2; obtain ⟨q12, hq12⟩ := heqB hpt1 hpt2
  obtain ⟨q03, hq03⟩ := heqB hpt0 hpt3; obtain ⟨q13, hq13⟩ := heqB hpt1 hpt3; obtain ⟨q23, hq23⟩ := heqB hpt2 hpt3
  obtain ⟨q04, hq04⟩ := heqB hpt0 hpt4; obtain ⟨q14, hq14⟩ := heqB hpt1 hpt4; obtain ⟨q24, hq24⟩ := heqB hpt2 hpt4; obtain ⟨q34, hq34⟩ := heqB hpt3 hpt4
  obtain ⟨q05, hq05⟩ := heqB hpt0 hpt5; obtain ⟨q15, hq15⟩ := heqB hpt1 hpt5; obtain ⟨q25, hq25⟩ := heqB hpt2 hpt5; obtain ⟨q35, hq35⟩ := heqB hpt3 hpt5; obtain ⟨q45, hq45⟩ := heqB hpt4 hpt5
  have hg0 := hpand (hpand (hpand (hpand (hpand hb0 hnb1) hnb2) hnb3) hnb4) hnb5
  have hg1 := hpand (hpand (hpand (hpand (hpand hb1 (hpor hnb0 hq01)) hnb2) hnb3) hnb4) hnb5
  have hg2 := hpand (hpand (hpand (hpand (hpand hb2 (hpor hnb0 hq02)) (hpor hnb1 hq12)) hnb3) hnb4) hnb5
  have hg3 := hpand (hpand (hpand (hpand (hpand hb3 (hpor hnb0 hq03)) (hpor hnb1 hq13)) (hpor hnb2 hq23)) hnb4) hnb5
  have hg4 := hpand (hpand (hpand (hpand (hpand hb4 (hpor hnb0 hq04)) (hpor hnb1 hq14)) (hpor hnb2 hq24)) (hpor hnb3 hq34)) hnb5
  have hg5 := hpand (hpand (hpand (hpand (hpand hb5 (hpor hnb0 hq05)) (hpor hnb1 hq15)) (hpor hnb2 hq25)) (hpor hnb3 hq35)) (hpor hnb4 hq45)
  dsimp only
  cases m0 <;> cases m1 <;> cases m2 <;> cases m3 <;> cases m4 <;> cases m5 <;>
    simp only [Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
      Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, ↓reduceIte, Bool.false_eq_true] at hone hg0 hg1 hg2 hg3 hg4 hg5 ⊢
  · rw [exactVal_selp_false hg0 (by decide), exactVal_selp_false hg1 (by decide),
        exactVal_selp_false hg2 (by decide), exactVal_selp_false hg3 (by decide),
        exactVal_selp_false hg4 (by decide), exactVal_selp_true hg5]
  · rw [exactVal_selp_false hg0 (by decide), exactVal_selp_false hg1 (by decide),
        exactVal_selp_false hg2 (by decide), exactVal_selp_false hg3 (by decide),
        exactVal_selp_true hg4]
  · rw [exactVal_selp_false hg0 (by decide), exactVal_selp_false hg1 (by decide),
        exactVal_selp_false hg2 (by decide), exactVal_selp_true hg3]
  · rw [exactVal_selp_false hg0 (by decide), exactVal_selp_false hg1 (by decide),
        exactVal_selp_true hg2]
  · rw [exactVal_selp_false hg0 (by decide), exactVal_selp_true hg1]
  · rw [exactVal_selp_true hg0]

private def isPureIntExpr (allowed : List Var) : SymTerm → Bool
  | .const _ => true
  | .var v => allowed.contains v
  | .app2 (.ibin _ _) a b | .app2 (.shl _) a b | .app2 (.shr _) a b =>
    isPureIntExpr allowed a && isPureIntExpr allowed b
  | _ => false

private theorem noMathOps_of_isPureIntExpr {allowed : List Var} :
    ∀ {t : SymTerm}, isPureIntExpr allowed t = true → noMathOps t = true := by
  intro t; induction t with
  | const _ => intro _; rfl
  | var _ => intro _; rfl
  | unknown => intro h; simp [isPureIntExpr] at h
  | app1 _ _ _ => intro h; simp [isPureIntExpr] at h
  | app3 _ _ _ _ _ _ _ => intro h; simp [isPureIntExpr] at h
  | app2 f a b iha ihb =>
    intro h; cases f with
    | ibin _ _ | shl _ | shr _ =>
      simp only [isPureIntExpr, Bool.and_eq_true] at h; simp [noMathOps, iha h.1, ihb h.2]
    | _ => simp [isPureIntExpr] at h

private theorem pureInt_evalVal_eq_eval {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {allowed : List Var}
    (hvars : ∀ v ∈ allowed, ∃ z, env v = some (.int z)) :
    ∀ {t : SymTerm}, isPureIntExpr allowed t = true →
      t.evalVal env M₀ =
        (t.eval (fun v => match env v with | some (.int k) => some k | _ => none)).map .int := by
  intro t; induction t with
  | const _ => intro _; rfl
  | var v =>
    intro h; simp only [isPureIntExpr, List.contains_eq_mem, decide_eq_true_eq] at h
    obtain ⟨z, hz⟩ := hvars v h; simp [SymTerm.evalVal, SymTerm.eval, hz]
  | unknown => intro h; simp [isPureIntExpr] at h
  | app1 _ _ _ => intro h; simp [isPureIntExpr] at h
  | app3 _ _ _ _ _ _ _ => intro h; simp [isPureIntExpr] at h
  | app2 f a b iha ihb =>
    intro h; cases f with
    | ibin _ _ | shl _ | shr _ =>
      simp only [isPureIntExpr, Bool.and_eq_true] at h
      have ha := iha h.1; have hb := ihb h.2
      simp only [SymTerm.evalVal, SymTerm.eval, ha, hb]
      cases a.eval (fun v => match env v with | some (.int k) => some k | _ => none) with
      | none => rfl
      | some xa =>
        cases b.eval (fun v => match env v with | some (.int k) => some k | _ => none) with
        | none => rfl
        | some xb => rfl
    | _ => simp [isPureIntExpr] at h

private theorem eval_of_evalVal_pureInt {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {allowed : List Var}
    {t : SymTerm} {z : ℤ}
    (hvars : ∀ v ∈ allowed, ∃ w, env v = some (.int w))
    (hp : isPureIntExpr allowed t = true)
    (h : t.evalVal env M₀ = some (.int z)) :
    t.eval (fun v => match env v with | some (.int k) => some k | _ => none) = some z := by
  rw [pureInt_evalVal_eq_eval hvars hp] at h
  cases he : t.eval (fun v => match env v with | some (.int k) => some k | _ => none) with
  | none => rw [he] at h; cases h
  | some w => rw [he] at h; simp at h; subst h; rfl

private theorem exactVal_pack_b64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb : Val 𝕜}
    (ha : exactVal env M₀ a = some va) (hb : exactVal env M₀ b = some vb)
    (hnot_int : ∀ x y, ¬ (va = .int x ∧ vb = .int y)) :
    exactVal env M₀ (.app2 (.pack .b64) a b) = some (.pair va vb) := by
  unfold exactVal at ha hb ⊢
  rw [readExp_of_readsMath_false rfl]
  simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, ha, hb, Option.bind_some]
  cases va <;> cases vb <;> first
    | (exfalso; exact hnot_int _ _ ⟨rfl, rfl⟩)
    | rfl

/-! ## 3. Launch Preconditions, `dq_accum` Memory Loads, & Fold Evaluation -/

private abbrev seqqOf (L : Launch 𝕜) : ℕ := (paramInt L 180 .w32).toNat
private abbrev seqqRndOf (L : Launch 𝕜) : ℕ := (paramInt L 196 .w32).toNat
private abbrev cuPtrOf (L : Launch 𝕜) : ℤ := paramInt L 224 .w64
private abbrev dqaPtrOf (L : Launch 𝕜) : ℤ := paramInt L 504 .w64
private abbrev splitStrideOf (L : Launch 𝕜) : ℤ := paramInt L 640 .w64
private abbrev p552Of (L : Launch 𝕜) : ℤ := paramInt L 552 .w64
private abbrev p576Of (L : Launch 𝕜) : ℤ := paramInt L 576 .w64

private structure ConvFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (i : (memSpec (𝕜 := 𝕜)).In sz) : Prop where
  hNsplit     : 1 ≤ sz.Nsplit ∧ sz.Nsplit ≤ 132
  hB_lt       : sz.B < 65536
  hH_lt       : sz.H < 65536
  hD_bounds   : sz.D ≤ 128 ∧ sz.D % 8 = 0 ∧ 128 < sz.D + 32
  hload_648   : MemRead.load L.param 648 .w32 = some (.int (sz.Nsplit : ℤ))
  hload_96    : MemRead.load L.param 96 .w32 = some (.int (sz.H : ℤ))
  hload_192   : MemRead.load L.param 192 .w32 = some (.int (sz.D : ℤ))
  hload_204   : MemRead.load L.param 204 .w32 = some (.int 128)
  hseqq_lt    : seqqOf L < 2 ^ 31
  hseqq_rnd   : seqqRndOf L = (seqqOf L + 127) / 128 * 128 ∧ seqqRndOf L < 2 ^ 31
  hload_180   : MemRead.load L.param 180 .w32 = some (.int (seqqOf L : ℤ))
  hload_196   : MemRead.load L.param 196 .w32 = some (.int (seqqRndOf L : ℤ))
  hcuPtr_rng  : 0 ≤ cuPtrOf L ∧ cuPtrOf L < 2 ^ 64
  hload_224   : MemRead.load L.param 224 .w64 = some (.int (cuPtrOf L))
  hdqaPtr_rng : 0 ≤ dqaPtrOf L ∧ dqaPtrOf L < 2 ^ 64
  hload_504   : MemRead.load L.param 504 .w64 = some (.int (dqaPtrOf L))
  hss_rng     : 0 ≤ splitStrideOf L ∧ splitStrideOf L < 2 ^ 64
  hload_640   : MemRead.load L.param 640 .w64 = some (.int (splitStrideOf L))
  hp552_rng   : 0 ≤ p552Of L ∧ p552Of L < 2 ^ 64
  hload_552   : MemRead.load L.param 552 .w64 = some (.int (p552Of L))
  hp576_rng   : 0 ≤ p576Of L ∧ p576Of L < 2 ^ 64
  hload_576   : MemRead.load L.param 576 .w64 = some (.int (p576Of L))
  hgrid_x     : L.nctaid.x = (seqqOf L + 63) / 64
  hgrid_y     : L.nctaid.y = sz.B
  hgrid_z     : L.nctaid.z = sz.H
  hcu_zero    : cuPtrOf L = 0 → ∀ b : Fin sz.B, sz.seqlen_q b = seqqOf L
  hcu_nz      : cuPtrOf L ≠ 0 → ∃ total_q : ℕ,
                  cuPtrOf L + 4 * (sz.B + 1 : ℕ) ≤ 2 ^ 64 ∧
                  ∀ b : Fin sz.B, ∃ c0 c1 : ℕ,
                    MemRead.load M₀ (cuPtrOf L + 4 * (b : ℕ)).toNat .w32 = some (.int (c0 : ℤ)) ∧
                    MemRead.load M₀ (cuPtrOf L + 4 * ((b : ℕ) + 1)).toNat .w32 = some (.int (c1 : ℤ)) ∧
                    c0 ≤ c1 ∧ c1 < 2 ^ 31 ∧ c1 ≤ total_q ∧ c1 - c0 = sz.seqlen_q b ∧ c1 - c0 ≤ seqqOf L
  h_dqa_load  : ∀ (sp : Fin sz.Nsplit) (b : Fin sz.B) (row : Fin (sz.seqlen_q b)) (h : Fin sz.H) (d : Fin sz.D)
                  (batchRow : ℕ),
                  (cuPtrOf L = 0 → batchRow = (b : ℕ) * seqqRndOf L) →
                  (cuPtrOf L ≠ 0 → ∃ c0 : ℕ, MemRead.load M₀ (cuPtrOf L + 4 * (b : ℕ)).toNat .w32 = some (.int (c0 : ℤ)) ∧
                    batchRow = c0 + 128 * (b : ℕ)) →
                  let r := ((row : ℕ) / 64) * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ)
                  let c := dqAccumColLocal ((row : ℕ) % 64) (d : ℕ)
                  let addr := dqaPtrOf L + 4 * ((sp : ℕ) * splitStrideOf L + ((batchRow + r) * (sz.H * 128) + (h : ℕ) * 128 + c : ℕ))
                  0 ≤ addr ∧ addr < 2 ^ 64 ∧
                  MemRead.load M₀ addr.toNat .w32 = some (.num .fp32 (i.dq_accum sp b row h d : ExtReal 𝕜))
  hscale      : ∃ vs, MemRead.load L.param 384 .w32 = some vs ∧
                  FP.ofVal .fp32 vs = some (i.scale_softmax_rp_dropout : ExtReal 𝕜)
  hcx_lim     : L.nctaid.x < 2 ^ 31
  hcy_lim     : L.nctaid.y < 65536
  hcz_lim     : L.nctaid.z < 65536

private theorem signedBits_eq_of_lt {w : Width} {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 2 ^ (w.bits - 1)) :
    signedBits w x = x := by
  simp [signedBits, hlt]

private theorem signedBits_w32_nonneg {x : ℤ} (h0 : 0 ≤ x) (h32 : x < 2 ^ 32) (hs : 0 ≤ signedBits .w32 x) :
    signedBits .w32 x = x ∧ x < 2 ^ 31 := by
  unfold signedBits at hs ⊢
  simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hs ⊢
  split_ifs at hs ⊢ with h <;> omega

private theorem signedBits_w64_nonneg {x : ℤ} (h0 : 0 ≤ x) (h64 : x < 2 ^ 64) (hs : 0 ≤ signedBits .w64 x) :
    signedBits .w64 x = x ∧ x < 2 ^ 63 := by
  unfold signedBits at hs ⊢
  simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hs ⊢
  split_ifs at hs ⊢ with h <;> omega

private theorem dqAccumRow_eval (row d : ℕ) :
    let i_z : ℤ := (row : ℤ)
    let d_z : ℤ := (d : ℤ)
    i_z.tdiv 64 * 64 + ((i_z.tmod 64).tdiv 16).tmod 2 + 2 * (d_z.tdiv 8).tmod 4 + 8 * d_z.tmod 2 +
      16 * ((i_z.tmod 64).tdiv 8).tmod 2 + 32 * ((i_z.tmod 64).tdiv 32) =
      (((row / 64) * 64 + dqAccumRowLocal (row % 64) d : ℕ) : ℤ) := by
  dsimp only [dqAccumRowLocal]
  have hr : (0 : ℤ) ≤ (row : ℤ) := Nat.cast_nonneg _
  have hd : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg _
  have hr64 : (0 : ℤ) ≤ (row : ℤ) % 64 := Int.emod_nonneg _ (by decide)
  rw [Int.tdiv_eq_ediv_of_nonneg hr, Int.tmod_eq_emod_of_nonneg hr,
      Int.tdiv_eq_ediv_of_nonneg hr64, Int.tmod_eq_emod_of_nonneg (Int.ediv_nonneg hr64 (by decide)),
      Int.tdiv_eq_ediv_of_nonneg hd, Int.tmod_eq_emod_of_nonneg (Int.ediv_nonneg hd (by decide)),
      Int.tmod_eq_emod_of_nonneg hd,
      Int.tdiv_eq_ediv_of_nonneg hr64, Int.tmod_eq_emod_of_nonneg (Int.ediv_nonneg hr64 (by decide)),
      Int.tdiv_eq_ediv_of_nonneg hr64]
  push_cast; omega

private theorem dqAccumCol_eval (row d : ℕ) :
    let i_z : ℤ := (row : ℤ)
    let d_z : ℤ := (d : ℤ)
    4 * ((i_z.tmod 64).tmod 8) + (d_z.tdiv 2).tmod 4 + 32 * (d_z.tdiv 32) =
      ((dqAccumColLocal (row % 64) d : ℕ) : ℤ) := by
  dsimp only [dqAccumColLocal]
  have hr : (0 : ℤ) ≤ (row : ℤ) := Nat.cast_nonneg _
  have hd : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg _
  have hr64 : (0 : ℤ) ≤ (row : ℤ) % 64 := Int.emod_nonneg _ (by decide)
  rw [Int.tmod_eq_emod_of_nonneg hr, Int.tmod_eq_emod_of_nonneg hr64,
      Int.tdiv_eq_ediv_of_nonneg hd, Int.tmod_eq_emod_of_nonneg (Int.ediv_nonneg hd (by decide)),
      Int.tdiv_eq_ediv_of_nonneg hd]
  push_cast; omega

set_option maxHeartbeats 1200000 in
private theorem extract_dqa_load_zero {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {seqq_rnd : ℕ}
    (hp224_m : MemRead.intAt? L.param 224 .w64 = some (cuPtrOf L))
    (hp504_m : MemRead.intAt? L.param 504 .w64 = some (dqaPtrOf L))
    (hp640_m : MemRead.intAt? L.param 640 .w64 = some (splitStrideOf L))
    (hp196_m : MemRead.intAt? L.param 196 .w32 = some (seqq_rnd : ℤ))
    (hp96_m  : MemRead.intAt? L.param 96 .w32 = some (sz.H : ℤ))
    (hp204_m : MemRead.intAt? L.param 204 .w32 = some 128)
    (hcu : cuPtrOf L = 0)
    (h196_sb : signedBits .w32 (seqq_rnd : ℤ) = (seqq_rnd : ℤ))
    (hH_sb : signedBits .w32 (sz.H : ℤ) = (sz.H : ℤ))
    (hss_sb : signedBits .w64 (splitStrideOf L) = splitStrideOf L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (sp : Fin sz.Nsplit) (b : Fin sz.B) (row : Fin (sz.seqlen_q b)) (h : Fin sz.H) (d : Fin sz.D)
    (haddr_nn : 0 ≤ dqaPtrOf L + 4 * ((sp : ℕ) * splitStrideOf L +
      (((b : ℕ) * seqq_rnd + ((row : ℕ) / 64 * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ))) * (sz.H * 128) +
        (h : ℕ) * 128 + dqAccumColLocal ((row : ℕ) % 64) (d : ℕ) : ℕ))) :
    let r := ((row : ℕ) / 64) * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ)
    let c := dqAccumColLocal ((row : ℕ) % 64) (d : ℕ)
    let addr := dqaPtrOf L + 4 * ((sp : ℕ) * splitStrideOf L + (((b : ℕ) * seqq_rnd + r) * (sz.H * 128) + (h : ℕ) * 128 + c : ℕ))
    MemRead.load M₀ addr.toNat .w32 = some (.num .fp32 (i.dq_accum sp b row h d : ExtReal 𝕜)) := by
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_convert_dq_kernel_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons] at hLow
  have hraw := hLow.1 ⟨sp, b, row, h, d, ()⟩
  clear hLow
  have h128_sb : signedBits .w32 128 = 128 := rfl
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hp224_m, hp504_m, hp640_m, hp196_m, hp96_m, hp204_m, hcu,
    h196_sb, hH_sb, h128_sb, hss_sb, dqAccumRow, dqAccumCol,
    Spec.Lowering.read, SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?,
    Spec.Numerics.FloatFormat.fp32, Shape.at, Spec.Lowering.tensor_nil,
    HasSpecEntryType.specEntryType] at hraw
  simp only [show Int.tdiv 8 2 = 4 from rfl, show (8 : ℤ) * 4 = 32 from rfl,
    OfNat.ofNat_ne_zero, ↓reduceIte] at hraw
  rw [dqAccumRow_eval, dqAccumCol_eval] at hraw
  have haddr_eq :
      dqaPtrOf L + (((sp : ℤ) * splitStrideOf L +
        ((b : ℤ) * (seqq_rnd : ℤ) + (((row : ℕ) / 64 * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ) : ℕ) : ℤ)) *
          ((sz.H : ℤ) * 128)) + (h : ℤ) * 128 + ((dqAccumColLocal ((row : ℕ) % 64) (d : ℕ) : ℕ) : ℤ)) * 4 =
      dqaPtrOf L + 4 * ((sp : ℕ) * splitStrideOf L +
        (((b : ℕ) * seqq_rnd + ((row : ℕ) / 64 * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ))) * (sz.H * 128) +
          (h : ℕ) * 128 + dqAccumColLocal ((row : ℕ) % 64) (d : ℕ) : ℕ)) := by
    push_cast; ring
  dsimp only
  set addr := dqaPtrOf L + 4 * ((sp : ℕ) * splitStrideOf L +
      (((b : ℕ) * seqq_rnd + ((row : ℕ) / 64 * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ))) * (sz.H * 128) +
        (h : ℕ) * 128 + dqAccumColLocal ((row : ℕ) % 64) (d : ℕ) : ℕ))
  rw [haddr_eq] at hraw
  have hnn' : ¬ (addr < 0) := by omega
  simp only [hnn', ↓reduceIte, Option.bind_some] at hraw
  cases hl : MemRead.load M₀ addr.toNat .w32 with
  | none => rw [hl] at hraw; simp at hraw
  | some v =>
    rw [hl] at hraw
    simp only [Option.bind_some, SrcType.decode] at hraw
    cases v with
    | int _ | pair _ _ => simp at hraw
    | num fmt xr =>
      dsimp only at hraw
      split_ifs at hraw with hfmt
      · simp only [Option.some.injEq, SrcValue.real.injEq, reduceCtorEq, false_and, exists_false, or_false] at hraw
        rw [hfmt, hraw]; rfl
      · simp at hraw

set_option maxHeartbeats 1200000 in
private theorem extract_dqa_load_nz {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hp224_m : MemRead.intAt? L.param 224 .w64 = some (cuPtrOf L))
    (hp504_m : MemRead.intAt? L.param 504 .w64 = some (dqaPtrOf L))
    (hp640_m : MemRead.intAt? L.param 640 .w64 = some (splitStrideOf L))
    (hp96_m  : MemRead.intAt? L.param 96 .w32 = some (sz.H : ℤ))
    (hp204_m : MemRead.intAt? L.param 204 .w32 = some 128)
    (hcu : cuPtrOf L ≠ 0)
    (hcu_nn : 0 ≤ cuPtrOf L)
    (hH_sb : signedBits .w32 (sz.H : ℤ) = (sz.H : ℤ))
    (hss_sb : signedBits .w64 (splitStrideOf L) = splitStrideOf L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (sp : Fin sz.Nsplit) (b : Fin sz.B) (row : Fin (sz.seqlen_q b)) (h : Fin sz.H) (d : Fin sz.D)
    (c0 : ℕ) (hc0_lt : c0 < 2 ^ 31)
    (hc0_load : MemRead.load M₀ (cuPtrOf L + 4 * (b : ℕ)).toNat .w32 = some (.int (c0 : ℤ)))
    (haddr_nn : 0 ≤ dqaPtrOf L + 4 * ((sp : ℕ) * splitStrideOf L +
      ((c0 + 128 * (b : ℕ) + ((row : ℕ) / 64 * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ))) * (sz.H * 128) +
        (h : ℕ) * 128 + dqAccumColLocal ((row : ℕ) % 64) (d : ℕ) : ℕ))) :
    let r := ((row : ℕ) / 64) * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ)
    let c := dqAccumColLocal ((row : ℕ) % 64) (d : ℕ)
    let addr := dqaPtrOf L + 4 * ((sp : ℕ) * splitStrideOf L + ((c0 + 128 * (b : ℕ) + r) * (sz.H * 128) + (h : ℕ) * 128 + c : ℕ))
    MemRead.load M₀ addr.toNat .w32 = some (.num .fp32 (i.dq_accum sp b row h d : ExtReal 𝕜)) := by
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_convert_dq_kernel_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons] at hLow
  have hraw := hLow.1 ⟨sp, b, row, h, d, ()⟩
  clear hLow
  have h128_sb : signedBits .w32 128 = 128 := rfl
  have hc0_intAt : MemRead.intAt? M₀ (cuPtrOf L + 4 * (b : ℕ)).toNat .w32 = some (c0 : ℤ) := by
    simp [MemRead.intAt?, hc0_load]
  have hp0 : ¬ (cuPtrOf L + (b : ℤ) * 4 < 0) := by omega
  have hmul_b : cuPtrOf L + (b : ℤ) * 4 = cuPtrOf L + 4 * (b : ℕ) := by ring
  have hc0_sb : signedBits .w32 (c0 : ℤ) = (c0 : ℤ) := signedBits_eq_of_lt (by omega) (by simp [Width.bits]; omega)
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hp224_m, hp504_m, hp640_m, hp96_m, hp204_m, hcu, hp0, hmul_b, hc0_intAt, hc0_sb,
    hH_sb, h128_sb, hss_sb, dqAccumRow, dqAccumCol,
    Spec.Lowering.read, SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?,
    Spec.Numerics.FloatFormat.fp32, Shape.at, Spec.Lowering.tensor_nil,
    HasSpecEntryType.specEntryType] at hraw
  simp only [show Int.tdiv 8 2 = 4 from rfl, show (8 : ℤ) * 4 = 32 from rfl,
    OfNat.ofNat_ne_zero, ↓reduceIte] at hraw
  rw [dqAccumRow_eval, dqAccumCol_eval] at hraw
  have hp0_4 : ¬ (cuPtrOf L + 4 * (b : ℕ) < 0) := by omega
  simp only [hp0_4, ↓reduceIte, SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?,
    Spec.Numerics.FloatFormat.fp32] at hraw
  have haddr_eq :
      dqaPtrOf L + (((sp : ℤ) * splitStrideOf L +
        (((c0 : ℤ) + 128 * (b : ℤ)) + (((row : ℕ) / 64 * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ) : ℕ) : ℤ)) *
          ((sz.H : ℤ) * 128)) + (h : ℤ) * 128 + ((dqAccumColLocal ((row : ℕ) % 64) (d : ℕ) : ℕ) : ℤ)) * 4 =
      dqaPtrOf L + 4 * ((sp : ℕ) * splitStrideOf L +
        ((c0 + 128 * (b : ℕ) + ((row : ℕ) / 64 * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ))) * (sz.H * 128) +
          (h : ℕ) * 128 + dqAccumColLocal ((row : ℕ) % 64) (d : ℕ) : ℕ)) := by
    push_cast; ring
  dsimp only
  set addr := dqaPtrOf L + 4 * ((sp : ℕ) * splitStrideOf L +
      ((c0 + 128 * (b : ℕ) + ((row : ℕ) / 64 * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ))) * (sz.H * 128) +
        (h : ℕ) * 128 + dqAccumColLocal ((row : ℕ) % 64) (d : ℕ) : ℕ))
  rw [haddr_eq] at hraw
  have hnn' : ¬ (addr < 0) := by omega
  simp only [hnn', ↓reduceIte, Option.bind_some] at hraw
  cases hl : MemRead.load M₀ addr.toNat .w32 with
  | none => rw [hl] at hraw; simp at hraw
  | some v =>
    rw [hl] at hraw
    simp only [Option.bind_some, SrcType.decode] at hraw
    cases v with
    | int _ | pair _ _ => simp at hraw
    | num fmt xr =>
      dsimp only at hraw
      split_ifs at hraw with hfmt
      · simp only [Option.some.injEq, SrcValue.real.injEq, reduceCtorEq, false_and, exists_false, or_false] at hraw
        rw [hfmt, hraw]; rfl
      · simp at hraw

set_option maxHeartbeats 1200000 in
private theorem extract_convFacts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hM : MemIntFits M₀)
    (hcx_pos : 0 < L.nctaid.x)
    (hB_pos : 0 < L.nctaid.y)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConvFacts L M₀ sz i := by
  have hpre_orig := hpre
  have p648 := hL.intParam_facts (off := 648) (w := .w32) (by decide) (by decide)
  have p96  := hL.intParam_facts (off := 96)  (w := .w32) (by decide) (by decide)
  have p192 := hL.intParam_facts (off := 192) (w := .w32) (by decide) (by decide)
  have p204 := hL.intParam_facts (off := 204) (w := .w32) (by decide) (by decide)
  have p180 := hL.intParam_facts (off := 180) (w := .w32) (by decide) (by decide)
  have p196 := hL.intParam_facts (off := 196) (w := .w32) (by decide) (by decide)
  have p224 := hL.intParam_facts (off := 224) (w := .w64) (by decide) (by decide)
  have p504 := hL.intParam_facts (off := 504) (w := .w64) (by decide) (by decide)
  have p640 := hL.intParam_facts (off := 640) (w := .w64) (by decide) (by decide)
  have p552 := hL.intParam_facts (off := 552) (w := .w64) (by decide) (by decide)
  have p576 := hL.intParam_facts (off := 576) (w := .w64) (by decide) (by decide)
  rcases hL with ⟨_, _, hcx_lim, hcy_lim, hcz_lim, _⟩
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_convert_dq_kernel_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨⟨_, _, hN1, hN2⟩, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨h_u1, h_seqq, h_scale, h_nsplit, h_B, h_H, h_D, h_cu_b, h_drnd, h_srnd,
    h_u2, h_det, h_u3, h_cu_mem, h_u4, h_dqa_mem, h_u5, h_u6, h_grid, h_u7, h_d_bnds, h_u8⟩
  clear h_u1 h_u2 h_u3 h_u4 h_u5 h_u6 h_u7 h_u8
  -- Scalar parameters: Nsplit (648), H (96), D (192), d_rounded (204), B (176)
  have h648_val : paramInt L 648 .w32 = (sz.Nsplit : ℤ) := by
    have h := h_nsplit ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p648.2.1] at h
    have hb := p648.2.2; simp only [Width.bits, Int.reducePow] at hb
    have ⟨heq, _⟩ := signedBits_w32_nonneg hb.1 hb.2 (by omega); omega
  have hH_val : paramInt L 96 .w32 = (sz.H : ℤ) ∧ (sz.H : ℤ) < 2 ^ 31 := by
    have h := h_H ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p96.2.1] at h
    have hb := p96.2.2; simp only [Width.bits, Int.reducePow] at hb
    have ⟨heq, hlt⟩ := signedBits_w32_nonneg hb.1 hb.2 (by omega); exact ⟨by omega, by omega⟩
  have hD_val : paramInt L 192 .w32 = (sz.D : ℤ) ∧ (sz.D : ℤ) < 2 ^ 31 := by
    have h := h_D ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p192.2.1] at h
    have hb := p192.2.2; simp only [Width.bits, Int.reducePow] at hb
    have ⟨heq, hlt⟩ := signedBits_w32_nonneg hb.1 hb.2 (by omega); exact ⟨by omega, by omega⟩
  have hB_mem : ∃ zB, MemRead.intAt? L.param 176 .w32 = some zB ∧ signedBits .w32 zB = (sz.B : ℤ) := by
    have h := h_B ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at h
    cases hm : MemRead.intAt? L.param 176 .w32 with
    | none => simp [hm] at h
    | some zB => simp [hm] at h; exact ⟨zB, rfl, h⟩
  obtain ⟨zB, hzB_mem, hzB_eq⟩ := hB_mem
  have hD_bnds_p : sz.D ≤ 128 ∧ sz.D % 8 = 0 ∧ 128 < sz.D + 32 := by
    have h := h_d_bnds ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p192.2.1] at h
    rw [hD_val.1, signedBits_eq_of_lt (by omega) (by simp [Width.bits]; omega)] at h
    omega
  have h204_val : paramInt L 204 .w32 = 128 := by
    have h := h_drnd ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p204.2.1, p192.2.1] at h
    have hb2 := p204.2.2; simp only [Width.bits, Int.reducePow] at hb2
    rw [hD_val.1, signedBits_eq_of_lt (by omega) (by simp [Width.bits]; omega)] at h
    rcases h with ⟨_, h⟩ | ⟨hneg, _⟩
    · rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at h
      have hcalc : ((sz.D : ℤ) + 31) / 32 * 32 = 128 := by omega
      rw [hcalc] at h
      have ⟨heq, _⟩ := signedBits_w32_nonneg hb2.1 hb2.2 (by omega)
      omega
    · exact absurd (by omega : (sz.D : ℤ) ≤ 128) hneg
  -- Grid bounds & seqlen_q
  have hgx_raw := h_grid ⟨0, ()⟩
  have hgy_raw := h_grid ⟨1, ()⟩
  have hgz_raw := h_grid ⟨2, ()⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p180.2.1, p96.2.1, hzB_mem, Shape.at] at hgx_raw hgy_raw hgz_raw
  have h180_b := p180.2.2; have h196_b := p196.2.2; simp only [Width.bits, Int.reducePow] at h180_b h196_b
  have hH_lt : sz.H < 65536 := by
    rw [hH_val.1, signedBits_eq_of_lt (by omega) (by simp [Width.bits]; omega)] at hgz_raw
    omega
  have hB_lt : sz.B < 65536 := by rw [hzB_eq] at hgy_raw; omega
  have hgy : L.nctaid.y = sz.B := by rw [hzB_eq] at hgy_raw; omega
  have hgz : L.nctaid.z = sz.H := by
    rw [hH_val.1, signedBits_eq_of_lt (by omega) (by simp [Width.bits]; omega)] at hgz_raw; omega
  have hB_pos' : 0 < sz.B := by omega
  set cuPtr := paramInt L 224 .w64
  set dqaPtr := paramInt L 504 .w64
  set splitStride := paramInt L 640 .w64
  have hp224_b := p224.2.2; have hp504_b := p504.2.2; have hp640_b := p640.2.2
  have hp552_b := p552.2.2; have hp576_b := p576.2.2
  simp only [Width.bits, Int.reducePow] at hp224_b hp504_b hp640_b hp552_b hp576_b
  have h180_nonneg : 0 ≤ signedBits .w32 (paramInt L 180 .w32) := by
    by_contra hlt
    have h1 : (signedBits .w32 (paramInt L 180 .w32) + 64 - 1).tdiv 64 ≤ 0 := by
      cases hx : signedBits .w32 (paramInt L 180 .w32) + 64 - 1 with
      | ofNat n =>
        have hn : n < 64 := by rw [Int.ofNat_eq_natCast] at hx; omega
        simp only [Int.tdiv, Int.ofNat_eq_natCast]; omega
      | negSucc n => simp only [Int.tdiv, Int.ofNat_eq_natCast]; omega
    omega
  obtain ⟨h180_sb, h180_lt31⟩ := signedBits_w32_nonneg h180_b.1 h180_b.2 h180_nonneg
  have hsrnd_raw := h_srnd ()
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p180.2.1, p196.2.1] at hsrnd_raw
  rw [h180_sb, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hsrnd_raw
  have h196_nonneg : 0 ≤ signedBits .w32 (paramInt L 196 .w32) := by omega
  obtain ⟨h196_sb, h196_lt31⟩ := signedBits_w32_nonneg h196_b.1 h196_b.2 h196_nonneg
  set seqq : ℕ := (paramInt L 180 .w32).toNat
  set seqq_rnd : ℕ := (paramInt L 196 .w32).toNat
  have hseqq_z : (seqq : ℤ) = paramInt L 180 .w32 := Int.toNat_of_nonneg h180_b.1
  have hseqq_rnd_z : (seqq_rnd : ℤ) = paramInt L 196 .w32 := Int.toNat_of_nonneg h196_b.1
  have hgx : L.nctaid.x = (seqq + 63) / 64 := by
    rw [h180_sb, ← hseqq_z, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hgx_raw; omega
  have hseqq_rnd_eq : seqq_rnd = (seqq + 127) / 128 * 128 := by
    rw [h196_sb, ← hseqq_z, ← hseqq_rnd_z] at hsrnd_raw; omega
  have hseqq_lt31 : seqq < 2 ^ 31 := by omega
  have hseqq_rnd_lt31 : seqq_rnd < 2 ^ 31 := by omega
  -- Scale param (384)
  have hscale : ∃ vs, MemRead.load L.param 384 .w32 = some vs ∧
      FP.ofVal .fp32 vs = some (i.scale_softmax_rp_dropout : ExtReal 𝕜) := by
    have hsc_raw := h_scale ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.Lowering.read, SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?,
      Spec.Numerics.FloatFormat.fp32, Shape.at, HasSpecEntryType.specEntryType] at hsc_raw
    cases hl384 : MemRead.load L.param 384 .w32 with
    | none => simp [hl384, SrcValue.Same] at hsc_raw
    | some vs =>
      simp only [hl384, Option.bind_some, SrcType.decode, Spec.Lowering.srcValue_real] at hsc_raw
      injection hsc_raw with hvs
      exact ⟨vs, rfl, by rw [hvs]; rfl⟩
  have h648_sb : signedBits .w32 (sz.Nsplit : ℤ) = (sz.Nsplit : ℤ) :=
    signedBits_eq_of_lt (by omega) (by simp [Width.bits]; omega)
  have hH_sb : signedBits .w32 (sz.H : ℤ) = (sz.H : ℤ) :=
    signedBits_eq_of_lt (by omega) (by simp [Width.bits]; omega)
  have h128_sb : signedBits .w32 128 = 128 := rfl
  have hseqq_rnd_sb : signedBits .w32 (seqq_rnd : ℤ) = (seqq_rnd : ℤ) :=
    signedBits_eq_of_lt (by omega) (by simp [Width.bits]; omega)
  have hdet_raw := h_det ()
  have hdqa_mem_raw := h_dqa_mem ()
  by_cases hcu : cuPtr = 0
  · -- Non-varlen case (`cu_seqlens_q = 0`)
    have hseqq_all : ∀ b : Fin sz.B, sz.seqlen_q b = seqq := by
      intro b
      have h := h_seqq ⟨b, ()⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        p224.2.1, p180.2.1, hcu, h180_sb, Shape.at, Spec.Lowering.tensor_nil] at h
      omega
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      p224.2.1, p504.2.1, p648.2.1, p96.2.1, p204.2.1, p196.2.1, hzB_mem, hcu,
      h648_val, hH_val.1, h204_val, hzB_eq, h196_sb,
      h648_sb, hH_sb, h128_sb,
      Layout.ElemType.f32, Layout.ElemType.srcType, SrcType.ptxWidth,
      Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.fp32] at hdqa_mem_raw
    rw [← hseqq_rnd_z] at hdqa_mem_raw
    have hdqa_mem_ok : dqaPtr + 4 * (sz.Nsplit * (sz.B * seqq_rnd) * sz.H * 128 : ℕ) ≤ 2 ^ 64 := by
      push_cast; linarith only [hdqa_mem_raw]
    have hss_ok : (sz.Nsplit = 1 ∧ splitStride = 0) ∨ splitStride = ((sz.B * seqq_rnd) * sz.H * 128 : ℕ) := by
      clear hpre_orig h_seqq h_scale h_nsplit h_B h_H h_D h_cu_b h_drnd h_srnd h_cu_mem h_dqa_mem h_grid h_d_bnds
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        p224.2.1, p640.2.1, p648.2.1, p96.2.1, p204.2.1, p196.2.1, hzB_mem, hcu,
        h648_val, hH_val.1, h204_val, hzB_eq, h196_sb,
        h648_sb, hH_sb, h128_sb] at hdet_raw
      rw [← hseqq_rnd_z] at hdet_raw
      have hss_eq_zero : signedBits .w64 splitStride = 0 → splitStride = 0 := fun hz => by
        have ⟨hsb, _⟩ := signedBits_w64_nonneg hp640_b.1 hp640_b.2 (by omega); omega
      have hss_eq_pos : ∀ (n : ℕ), signedBits .w64 splitStride = (n : ℤ) → splitStride = (n : ℤ) := fun n hn => by
        have ⟨hsb, _⟩ := signedBits_w64_nonneg hp640_b.1 hp640_b.2 (by omega); omega
      cases hdm : MemRead.intAt? L.param 632 .w8 with
      | none =>
        simp only [hdm, Option.map_none, Option.bind_none, ↓reduceIte] at hdet_raw
        split_ifs at hdet_raw with h1 h2
        · exact Or.inl ⟨Nat.cast_inj.mp h1, hss_eq_zero h2⟩
        · simp at hdet_raw
        · simp at hdet_raw
      | some detv =>
        simp only [hdm, Option.map_some, Option.bind_some] at hdet_raw
        split_ifs at hdet_raw with h1 h2 h3 h4
        all_goals first
          | (exact Or.inr (hss_eq_pos (sz.B * seqq_rnd * sz.H * 128) (by push_cast; linarith only [h4])))
          | (exact Or.inl ⟨Nat.cast_inj.mp h2, hss_eq_zero h3⟩)
          | (exact Or.inl ⟨Nat.cast_inj.mp h3, hss_eq_zero h4⟩)
          | (simp at hdet_raw)
    have hss_sb : signedBits .w64 splitStride = splitStride := by
      rcases hss_ok with ⟨_, hss0⟩ | hss_def
      · rw [hss0]; rfl
      · have hlt63 : splitStride < 2 ^ 63 := by
          have hN1z : (1 : ℤ) ≤ (sz.Nsplit : ℤ) := Nat.one_le_cast.mpr hN1
          have hpos : (0 : ℤ) ≤ ((sz.B * seqq_rnd * sz.H * 128 : ℕ) : ℤ) := Nat.cast_nonneg _
          have h0 : 0 ≤ dqaPtr := hp504_b.1
          rw [hss_def]; push_cast at hdqa_mem_ok hpos ⊢
          nlinarith only [hdqa_mem_ok, hN1z, hpos, h0]
        exact signedBits_eq_of_lt hp640_b.1 (by simp [Width.bits]; omega)
    have h_dqa_load_ok : ∀ (sp : Fin sz.Nsplit) (b : Fin sz.B) (row : Fin (sz.seqlen_q b)) (h : Fin sz.H) (d : Fin sz.D)
        (batchRow : ℕ),
        (cuPtr = 0 → batchRow = (b : ℕ) * seqq_rnd) →
        (cuPtr ≠ 0 → ∃ c0 : ℕ, MemRead.load M₀ (cuPtr + 4 * (b : ℕ)).toNat .w32 = some (.int (c0 : ℤ)) ∧
          batchRow = c0 + 128 * (b : ℕ)) →
        let r := ((row : ℕ) / 64) * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ)
        let c := dqAccumColLocal ((row : ℕ) % 64) (d : ℕ)
        let addr := dqaPtr + 4 * ((sp : ℕ) * splitStride + ((batchRow + r) * (sz.H * 128) + (h : ℕ) * 128 + c : ℕ))
        0 ≤ addr ∧ addr < 2 ^ 64 ∧
        MemRead.load M₀ addr.toNat .w32 = some (.num .fp32 (i.dq_accum sp b row h d : ExtReal 𝕜)) := by
      intro sp b row h d batchRow hbr0 _
      have hbr : batchRow = (b : ℕ) * seqq_rnd := hbr0 hcu
      subst hbr
      dsimp only
      have hrow_lt : (row : ℕ) < seqq := by rw [← hseqq_all b]; exact row.isLt
      have hr_local_lt : dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ) < 64 := by unfold dqAccumRowLocal; omega
      have hc_local_lt : dqAccumColLocal ((row : ℕ) % 64) (d : ℕ) < 128 := by unfold dqAccumColLocal; omega
      have hrow_tot : ((row : ℕ) / 64) * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ) < seqq_rnd := by
        have : ((row : ℕ) / 64) * 64 + 64 ≤ (seqq + 127) / 128 * 128 := by omega
        omega
      have hidx_lt : ((b : ℕ) * seqq_rnd + (((row : ℕ) / 64) * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ))) * (sz.H * 128) +
          (h : ℕ) * 128 + dqAccumColLocal ((row : ℕ) % 64) (d : ℕ) < (sz.B * seqq_rnd) * sz.H * 128 := by
        have hb_le : (b : ℕ) + 1 ≤ sz.B := b.isLt
        have hh_le : (h : ℕ) + 1 ≤ sz.H := h.isLt
        have h1 : (b : ℕ) * seqq_rnd + (((row : ℕ) / 64) * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ)) + 1 ≤ sz.B * seqq_rnd := by
          nlinarith only [hb_le, hrow_tot]
        nlinarith only [h1, hh_le, hc_local_lt]
      have haddr_lt : dqaPtr + 4 * ((sp : ℕ) * splitStride +
          (((b : ℕ) * seqq_rnd + (((row : ℕ) / 64) * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ))) * (sz.H * 128) +
            (h : ℕ) * 128 + dqAccumColLocal ((row : ℕ) % 64) (d : ℕ) : ℕ)) < 2 ^ 64 := by
        have hidx_z : ((((b : ℕ) * seqq_rnd + (((row : ℕ) / 64) * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ))) * (sz.H * 128) +
            (h : ℕ) * 128 + dqAccumColLocal ((row : ℕ) % 64) (d : ℕ) : ℕ) : ℤ) < ((sz.B * seqq_rnd * sz.H * 128 : ℕ) : ℤ) := by
          exact_mod_cast hidx_lt
        rcases hss_ok with ⟨hN1', hss0⟩ | hss_def
        · have hsp0 : (sp : ℕ) = 0 := Nat.lt_one_iff.mp (hN1' ▸ sp.isLt)
          have hN1z : (sz.Nsplit : ℤ) = 1 := by exact_mod_cast hN1'
          rw [hsp0, hss0]; push_cast at hdqa_mem_ok hidx_z ⊢; rw [hN1z] at hdqa_mem_ok
          linarith only [hdqa_mem_ok, hidx_z]
        · have hsp_le : ((sp : ℕ) : ℤ) + 1 ≤ (sz.Nsplit : ℤ) := by exact_mod_cast sp.isLt
          have hpos : (0 : ℤ) ≤ ((sz.B * seqq_rnd * sz.H * 128 : ℕ) : ℤ) := Nat.cast_nonneg _
          rw [hss_def]; push_cast at hdqa_mem_ok hidx_z hpos ⊢
          nlinarith only [hdqa_mem_ok, hidx_z, hsp_le, hpos]
      have haddr_nn : 0 ≤ dqaPtr + 4 * ((sp : ℕ) * splitStride +
          (((b : ℕ) * seqq_rnd + (((row : ℕ) / 64) * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ))) * (sz.H * 128) +
            (h : ℕ) * 128 + dqAccumColLocal ((row : ℕ) % 64) (d : ℕ) : ℕ)) :=
        add_nonneg hp504_b.1 (mul_nonneg (by decide) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hp640_b.1) (Nat.cast_nonneg _)))
      refine ⟨haddr_nn, haddr_lt, extract_dqa_load_zero p224.2.1 p504.2.1 p640.2.1
        (by rw [hseqq_rnd_z]; exact p196.2.1) (by rw [← hH_val.1]; exact p96.2.1)
        (by rw [← h204_val]; exact p204.2.1) hcu hseqq_rnd_sb hH_sb hss_sb hpre_orig sp b row h d haddr_nn⟩
    exact ⟨⟨hN1, hN2⟩, hB_lt, hH_lt, hD_bnds_p,
      by rw [← h648_val]; exact p648.1, by rw [← hH_val.1]; exact p96.1,
      by rw [← hD_val.1]; exact p192.1, by rw [← h204_val]; exact p204.1,
      hseqq_lt31, ⟨hseqq_rnd_eq, hseqq_rnd_lt31⟩,
      by rw [hseqq_z]; exact p180.1, by rw [hseqq_rnd_z]; exact p196.1,
      hp224_b, p224.1, hp504_b, p504.1,
      hp640_b, p640.1, hp552_b, p552.1, hp576_b, p576.1,
      hgx, hgy, hgz,
      fun _ => hseqq_all, fun hne => absurd hcu hne, h_dqa_load_ok, hscale,
      hcx_lim, hcy_lim, hcz_lim⟩
  · -- Varlen case (`cu_seqlens_q ≠ 0`)
    have hcu_mem_raw := h_cu_mem ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p224.2.1, hzB_mem, hcu, hzB_eq] at hcu_mem_raw
    have hcu_mem_ok : cuPtr + 4 * (sz.B + 1 : ℕ) ≤ 2 ^ 64 := by push_cast; linarith only [hcu_mem_raw]
    have htot_ex : ∃ zT, MemRead.intAt? L.param 212 .w32 = some zT := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p224.2.1, hcu,
        Layout.ElemType.f32, Layout.ElemType.srcType, SrcType.ptxWidth,
        Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.fp32] at hdqa_mem_raw
      cases hm : MemRead.intAt? L.param 212 .w32 with
      | none => simp [hm] at hdqa_mem_raw
      | some zT => exact ⟨zT, rfl⟩
    obtain ⟨zT, hzT_mem⟩ := htot_ex
    have hcu_b_all : ∀ b : Fin sz.B, ∃ c0 c1 : ℕ,
        MemRead.load M₀ (cuPtr + 4 * (b : ℕ)).toNat .w32 = some (.int (c0 : ℤ)) ∧
        MemRead.load M₀ (cuPtr + 4 * ((b : ℕ) + 1)).toNat .w32 = some (.int (c1 : ℤ)) ∧
        c0 ≤ c1 ∧ c1 < 2 ^ 31 ∧ (c1 : ℤ) ≤ signedBits .w32 zT ∧ c1 - c0 = sz.seqlen_q b ∧ c1 - c0 ≤ seqq := by
      intro b
      have hb1 := h_cu_b ⟨b, ()⟩
      have hb2 := h_seqq ⟨b, ()⟩
      have hp0 : ¬ (cuPtr + (b : ℤ) * 4 < 0) := by omega
      have hp1 : ¬ (cuPtr + ↑((b : ℕ) + 1) * 4 < 0) := by push_cast; omega
      have heq0 : (cuPtr + (b : ℤ) * 4).toNat = (cuPtr + 4 * (b : ℕ)).toNat := congrArg Int.toNat (by rw [mul_comm])
      have heq1 : (cuPtr + ↑((b : ℕ) + 1) * 4).toNat = (cuPtr + 4 * ((b : ℕ) + 1)).toNat := congrArg Int.toNat (by push_cast; rw [mul_comm])
      rcases hcb0 : MemRead.intAt? M₀ (cuPtr + 4 * (b : ℕ)).toNat .w32 with _ | z0
      · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
          p224.2.1, p180.2.1, hcu, hp0, hp1, heq0, heq1, hcb0] at hb2
        rcases hcb1 : MemRead.intAt? M₀ (cuPtr + 4 * ((b : ℕ) + 1)).toNat .w32 with _ | z1 <;> simp [hcb1] at hb2
      · rcases hcb1 : MemRead.intAt? M₀ (cuPtr + 4 * ((b : ℕ) + 1)).toNat .w32 with _ | z1
        · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
            p224.2.1, p180.2.1, hcu, hp0, hp1, heq0, heq1, hcb0, hcb1] at hb2
        · lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
            p224.2.1, p180.2.1, hzT_mem, hcu, h180_sb, hp0, hp1, heq0, heq1, hcb0, hcb1] at hb1 hb2
          have hl0 : MemRead.load M₀ (cuPtr + 4 * (b : ℕ)).toNat .w32 = some (.int z0) := by
            unfold MemRead.intAt? at hcb0
            cases hl : MemRead.load M₀ (cuPtr + 4 * (b : ℕ)).toNat .w32 <;> simp [hl] at hcb0
            rename_i v; cases v <;> simp at hcb0; subst hcb0; rfl
          have hl1 : MemRead.load M₀ (cuPtr + 4 * ((b : ℕ) + 1)).toNat .w32 = some (.int z1) := by
            unfold MemRead.intAt? at hcb1
            cases hl : MemRead.load M₀ (cuPtr + 4 * ((b : ℕ) + 1)).toNat .w32 <;> simp [hl] at hcb1
            rename_i v; cases v <;> simp at hcb1; subst hcb1; rfl
          have hz0_b := hM _ .w32 z0 hl0
          have hz1_b := hM _ .w32 z1 hl1
          simp only [Width.bits, Int.reducePow] at hz0_b hz1_b
          have hok : 0 ≤ signedBits .w32 z0 ∧ signedBits .w32 z0 ≤ signedBits .w32 z1 ∧
              signedBits .w32 z1 ≤ signedBits .w32 zT ∧
              signedBits .w32 z1 - signedBits .w32 z0 ≤ paramInt L 180 .w32 := by
            rcases hb1 with hb1 | ⟨_, hb1, _⟩ <;> split_ifs at hb1 <;> simp_all
          obtain ⟨hz0_sb, hz0_lt⟩ := signedBits_w32_nonneg hz0_b.1 hz0_b.2 hok.1
          obtain ⟨hz1_sb, hz1_lt⟩ := signedBits_w32_nonneg hz1_b.1 hz1_b.2 (le_trans hok.1 hok.2.1)
          rw [hz0_sb, hz1_sb] at hok hb2
          refine ⟨z0.toNat, z1.toNat, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rwa [Int.toNat_of_nonneg hz0_b.1]
          · rwa [Int.toNat_of_nonneg hz1_b.1]
          · omega
          · omega
          · omega
          · omega
          · omega
    obtain ⟨c0_0, c1_0, _, _, _, _, htot_nn_raw, _, _⟩ := hcu_b_all ⟨0, hB_pos'⟩
    have htot_nn : 0 ≤ signedBits .w32 zT := by omega
    set total_q : ℕ := (signedBits .w32 zT).toNat
    have htot_z : (total_q : ℤ) = signedBits .w32 zT := Int.toNat_of_nonneg htot_nn
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      p224.2.1, p504.2.1, p648.2.1, p96.2.1, p204.2.1, hzB_mem, hzT_mem, hcu,
      h648_val, hH_val.1, h204_val, hzB_eq, h648_sb, hH_sb, h128_sb,
      Layout.ElemType.f32, Layout.ElemType.srcType, SrcType.ptxWidth,
      Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.fp32] at hdqa_mem_raw
    rw [← htot_z] at hdqa_mem_raw
    have hdqa_mem_ok : dqaPtr + 4 * (sz.Nsplit * (total_q + 128 * sz.B) * sz.H * 128 : ℕ) ≤ 2 ^ 64 := by
      push_cast; linarith only [hdqa_mem_raw]
    have hss_ok : (sz.Nsplit = 1 ∧ splitStride = 0) ∨ splitStride = ((total_q + 128 * sz.B) * sz.H * 128 : ℕ) := by
      clear hpre_orig h_seqq h_scale h_nsplit h_B h_H h_D h_cu_b h_drnd h_srnd h_cu_mem h_dqa_mem h_grid h_d_bnds hcu_b_all
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        p224.2.1, p640.2.1, p648.2.1, p96.2.1, p204.2.1, hzB_mem, hzT_mem, hcu,
        h648_val, hH_val.1, h204_val, hzB_eq, h648_sb, hH_sb, h128_sb] at hdet_raw
      rw [← htot_z] at hdet_raw
      have hss_eq_zero : signedBits .w64 splitStride = 0 → splitStride = 0 := fun hz => by
        have ⟨hsb, _⟩ := signedBits_w64_nonneg hp640_b.1 hp640_b.2 (by omega); omega
      have hss_eq_pos : ∀ (n : ℕ), signedBits .w64 splitStride = (n : ℤ) → splitStride = (n : ℤ) := fun n hn => by
        have ⟨hsb, _⟩ := signedBits_w64_nonneg hp640_b.1 hp640_b.2 (by omega); omega
      cases hdm : MemRead.intAt? L.param 632 .w8 with
      | none =>
        simp only [hdm, Option.map_none, Option.bind_none, ↓reduceIte] at hdet_raw
        split_ifs at hdet_raw with h1 h2
        · exact Or.inl ⟨Nat.cast_inj.mp h1, hss_eq_zero h2⟩
        · simp at hdet_raw
        · simp at hdet_raw
      | some detv =>
        simp only [hdm, Option.map_some, Option.bind_some] at hdet_raw
        split_ifs at hdet_raw with h1 h2 h3 h4
        all_goals first
          | (exact Or.inr (hss_eq_pos ((total_q + 128 * sz.B) * sz.H * 128) (by push_cast; linarith only [h4])))
          | (exact Or.inl ⟨Nat.cast_inj.mp h2, hss_eq_zero h3⟩)
          | (exact Or.inl ⟨Nat.cast_inj.mp h3, hss_eq_zero h4⟩)
          | (simp at hdet_raw)
    have hss_sb : signedBits .w64 splitStride = splitStride := by
      rcases hss_ok with ⟨_, hss0⟩ | hss_def
      · rw [hss0]; rfl
      · have hlt63 : splitStride < 2 ^ 63 := by
          have hN1z : (1 : ℤ) ≤ (sz.Nsplit : ℤ) := Nat.one_le_cast.mpr hN1
          have hpos : (0 : ℤ) ≤ (((total_q + 128 * sz.B) * sz.H * 128 : ℕ) : ℤ) := Nat.cast_nonneg _
          have h0 : 0 ≤ dqaPtr := hp504_b.1
          rw [hss_def]; push_cast at hdqa_mem_ok hpos ⊢
          nlinarith only [hdqa_mem_ok, hN1z, hpos, h0]
        exact signedBits_eq_of_lt hp640_b.1 (by simp [Width.bits]; omega)
    have h_dqa_load_ok : ∀ (sp : Fin sz.Nsplit) (b : Fin sz.B) (row : Fin (sz.seqlen_q b)) (h : Fin sz.H) (d : Fin sz.D)
        (batchRow : ℕ),
        (cuPtr = 0 → batchRow = (b : ℕ) * seqq_rnd) →
        (cuPtr ≠ 0 → ∃ c0 : ℕ, MemRead.load M₀ (cuPtr + 4 * (b : ℕ)).toNat .w32 = some (.int (c0 : ℤ)) ∧
          batchRow = c0 + 128 * (b : ℕ)) →
        let r := ((row : ℕ) / 64) * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ)
        let c := dqAccumColLocal ((row : ℕ) % 64) (d : ℕ)
        let addr := dqaPtr + 4 * ((sp : ℕ) * splitStride + ((batchRow + r) * (sz.H * 128) + (h : ℕ) * 128 + c : ℕ))
        0 ≤ addr ∧ addr < 2 ^ 64 ∧
        MemRead.load M₀ addr.toNat .w32 = some (.num .fp32 (i.dq_accum sp b row h d : ExtReal 𝕜)) := by
      intro sp b row h d batchRow _ hbr_nz
      obtain ⟨c0, hc0_load, hbr⟩ := hbr_nz hcu
      subst hbr
      obtain ⟨c0', c1', hc0'_load, _, hc01, hc1_31, hc1_tot, hdiff, _⟩ := hcu_b_all b
      rw [hc0_load, Option.some.injEq, Val.int.injEq] at hc0'_load
      have hc0_eq : c0 = c0' := by omega
      subst hc0_eq
      dsimp only
      have hr_local_lt : dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ) < 64 := by unfold dqAccumRowLocal; omega
      have hc_local_lt : dqAccumColLocal ((row : ℕ) % 64) (d : ℕ) < 128 := by unfold dqAccumColLocal; omega
      have hrow_lt : (row : ℕ) < c1' - c0 := by rw [hdiff]; exact row.isLt
      have hrow_tot : c0 + 128 * (b : ℕ) + (((row : ℕ) / 64) * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ)) <
          total_q + 128 * sz.B := by
        have hb_lt : (b : ℕ) + 1 ≤ sz.B := b.isLt
        have h1 : ((row : ℕ) / 64) * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ) < (c1' - c0) + 64 := by omega
        omega
      have hidx_lt : (c0 + 128 * (b : ℕ) + (((row : ℕ) / 64) * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ))) * (sz.H * 128) +
          (h : ℕ) * 128 + dqAccumColLocal ((row : ℕ) % 64) (d : ℕ) < (total_q + 128 * sz.B) * sz.H * 128 := by
        have hh_le : (h : ℕ) + 1 ≤ sz.H := h.isLt
        nlinarith only [hrow_tot, hh_le, hc_local_lt]
      have haddr_lt : dqaPtr + 4 * ((sp : ℕ) * splitStride +
          ((c0 + 128 * (b : ℕ) + (((row : ℕ) / 64) * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ))) * (sz.H * 128) +
            (h : ℕ) * 128 + dqAccumColLocal ((row : ℕ) % 64) (d : ℕ) : ℕ)) < 2 ^ 64 := by
        have hidx_z : (((c0 + 128 * (b : ℕ) + (((row : ℕ) / 64) * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ))) * (sz.H * 128) +
            (h : ℕ) * 128 + dqAccumColLocal ((row : ℕ) % 64) (d : ℕ) : ℕ) : ℤ) < (((total_q + 128 * sz.B) * sz.H * 128 : ℕ) : ℤ) := by
          exact_mod_cast hidx_lt
        rcases hss_ok with ⟨hN1', hss0⟩ | hss_def
        · have hsp0 : (sp : ℕ) = 0 := Nat.lt_one_iff.mp (hN1' ▸ sp.isLt)
          have hN1z : (sz.Nsplit : ℤ) = 1 := by exact_mod_cast hN1'
          rw [hsp0, hss0]; push_cast at hdqa_mem_ok hidx_z ⊢; rw [hN1z] at hdqa_mem_ok
          linarith only [hdqa_mem_ok, hidx_z]
        · have hsp_le : ((sp : ℕ) : ℤ) + 1 ≤ (sz.Nsplit : ℤ) := by exact_mod_cast sp.isLt
          have hpos : (0 : ℤ) ≤ (((total_q + 128 * sz.B) * sz.H * 128 : ℕ) : ℤ) := Nat.cast_nonneg _
          rw [hss_def]; push_cast at hdqa_mem_ok hidx_z hpos ⊢
          nlinarith only [hdqa_mem_ok, hidx_z, hsp_le, hpos]
      have haddr_nn : 0 ≤ dqaPtr + 4 * ((sp : ℕ) * splitStride +
          ((c0 + 128 * (b : ℕ) + (((row : ℕ) / 64) * 64 + dqAccumRowLocal ((row : ℕ) % 64) (d : ℕ))) * (sz.H * 128) +
            (h : ℕ) * 128 + dqAccumColLocal ((row : ℕ) % 64) (d : ℕ) : ℕ)) :=
        add_nonneg hp504_b.1 (mul_nonneg (by decide) (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hp640_b.1) (Nat.cast_nonneg _)))
      refine ⟨haddr_nn, haddr_lt, extract_dqa_load_nz p224.2.1 p504.2.1 p640.2.1
        (by rw [← hH_val.1]; exact p96.2.1) (by rw [← h204_val]; exact p204.2.1)
        hcu hp224_b.1 hH_sb hss_sb hpre_orig sp b row h d c0 (by omega) hc0_load haddr_nn⟩
    exact ⟨⟨hN1, hN2⟩, hB_lt, hH_lt, hD_bnds_p,
      by rw [← h648_val]; exact p648.1, by rw [← hH_val.1]; exact p96.1,
      by rw [← hD_val.1]; exact p192.1, by rw [← h204_val]; exact p204.1,
      hseqq_lt31, ⟨hseqq_rnd_eq, hseqq_rnd_lt31⟩,
      by rw [hseqq_z]; exact p180.1, by rw [hseqq_rnd_z]; exact p196.1,
      hp224_b, p224.1, hp504_b, p504.1,
      hp640_b, p640.1, hp552_b, p552.1, hp576_b, p576.1,
      hgx, hgy, hgz,
      fun hz => absurd hz hcu,
      fun _ => ⟨total_q, hcu_mem_ok, fun b => by
        obtain ⟨c0, c1, hl0, hl1, h01, h1_31, h1_tot, hdiff, hle⟩ := hcu_b_all b
        exact ⟨c0, c1, hl0, hl1, h01, h1_31, by omega, hdiff, hle⟩⟩,
      h_dqa_load_ok, hscale, hcx_lim, hcy_lim, hcz_lim⟩

/-! ## 4. Global `dq_accum` Address Evaluation (`t_14..t_23`), 32 Folds, & 8 Producers -/

private theorem exactVal_add_s64_mod {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {xa xb : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) (hb : exactVal env M₀ b = some (.int xb)) :
    exactVal env M₀ (.app2 (.ibin .add { basic := .s, width := .w64 }) a b) =
      some (.int ((xa + xb) % 2 ^ 64)) := by
  refine exactVal_app2_int rfl ha hb ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [↓reduceIte, Width.bits]
  congr 1; rw [Int.add_emod, toSigned_w64_mod, toSigned_w64_mod, ← Int.add_emod]

private theorem exactVal_add_b64_mod {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {xa xb : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) (hb : exactVal env M₀ b = some (.int xb)) :
    exactVal env M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) a b) =
      some (.int ((xa + xb) % 2 ^ 64)) := by
  refine exactVal_app2_int rfl ha hb ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [reduceCtorEq, ↓reduceIte, Width.bits]

private theorem exactVal_mulLo_s64_mod {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {xa xb : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) (hb : exactVal env M₀ b = some (.int xb)) :
    exactVal env M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) a b) =
      some (.int ((xa * xb) % 2 ^ 64)) := by
  refine exactVal_app2_int rfl ha hb ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [↓reduceIte, Width.bits]
  congr 1; rw [Int.mul_emod, toSigned_w64_mod, toSigned_w64_mod, ← Int.mul_emod]

private theorem exactVal_shl_b64_2 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {xa : ℤ}
    (ha : exactVal env M₀ a = some (.int xa)) :
    exactVal env M₀ (.app2 (.shl { basic := .b, width := .w64 }) a (.const 2)) =
      some (.int ((xa * 4) % 2 ^ 64)) := by
  refine exactVal_app2_int rfl ha (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, Width.bits]; norm_num

private theorem exactVal_cvt_u32_to_u64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {xa : ℤ} (h0 : 0 ≤ xa) (hlt : xa < 2 ^ 32)
    (ha : exactVal env M₀ a = some (.int xa)) :
    exactVal env M₀ (.app1 (.cvt false .w32 false .w64 .w64) a) = some (.int xa) := by
  refine exactVal_app1_int rfl ha ?_
  dsimp only [Fn1.eval]; simp only [Width.bits, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, and_false]
  congr 1; omega

private theorem exactVal_cvt_s32_to_s64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {xa : ℤ} (h0 : 0 ≤ xa) (hlt : xa < 2 ^ 31)
    (ha : exactVal env M₀ a = some (.int xa)) :
    exactVal env M₀ (.app1 (.cvt true .w32 true .w64 .w64) a) = some (.int xa) := by
  refine exactVal_app1_int rfl ha ?_
  dsimp only [Fn1.eval]; simp only [Width.bits, ↓reduceIte, ne_eq, not_true_eq_false, and_false]
  rw [Int.emod_eq_of_lt h0 (by omega), toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
  congr 1; rw [Int.emod_eq_of_lt h0 (by omega), Int.emod_eq_of_lt h0 (by omega)]

private theorem exactVal_cvt_s32_to_u64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {xa : ℤ} (h0 : 0 ≤ xa) (hlt : xa < 2 ^ 31)
    (ha : exactVal env M₀ a = some (.int xa)) :
    exactVal env M₀ (.app1 (.cvt true .w32 false .w64 .w64) a) = some (.int xa) := by
  refine exactVal_app1_int rfl ha ?_
  dsimp only [Fn1.eval]; simp only [Width.bits, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, and_false, false_and]
  rw [Int.emod_eq_of_lt h0 (by omega), toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
  congr 1; rw [Int.emod_eq_of_lt h0 (by omega), Int.emod_eq_of_lt h0 (by omega)]

private theorem exactVal_cvt_u64_to_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {xa : ℤ} (h0 : 0 ≤ xa) (hlt : xa < 2 ^ 32)
    (ha : exactVal env M₀ a = some (.int xa)) :
    exactVal env M₀ (.app1 (.cvt false .w64 false .w32 .w32) a) = some (.int xa) := by
  refine exactVal_app1_int rfl ha ?_
  dsimp only [Fn1.eval]; simp only [Width.bits, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, and_false]
  congr 1; omega

private theorem exactVal_t0_of_param {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {N : Nat}
    (hp648 : env (.param 648 .w32) = some (.int (N : ℤ))) (hN1 : 1 ≤ N) (hN2 : N ≤ 132) :
    exactVal env M₀ t_0 = some (.int 0) := by
  refine exactVal_app2_int rfl (by rw [exactVal_var, hp648]) (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, Cmp.eval, ITy.read]; simp only [↓reduceIte]
  rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega),
      toSigned_of_lt (w := .w32) (by decide)]
  simp only [show ¬ ((N : ℤ) < 1) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem exactVal_t1_of_param {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {N : Nat}
    (hp648 : env (.param 648 .w32) = some (.int (N : ℤ))) (hN1 : 1 ≤ N) (hN2 : N ≤ 132) :
    exactVal env M₀ t_1 = some (.int (N : ℤ)) := by
  have h1 := exactVal_cvt_u32_to_u64 (env := env) (M₀ := M₀) (a := .var (.param 648 .w32)) (xa := (N : ℤ)) (by omega) (by omega) (by rw [exactVal_var, hp648])
  have h2 := exactVal_app2_int (f := .ibin .sub { basic := .s, width := .w64 }) rfl h1 (exactVal_const _ _ 1)
    (z := (N : ℤ) - 1) (by
      dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [↓reduceIte]
      rw [toSigned_of_lt (w := .w64) (by simp [Width.bits]; omega), toSigned_of_lt (w := .w64) (by decide)]
      congr 1; simp [Width.bits]; omega)
  refine exactVal_app2_int rfl h2 (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [↓reduceIte]
  rw [toSigned_of_lt (w := .w64) (by simp [Width.bits]; omega), toSigned_of_lt (w := .w64) (by decide)]
  congr 1; simp [Width.bits]; omega

set_option maxHeartbeats 1200000 in
/-- Evaluates `t_2, t_5, t_6` and returns `batchRow` (equal to `b * seqq_rnd` when non-varlen,
or `cu_seqlens_q[b] + 128 * b` when varlen) in any environment agreeing with `L` and `cid`. -/
private theorem eval_batch_and_dqa {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : (memSpec (𝕜 := 𝕜)).In sz} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t' k : Nat}
    (cf : ConvFacts L M₀ sz i)
    (hcx_in : 64 * cid.x < 2 ^ 31)
    (hgrid_b : cid.y < sz.B) (hgrid_h : cid.z < sz.H) (ht' : t' < 256) (hk : k < sz.Nsplit)
    (hcy : env (.sreg .ctaidY) = some (.int cid.y))
    (hcx : env (.sreg .ctaidX) = some (.int cid.x))
    (hcz : env (.sreg .ctaidZ) = some (.int cid.z))
    (htid : env .tid = some (.int t'))
    (hiter : env (.iter 0) = some (.int k))
    (hp96 : env (.param 96 .w32) = some (.int (sz.H : ℤ)))
    (hp196 : env (.param 196 .w32) = some (.int (seqqRndOf L : ℤ)))
    (hp204 : env (.param 204 .w32) = some (.int 128))
    (hp224 : env (.param 224 .w64) = some (.int (cuPtrOf L)))
    (hp504 : env (.param 504 .w64) = some (.int (dqaPtrOf L)))
    (hp640 : env (.param 640 .w64) = some (.int (splitStrideOf L))) :
    ∃ batchRow : ℕ,
      (cuPtrOf L = 0 → batchRow = cid.y * seqqRndOf L) ∧
      (cuPtrOf L ≠ 0 → ∃ c0 : ℕ, MemRead.load M₀ (cuPtrOf L + 4 * cid.y).toNat .w32 = some (.int (c0 : ℤ)) ∧
        batchRow = c0 + 128 * cid.y) ∧
      let base (q g : ℕ) : ℤ :=
        (dqaPtrOf L + 4 * ((k : ℤ) * splitStrideOf L +
          ((batchRow + (64 * cid.x + 8 * q + t' / 32)) * (sz.H * 128) + cid.z * 128 + (32 * g + t' % 32) : ℕ))) % 2 ^ 64
      exactVal env M₀ t_14 = some (.int (base 0 3)) ∧
      exactVal env M₀ t_16 = some (.int (base 1 3)) ∧
      exactVal env M₀ t_18 = some (.int (base 2 0)) ∧
      exactVal env M₀ t_19 = some (.int (base 3 0)) ∧
      exactVal env M₀ t_20 = some (.int (base 4 0)) ∧
      exactVal env M₀ t_21 = some (.int (base 5 0)) ∧
      exactVal env M₀ t_22 = some (.int (base 6 0)) ∧
      exactVal env M₀ t_23 = some (.int (base 7 0)) := by
  have hB_lt := cf.hB_lt; have hH_lt := cf.hH_lt
  have ht7 : exactVal env M₀ t_7 = some (.int ((sz.H * 128 : ℕ) : ℤ)) := by
    refine exactVal_app2_int rfl (by rw [exactVal_var, hp96]) (by rw [exactVal_var, hp204]) ?_
    dsimp only [Fn2.eval, ITy.read]; simp only [↓reduceIte]
    rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega),
        toSigned_of_lt (w := .w32) (by decide)]
    congr 1; push_cast; rw [Int.emod_eq_of_lt (by positivity) (by simp [Width.bits]; omega)]
  have ht9 : exactVal env M₀ t_9 = some (.int (cid.y : ℤ)) :=
    exactVal_cvt_u32_to_u64 (by omega) (by omega) (by rw [exactVal_var, hcy])
  have ht10 : exactVal env M₀ t_10 = some (.int (sz.H : ℤ)) :=
    exactVal_cvt_s32_to_s64 (by omega) (by omega) (by rw [exactVal_var, hp96])
  have ht11 : exactVal env M₀ t_11 = some (.int 128) :=
    exactVal_cvt_s32_to_s64 (by omega) (by decide) (by rw [exactVal_var, hp204])
  have ht12 : exactVal env M₀ t_12 = some (.int ((64 * cid.x : ℕ) : ℤ)) := by
    refine exactVal_app2_int rfl (by rw [exactVal_var, hcx]) (exactVal_const _ _ _) ?_
    dsimp only [Fn2.eval, Width.bits]; norm_num
    rw [show (cid.x : ℤ) * 64 = ((64 * cid.x : ℕ) : ℤ) by push_cast; ring]
    exact Int.emod_eq_of_lt (by positivity) (by omega)
  have ht13 : exactVal env M₀ t_13 = some (.int 128) :=
    exactVal_cvt_u64_to_u32 (by omega) (by decide) ht11
  have ht15 : exactVal env M₀ t_15 = some (.int ((sz.H * 128 : ℕ) : ℤ)) := by
    refine exactVal_app2_int rfl (by rw [exactVal_var, hp204]) (by rw [exactVal_var, hp96]) ?_
    dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [↓reduceIte]
    rw [toSigned_of_lt (w := .w32) (by decide), toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
    congr 1; simp only [Width.bits]; push_cast; rw [mul_comm, Int.emod_eq_of_lt (by positivity) (by omega)]
  have ht17 : exactVal env M₀ t_17 = some (.int ((32 * sz.H * 128 : ℕ) : ℤ)) := by
    refine exactVal_app2_int rfl ht15 (exactVal_const _ _ _) ?_
    dsimp only [Fn2.eval, ITy.read]; simp only [↓reduceIte]
    rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega), toSigned_of_lt (w := .w32) (by decide)]
    congr 1; simp only [Width.bits]; push_cast
    rw [show (sz.H : ℤ) * 128 * 32 = 32 * (sz.H : ℤ) * 128 by ring, Int.emod_eq_of_lt (by positivity) (by omega)]
  have hstep16 : exactVal env M₀ (.app2 (.mulWide { basic := .s, width := .w32 })
      (.app2 (.shl { basic := .b, width := .w32 }) t_15 (.const 3)) (.const 4)) =
      some (.int ((32 * sz.H * 128 : ℕ) : ℤ)) := by
    have hsh : exactVal env M₀ (.app2 (.shl { basic := .b, width := .w32 }) t_15 (.const 3)) =
        some (.int ((8 * sz.H * 128 : ℕ) : ℤ)) := by
      refine exactVal_app2_int rfl ht15 (exactVal_const _ _ _) ?_
      dsimp only [Fn2.eval, Width.bits]; norm_num
      rw [show (sz.H : ℤ) * 128 * 8 = 8 * (sz.H : ℤ) * 128 by ring]; exact Int.emod_eq_of_lt (by positivity) (by omega)
    refine exactVal_app2_int rfl hsh (exactVal_const _ _ _) ?_
    dsimp only [Fn2.eval, ITy.read]; simp only [↓reduceIte]
    rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega), toSigned_of_lt (w := .w32) (by decide)]
    congr 1; simp only [Width.bits]; push_cast
    rw [show 8 * (sz.H : ℤ) * 128 * 4 = 32 * (sz.H : ℤ) * 128 by ring, Int.emod_eq_of_lt (by positivity) (by omega)]
  -- Common 3rd & 4th inner terms of `t_14`: `128 * cid.z` and `(128 * H) * (t'/32) + (t'%32)`
  have hhead_term : exactVal env M₀ (.app1 (.cvt true .w32 true .w64 .w64)
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) t_13 (.var (.sreg .ctaidZ)))) =
      some (.int ((cid.z * 128 : ℕ) : ℤ)) := by
    have hm : exactVal env M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) t_13 (.var (.sreg .ctaidZ))) =
        some (.int ((cid.z * 128 : ℕ) : ℤ)) := by
      refine exactVal_app2_int rfl ht13 (by rw [exactVal_var, hcz]) ?_
      dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [↓reduceIte]
      rw [toSigned_of_lt (w := .w32) (by decide), toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
      congr 1; simp only [Width.bits]; push_cast; rw [mul_comm, Int.emod_eq_of_lt (by positivity) (by omega)]
    exact exactVal_cvt_s32_to_s64 (by positivity) (by omega) hm
  have htid_term : exactVal env M₀ (.app1 (.cvt true .w32 true .w64 .w64)
      (.app3 (.madLo { basic := .s, width := .w32 })
        (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) t_13 (.app1 (.cvt false .w64 false .w32 .w32) t_10))
        (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 5))
        (.app2 (.ibin .and { basic := .b, width := .w32 }) (.var .tid) (.const 31)))) =
      some (.int (((t' / 32) * (sz.H * 128) + t' % 32 : ℕ) : ℤ)) := by
    have ht10_32 := exactVal_cvt_u64_to_u32 (by omega) (by omega) ht10
    have hdh : exactVal env M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) t_13 (.app1 (.cvt false .w64 false .w32 .w32) t_10)) =
        some (.int ((sz.H * 128 : ℕ) : ℤ)) := by
      refine exactVal_app2_int rfl ht13 ht10_32 ?_
      dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [↓reduceIte]
      rw [toSigned_of_lt (w := .w32) (by decide), toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
      congr 1; simp only [Width.bits]; push_cast; rw [mul_comm, Int.emod_eq_of_lt (by positivity) (by omega)]
    have hshr5 : exactVal env M₀ (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 5)) =
        some (.int ((t' / 32 : ℕ) : ℤ)) := by
      have h := exactVal_shr_u32_c (env := env) (M₀ := M₀) (x := .var .tid) (xv := t') (by rw [exactVal_var, htid]) (k := 5) (by decide)
      rwa [Nat.shiftRight_eq_div_pow, show 2 ^ 5 = 32 from rfl, Nat.mod_eq_of_lt (by omega)] at h
    have hand31 : exactVal env M₀ (.app2 (.ibin .and { basic := .b, width := .w32 }) (.var .tid) (.const 31)) =
        some (.int ((t' % 32 : ℕ) : ℤ)) := by
      refine exactVal_app2_int rfl (by rw [exactVal_var, htid]) (exactVal_const _ _ _) ?_
      dsimp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, Option.map]; simp only [reduceCtorEq, ↓reduceIte]
      congr 1
      have h1 : (t' : ℤ) % 2 ^ 32 = (t' : ℤ) := by omega
      have h2 : (31 : ℤ) % 2 ^ 32 = 31 := by decide
      rw [h1, h2, Int.toNat_natCast, show (31 : ℤ).toNat = 31 from rfl,
          show t' &&& 31 = t' % 32 by rw [show (31 : ℕ) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]]
      omega
    have hmad : exactVal env M₀ (.app3 (.madLo { basic := .s, width := .w32 })
        (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) t_13 (.app1 (.cvt false .w64 false .w32 .w32) t_10))
        (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 5))
        (.app2 (.ibin .and { basic := .b, width := .w32 }) (.var .tid) (.const 31))) =
        some (.int (((t' / 32) * (sz.H * 128) + t' % 32 : ℕ) : ℤ)) := by
      unfold exactVal at hdh hshr5 hand31 ⊢
      rw [readExp_of_readsMath_false rfl]
      simp only [readExpChildren, SymTerm.evalVal, Option.bind_eq_bind, hdh, hshr5, hand31, Option.bind_some,
        Fn3.evalVal_int (𝕜 := 𝕜) (f := .madLo { basic := .s, width := .w32 }) rfl]
      dsimp only [Fn3.eval, ITy.read]
      simp only [Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
      have hlt31 : ((sz.H * 128 : ℕ) : ℤ) * ((t' / 32 : ℕ) : ℤ) + ((t' % 32 : ℕ) : ℤ) < 2 ^ 31 := by
        have : t' / 32 < 8 := by omega
        have : t' % 32 < 32 := by omega
        push_cast; nlinarith
      rw [Int.emod_eq_of_lt (by positivity) (by omega)]
      push_cast; ring
    have hlt31' : ((t' / 32) * (sz.H * 128) + t' % 32 : ℕ) < 2 ^ 31 := by
      have : t' / 32 < 8 := by omega
      have : t' % 32 < 32 := by omega
      nlinarith
    exact exactVal_cvt_s32_to_s64 (by positivity) (by exact_mod_cast hlt31') hmad
  -- SplitStride * k term
  have hk_term : exactVal env M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.iter 0))
      (.app2 (.shl { basic := .b, width := .w64 }) (.var (.param 640 .w64)) (.const 2))) =
      some (.int (((k : ℤ) * (splitStrideOf L * 4)) % 2 ^ 64)) := by
    have hsh := exactVal_shl_b64_2 (env := env) (M₀ := M₀) (a := .var (.param 640 .w64)) (by rw [exactVal_var, hp640])
    have hm := exactVal_mulLo_s64_mod (by rw [exactVal_var, hiter]) hsh
    rwa [Int.mul_emod, Int.emod_emod, ← Int.mul_emod] at hm
  -- Now construct `batchRow` and evaluate `t_14` in both `cuPtr = 0` and `cuPtr ≠ 0`!
  have h14_from_batch : ∀ (batchRow : ℕ)
      (hinner : exactVal env M₀ (.app2 (.ibin .add { basic := .s, width := .w64 })
          (SymTerm.app3 .selp t_6 (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 }) t_7 t_8)
            (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 })
              (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 })
                  (SymTerm.app1 (.cvt true .w32 false .w64 .w64) (.var (.param 196 .w32))) t_9) t_10) t_11))
          (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 })
            (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
              (SymTerm.app3 .selp t_2 (.const 0)
                (SymTerm.app1 (.cvt false .w32 false .w64 .w64)
                  (SymTerm.app2 (.shl { basic := .b, width := .w32 })
                    (SymTerm.app1 (.cvt false .w64 false .w32 .w32) t_9) (.const 7))))
              (SymTerm.app1 (.cvt false .w32 false .w64 .w64) t_12)) t_7)) =
        some (.int ((((batchRow + 64 * cid.x) * (sz.H * 128) : ℕ) : ℤ) % 2 ^ 64))),
      let base (q g : ℕ) : ℤ :=
        (dqaPtrOf L + 4 * ((k : ℤ) * splitStrideOf L +
          ((batchRow + (64 * cid.x + 8 * q + t' / 32)) * (sz.H * 128) + cid.z * 128 + (32 * g + t' % 32) : ℕ))) % 2 ^ 64
      exactVal env M₀ t_14 = some (.int (base 0 3)) ∧
      exactVal env M₀ t_16 = some (.int (base 1 3)) ∧
      exactVal env M₀ t_18 = some (.int (base 2 0)) ∧
      exactVal env M₀ t_19 = some (.int (base 3 0)) ∧
      exactVal env M₀ t_20 = some (.int (base 4 0)) ∧
      exactVal env M₀ t_21 = some (.int (base 5 0)) ∧
      exactVal env M₀ t_22 = some (.int (base 6 0)) ∧
      exactVal env M₀ t_23 = some (.int (base 7 0)) := by
    intro batchRow hinner
    dsimp only
    have ha1 := exactVal_add_s64_mod hinner hhead_term
    have ha2 := exactVal_add_s64_mod ha1 htid_term
    have hsh2 := exactVal_shl_b64_2 ha2
    have ha3 := exactVal_add_s64_mod hsh2 (by rw [exactVal_var, hp504])
    have ha4 := exactVal_add_s64_mod ha3 (exactVal_const env M₀ 384)
    have ht14_raw := exactVal_add_s64_mod ha4 hk_term
    have ht14 : exactVal env M₀ t_14 = some (.int
        ((dqaPtrOf L + 4 * ((k : ℤ) * splitStrideOf L +
          ((batchRow + (64 * cid.x + 8 * 0 + t' / 32)) * (sz.H * 128) + cid.z * 128 + (32 * 3 + t' % 32) : ℕ))) % 2 ^ 64)) := by
      convert ht14_raw using 2; congr 1
      have hmod : ∀ a b : ℤ, (a % 2 ^ 64 + b) % 2 ^ 64 = (a + b) % 2 ^ 64 := fun a b => by
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      have hmodR : ∀ a b : ℤ, (a + b % 2 ^ 64) % 2 ^ 64 = (a + b) % 2 ^ 64 := fun a b => by
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      have hmodM : ∀ a b : ℤ, (a % 2 ^ 64 * b) % 2 ^ 64 = (a * b) % 2 ^ 64 := fun a b => by
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      simp only [hmod, hmodR, hmodM]; congr 1; push_cast; ring
    have ht16 : exactVal env M₀ t_16 = some (.int
        ((dqaPtrOf L + 4 * ((k : ℤ) * splitStrideOf L +
          ((batchRow + (64 * cid.x + 8 * 1 + t' / 32)) * (sz.H * 128) + cid.z * 128 + (32 * 3 + t' % 32) : ℕ))) % 2 ^ 64)) := by
      have h := exactVal_add_s64_mod ht14 hstep16
      rw [t_16, h]; congr 2
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring
    have ht18 : exactVal env M₀ t_18 = some (.int
        ((dqaPtrOf L + 4 * ((k : ℤ) * splitStrideOf L +
          ((batchRow + (64 * cid.x + 8 * 2 + t' / 32)) * (sz.H * 128) + cid.z * 128 + (32 * 0 + t' % 32) : ℕ))) % 2 ^ 64)) := by
      have hsub := exactVal_add_s64_mod ht16 (exactVal_const env M₀ 18446744073709551232)
      have h := exactVal_add_s64_mod hsub ht17
      have hmodL : ∀ a b : ℤ, (a % 2 ^ 64 + b) % 2 ^ 64 = (a + b) % 2 ^ 64 := fun a b => by
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      rw [t_18, h]; congr 2
      simp only [hmodL]
      rw [show dqaPtrOf L + 4 * ((k : ℤ) * splitStrideOf L +
            ((batchRow + (64 * cid.x + 8 * 1 + t' / 32)) * (sz.H * 128) + cid.z * 128 + (32 * 3 + t' % 32) : ℕ)) +
            18446744073709551232 + ((32 * sz.H * 128 : ℕ) : ℤ) =
          (dqaPtrOf L + 4 * ((k : ℤ) * splitStrideOf L +
            ((batchRow + (64 * cid.x + 8 * 2 + t' / 32)) * (sz.H * 128) + cid.z * 128 + (32 * 0 + t' % 32) : ℕ))) + 1 * 2 ^ 64 by
        push_cast; ring, Int.add_mul_emod_self_right]
    have hstep : ∀ (x : SymTerm) (q : ℕ),
        exactVal env M₀ x = some (.int ((dqaPtrOf L + 4 * ((k : ℤ) * splitStrideOf L +
          ((batchRow + (64 * cid.x + 8 * q + t' / 32)) * (sz.H * 128) + cid.z * 128 + (32 * 0 + t' % 32) : ℕ))) % 2 ^ 64)) →
        exactVal env M₀ (.app2 (.ibin .add { basic := .s, width := .w64 }) x t_17) = some (.int
          ((dqaPtrOf L + 4 * ((k : ℤ) * splitStrideOf L +
            ((batchRow + (64 * cid.x + 8 * (q + 1) + t' / 32)) * (sz.H * 128) + cid.z * 128 + (32 * 0 + t' % 32) : ℕ))) % 2 ^ 64)) := by
      intro x q hx
      have h := exactVal_add_s64_mod hx ht17
      rw [h]; congr 2
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring
    have ht19 := hstep t_18 2 ht18
    have ht20 := hstep t_19 3 ht19
    have ht21 := hstep t_20 4 ht20
    have ht22 := hstep t_21 5 ht21
    have ht23 := hstep t_22 6 ht22
    exact ⟨ht14, ht16, ht18, ht19, ht20, ht21, ht22, ht23⟩
  by_cases hcu : cuPtrOf L = 0
  · -- Non-varlen (`cuPtr = 0`): `t_2 = 1`, `t_5 = 4294967295`, `t_6 = 0`
    have ht2 : exactVal env M₀ t_2 = some (.int 1) := by
      refine exactVal_app2_int rfl (by rw [exactVal_var, hp224]) (exactVal_const _ _ _) ?_
      dsimp only [Fn2.eval, Cmp.eval, ITy.read]; simp [hcu, toSigned]
    have ht5 : exactVal env M₀ t_5 = some (.int 4294967295) := by
      rw [t_5, exactVal_selp_true ht2]; exact exactVal_const _ _ _
    have ht6 : exactVal env M₀ t_6 = some (.int 0) := by
      refine exactVal_app2_int rfl ht5 (exactVal_const _ _ _) ?_
      dsimp only [Fn2.eval, Cmp.eval, ITy.read]; decide
    have hterm1 : exactVal env M₀ (SymTerm.app3 .selp t_6 (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 }) t_7 t_8)
        (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 })
          (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 })
            (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 })
              (SymTerm.app1 (.cvt true .w32 false .w64 .w64) (.var (.param 196 .w32))) t_9) t_10) t_11)) =
        some (.int (((seqqRndOf L * cid.y * sz.H * 128 : ℕ) : ℤ) % 2 ^ 64)) := by
      rw [exactVal_selp_false ht6 (by decide)]
      have h196c := exactVal_cvt_s32_to_u64 (env := env) (M₀ := M₀) (a := .var (.param 196 .w32)) (xa := (seqqRndOf L : ℤ)) (by omega) (by have := cf.hseqq_rnd.2; omega) (by rw [exactVal_var, hp196])
      have hm1 := exactVal_mulLo_s64_mod h196c ht9
      have hm2 := exactVal_mulLo_s64_mod hm1 ht10
      have hm3 := exactVal_mulLo_s64_mod hm2 ht11
      convert hm3 using 2; congr 1
      have hmodM : ∀ a b : ℤ, (a % 2 ^ 64 * b) % 2 ^ 64 = (a * b) % 2 ^ 64 := fun a b => by
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      simp only [hmodM]; push_cast; ring
    have hterm2 : exactVal env M₀ (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
          (SymTerm.app3 .selp t_2 (.const 0)
            (SymTerm.app1 (.cvt false .w32 false .w64 .w64)
              (SymTerm.app2 (.shl { basic := .b, width := .w32 })
                (SymTerm.app1 (.cvt false .w64 false .w32 .w32) t_9) (.const 7))))
          (SymTerm.app1 (.cvt false .w32 false .w64 .w64) t_12)) t_7) =
        some (.int (((64 * cid.x * (sz.H * 128) : ℕ) : ℤ) % 2 ^ 64)) := by
      have hs0 : exactVal env M₀ (SymTerm.app3 .selp t_2 (.const 0)
            (SymTerm.app1 (.cvt false .w32 false .w64 .w64)
              (SymTerm.app2 (.shl { basic := .b, width := .w32 })
                (SymTerm.app1 (.cvt false .w64 false .w32 .w32) t_9) (.const 7)))) = some (.int 0) := by
        rw [exactVal_selp_true ht2]; exact exactVal_const _ _ _
      have ht12c := exactVal_cvt_u32_to_u64 (by positivity) (by omega) ht12
      have hadd := exactVal_add_s64_mod hs0 ht12c
      have hm := exactVal_mulLo_s64_mod hadd ht7
      rw [hm]; congr 2
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; congr 1; push_cast; ring
    have hinner := exactVal_add_s64_mod hterm1 hterm2
    exact ⟨cid.y * seqqRndOf L, fun _ => rfl, fun hne => absurd hcu hne, h14_from_batch (cid.y * seqqRndOf L) (by
      convert hinner using 2; congr 1
      rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring)⟩
  · -- Varlen (`cuPtr ≠ 0`): `t_2 = 0`, `t_4 = c0`, `t_5 = c0`, `t_6 = 1`
    obtain ⟨total_q, hcu_mem, hcu_b⟩ := cf.hcu_nz hcu
    obtain ⟨c0, c1, hc0_load, _, hc01, hc1_31, _, _, _⟩ := hcu_b ⟨cid.y, hgrid_b⟩
    have ht2 : exactVal env M₀ t_2 = some (.int 0) := by
      refine exactVal_app2_int rfl (by rw [exactVal_var, hp224]) (exactVal_const _ _ _) ?_
      dsimp only [Fn2.eval, Cmp.eval, ITy.read]; simp only [↓reduceIte]
      have hne : toSigned .w64 (cuPtrOf L) ≠ toSigned .w64 0 := by
        have := cf.hcuPtr_rng; unfold toSigned; simp only [Width.bits, Int.reducePow]
        split_ifs <;> omega
      simp [hne]
    have ht3 : exactVal env M₀ t_3 = some (.int (cuPtrOf L + 4 * (cid.y : ℤ))) := by
      have hm : exactVal env M₀ (.app2 (.mulWide { basic := .u, width := .w32 }) (.var (.sreg .ctaidY)) (.const 4)) =
          some (.int (4 * (cid.y : ℤ))) := by
        refine exactVal_app2_int rfl (by rw [exactVal_var, hcy]) (exactVal_const _ _ _) ?_
        dsimp only [Fn2.eval, ITy.read]; simp only [reduceCtorEq, ↓reduceIte, Width.bits]
        congr 1; rw [show (cid.y : ℤ) * 4 = 4 * (cid.y : ℤ) by ring, Int.emod_eq_of_lt (by omega) (by omega)]
      have hadd := exactVal_add_s64_mod (by rw [exactVal_var, hp224]) hm
      rwa [Int.emod_eq_of_lt (by have := cf.hcuPtr_rng; omega) (by omega)] at hadd
    have ht4 : exactVal env M₀ t_4 = some (.int (c0 : ℤ)) := by
      rw [t_4, exactVal_initCell ht3 (by have := cf.hcuPtr_rng; omega)]
      simpa [show (cuPtrOf L + 4 * (cid.y : ℤ)) = cuPtrOf L + 4 * (cid.y : ℕ) by push_cast; ring] using hc0_load
    have ht5 : exactVal env M₀ t_5 = some (.int (c0 : ℤ)) := by
      rw [t_5, exactVal_selp_false ht2 (by decide), ht4]
    have ht6 : exactVal env M₀ t_6 = some (.int 1) := by
      refine exactVal_app2_int rfl ht5 (exactVal_const _ _ _) ?_
      dsimp only [Fn2.eval, Cmp.eval, ITy.read]; simp only [↓reduceIte]
      rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
      have hne : (c0 : ℤ) ≠ toSigned .w32 4294967295 := by unfold toSigned; simp [Width.bits]
      simp [hne]
    have ht8 : exactVal env M₀ t_8 = some (.int (c0 : ℤ)) :=
      exactVal_cvt_u32_to_u64 (by omega) (by omega) ht5
    have hterm1 : exactVal env M₀ (SymTerm.app3 .selp t_6 (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 }) t_7 t_8)
        (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 })
          (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 })
            (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 })
              (SymTerm.app1 (.cvt true .w32 false .w64 .w64) (.var (.param 196 .w32))) t_9) t_10) t_11)) =
        some (.int (((sz.H * 128 * c0 : ℕ) : ℤ) % 2 ^ 64)) := by
      rw [exactVal_selp_true ht6]
      have hm := exactVal_mulLo_s64_mod ht7 ht8
      rw [hm]; congr 2
    have hterm2 : exactVal env M₀ (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
          (SymTerm.app3 .selp t_2 (.const 0)
            (SymTerm.app1 (.cvt false .w32 false .w64 .w64)
              (SymTerm.app2 (.shl { basic := .b, width := .w32 })
                (SymTerm.app1 (.cvt false .w64 false .w32 .w32) t_9) (.const 7))))
          (SymTerm.app1 (.cvt false .w32 false .w64 .w64) t_12)) t_7) =
        some (.int ((((128 * cid.y + 64 * cid.x) * (sz.H * 128) : ℕ) : ℤ) % 2 ^ 64)) := by
      have hs1 : exactVal env M₀ (SymTerm.app3 .selp t_2 (.const 0)
          (SymTerm.app1 (.cvt false .w32 false .w64 .w64)
            (SymTerm.app2 (.shl { basic := .b, width := .w32 })
              (SymTerm.app1 (.cvt false .w64 false .w32 .w32) t_9) (.const 7)))) =
          some (.int ((128 * cid.y : ℕ) : ℤ)) := by
        rw [exactVal_selp_false ht2 (by decide)]
        have h9_32 := exactVal_cvt_u64_to_u32 (by omega) (by omega) ht9
        have hsh7 : exactVal env M₀ (.app2 (.shl { basic := .b, width := .w32 }) (.app1 (.cvt false .w64 false .w32 .w32) t_9) (.const 7)) =
            some (.int ((128 * cid.y : ℕ) : ℤ)) := by
          refine exactVal_app2_int rfl h9_32 (exactVal_const _ _ _) ?_
          dsimp only [Fn2.eval, Width.bits]; norm_num
          rw [show (cid.y : ℤ) * 128 = ((128 * cid.y : ℕ) : ℤ) by push_cast; ring]
          exact Int.emod_eq_of_lt (by positivity) (by omega)
        exact exactVal_cvt_u32_to_u64 (by positivity) (by omega) hsh7
      have ht12c := exactVal_cvt_u32_to_u64 (by positivity) (by omega) ht12
      have hadd := exactVal_add_s64_mod hs1 ht12c
      have hm := exactVal_mulLo_s64_mod hadd ht7
      rw [hm]; congr 2
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; congr 1
    have hinner := exactVal_add_s64_mod hterm1 hterm2
    exact ⟨c0 + 128 * cid.y, fun hz => absurd hz hcu, fun _ => ⟨c0, hc0_load, rfl⟩,
      h14_from_batch (c0 + 128 * cid.y) (by
        rw [hinner]; congr 2
        rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]; congr 1; push_cast; ring)⟩

set_option maxHeartbeats 800000 in
/-- Evaluates any of the 32 `fold_0..fold_31` carried sums at `(t', Nsplit)` directly to
`∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d_f`. -/
private theorem fold_val {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env env' : Var → Option (Val 𝕜)} {cid : Dim3} {t t' : Nat}
    (cf : ConvFacts L M₀ sz i)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hgrid_t : InGrid L 256 cid t) (ht' : t' < 256)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : summary.ExactDefsRun env M₀)
    (hagree : EnvGlobalAgree env env')
    (htid' : env' .tid = some (.int t'))
    {q g : Nat} (hq : q < 8) (hg : g < 4)
    {b_f : Fin sz.B} {i_f : Fin (sz.seqlen_q b_f)} {h_f : Fin sz.H} {d_f : Fin sz.D}
    (hb_eq : (b_f : ℤ) = (cid.y : ℤ))
    (hi_eq : (i_f : ℤ) = ((64 * cid.x + readRowBase q t' : Nat) : ℤ))
    (hh_eq : (h_f : ℤ) = (cid.z : ℤ))
    (hd_eq : (d_f : ℤ) = (readColVal q g t' : ℤ)) :
    exactVal env' M₀ (.app2 (.carried 111 3 (foldReg q g)) (.var .tid) t_1) =
      some (.num .fp32 ((∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d_f : 𝕜) : ExtReal 𝕜)) := by
  have hgrid_b : cid.y < sz.B := by rw [← cf.hgrid_y]; exact hgrid_t.2.1
  have hgrid_h : cid.z < sz.H := by rw [← cf.hgrid_z]; exact hgrid_t.2.2.1
  have hcx_in : 64 * cid.x < 2 ^ 31 := by
    have hlt : 64 * cid.x ≤ (i_f : ℕ) := by omega
    have hseq_le : sz.seqlen_q b_f ≤ seqqOf L := by
      by_cases hcu : cuPtrOf L = 0
      · rw [(cf.hcu_zero hcu) b_f]
      · obtain ⟨_, _, hb⟩ := cf.hcu_nz hcu
        obtain ⟨c0, c1, _, _, _, _, _, hdiff, hle⟩ := hb b_f; omega
    have := cf.hseqq_lt; have := i_f.isLt; omega
  have hparam_env : ∀ off w v, MemRead.load L.param off w = some v → env (.param off w) = some v := by
    intro off w v hl; rw [hbase (.param off w) rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, hl]
  have hp648_env := hparam_env 648 .w32 _ cf.hload_648
  have hp648_env' : env' (.param 648 .w32) = some (.int (sz.Nsplit : ℤ)) := by rw [hagree (.param 648 .w32) rfl, hp648_env]
  have ht1_env' := exactVal_t1_of_param (M₀ := M₀) hp648_env' cf.hNsplit.1 cf.hNsplit.2
  have ht1_loop : ∀ k : ℕ, k < sz.Nsplit →
      t_1.evalVal (envAt env 0 (t' : ℤ) (k : ℤ)) M₀ = some (.int (sz.Nsplit : ℤ)) := by
    intro k _
    have h := exactVal_t1_of_param (env := envAt env 0 (t' : ℤ) (k : ℤ)) (M₀ := M₀) (N := sz.Nsplit) (by simp [envAt, hp648_env]) cf.hNsplit.1 cf.hNsplit.2
    rwa [exactVal, readExp_of_noMathOps rfl] at h
  have hbij : readRowBase q t' < 64 ∧ readColVal q g t' < 128 ∧
      dqAccumRowLocal (readRowBase q t') (readColVal q g t') = 8 * q + t' / 32 ∧
      dqAccumColLocal (readRowBase q t') (readColVal q g t') = 32 * g + t' % 32 := by
    have h1 := List.all_eq_true.mp dqAccum_bijection q (List.mem_range.mpr hq)
    have h2 := List.all_eq_true.mp h1 g (List.mem_range.mpr hg)
    exact of_decide_eq_true (List.all_eq_true.mp h2 t' (List.mem_range.mpr ht'))
  -- Step evaluation for any `k < sz.Nsplit`: each fold's `initCell` evaluates to `i.dq_accum ⟨k, hk⟩ b_f i_f h_f d_f`!
  have hstep_base : ∀ (k : ℕ) (hk : k < sz.Nsplit),
      let eK := envAt env 0 (t' : ℤ) (k : ℤ)
      ∃ addr : ℤ, 0 ≤ addr ∧ addr < 2 ^ 64 ∧
        MemRead.load M₀ addr.toNat .w32 = some (.num .fp32 (i.dq_accum ⟨k, hk⟩ b_f i_f h_f d_f : ExtReal 𝕜)) ∧
        (q = 0 → g = 0 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_14 (.const (-384))) = some (.int addr)) ∧
        (q = 0 → g = 1 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_14 (.const (-256))) = some (.int addr)) ∧
        (q = 0 → g = 2 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_14 (.const (-128))) = some (.int addr)) ∧
        (q = 0 → g = 3 → exactVal eK M₀ t_14 = some (.int addr)) ∧
        (q = 1 → g = 0 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_16 (.const (-384))) = some (.int addr)) ∧
        (q = 1 → g = 1 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_16 (.const (-256))) = some (.int addr)) ∧
        (q = 1 → g = 2 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_16 (.const (-128))) = some (.int addr)) ∧
        (q = 1 → g = 3 → exactVal eK M₀ t_16 = some (.int addr)) ∧
        (q = 2 → g = 0 → exactVal eK M₀ t_18 = some (.int addr)) ∧
        (q = 2 → g = 1 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_18 (.const 128)) = some (.int addr)) ∧
        (q = 2 → g = 2 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_18 (.const 256)) = some (.int addr)) ∧
        (q = 2 → g = 3 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_18 (.const 384)) = some (.int addr)) ∧
        (q = 3 → g = 0 → exactVal eK M₀ t_19 = some (.int addr)) ∧
        (q = 3 → g = 1 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_19 (.const 128)) = some (.int addr)) ∧
        (q = 3 → g = 2 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_19 (.const 256)) = some (.int addr)) ∧
        (q = 3 → g = 3 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_19 (.const 384)) = some (.int addr)) ∧
        (q = 4 → g = 0 → exactVal eK M₀ t_20 = some (.int addr)) ∧
        (q = 4 → g = 1 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_20 (.const 128)) = some (.int addr)) ∧
        (q = 4 → g = 2 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_20 (.const 256)) = some (.int addr)) ∧
        (q = 4 → g = 3 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_20 (.const 384)) = some (.int addr)) ∧
        (q = 5 → g = 0 → exactVal eK M₀ t_21 = some (.int addr)) ∧
        (q = 5 → g = 1 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_21 (.const 128)) = some (.int addr)) ∧
        (q = 5 → g = 2 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_21 (.const 256)) = some (.int addr)) ∧
        (q = 5 → g = 3 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_21 (.const 384)) = some (.int addr)) ∧
        (q = 6 → g = 0 → exactVal eK M₀ t_22 = some (.int addr)) ∧
        (q = 6 → g = 1 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_22 (.const 128)) = some (.int addr)) ∧
        (q = 6 → g = 2 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_22 (.const 256)) = some (.int addr)) ∧
        (q = 6 → g = 3 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_22 (.const 384)) = some (.int addr)) ∧
        (q = 7 → g = 0 → exactVal eK M₀ t_23 = some (.int addr)) ∧
        (q = 7 → g = 1 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_23 (.const 128)) = some (.int addr)) ∧
        (q = 7 → g = 2 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_23 (.const 256)) = some (.int addr)) ∧
        (q = 7 → g = 3 → exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_23 (.const 384)) = some (.int addr)) := by
    intro k hk
    set eK := envAt env 0 (t' : ℤ) (k : ℤ)
    have hcyK : eK (.sreg .ctaidY) = some (.int cid.y) := by
      simp only [eK, envAt, reduceCtorEq, ↓reduceIte]; rw [hbase (.sreg .ctaidY) rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
    have hcxK : eK (.sreg .ctaidX) = some (.int cid.x) := by
      simp only [eK, envAt, reduceCtorEq, ↓reduceIte]; rw [hbase (.sreg .ctaidX) rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
    have hczK : eK (.sreg .ctaidZ) = some (.int cid.z) := by
      simp only [eK, envAt, reduceCtorEq, ↓reduceIte]; rw [hbase (.sreg .ctaidZ) rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
    have htidK : eK .tid = some (.int t') := by simp [eK, envAt]
    have hiterK : eK (.iter 0) = some (.int k) := by simp [eK, envAt]
    have hpK : ∀ off w v, MemRead.load L.param off w = some v → eK (.param off w) = some v := fun off w v hl => by
      simp only [eK, envAt, reduceCtorEq, ↓reduceIte]; exact hparam_env off w v hl
    obtain ⟨batchRow, hbr0, hbr_nz, ht14, ht16, ht18, ht19, ht20, ht21, ht22, ht23⟩ :=
      eval_batch_and_dqa cf hcx_in hgrid_b hgrid_h ht' hk hcyK hcxK hczK htidK hiterK
        (hpK _ _ _ cf.hload_96) (hpK _ _ _ cf.hload_196) (hpK _ _ _ cf.hload_204)
        (hpK _ _ _ cf.hload_224) (hpK _ _ _ cf.hload_504) (hpK _ _ _ cf.hload_640)
    have hb_nat : (b_f : ℕ) = cid.y := by omega
    have hh_nat : (h_f : ℕ) = cid.z := by omega
    have hi_nat : (i_f : ℕ) = 64 * cid.x + readRowBase q t' := by omega
    have hd_nat : (d_f : ℕ) = readColVal q g t' := by omega
    have hload := cf.h_dqa_load ⟨k, hk⟩ b_f i_f h_f d_f batchRow
      (fun hz => by rw [hb_nat]; exact hbr0 hz)
      (fun hnz => by rw [hb_nat]; exact hbr_nz hnz)
    dsimp only at hload
    have hr_eq : ((i_f : ℕ) / 64) * 64 + dqAccumRowLocal ((i_f : ℕ) % 64) (d_f : ℕ) = 64 * cid.x + 8 * q + t' / 32 := by
      have hdiv : (i_f : ℕ) / 64 = cid.x := by rw [hi_nat]; omega
      have hmod : (i_f : ℕ) % 64 = readRowBase q t' := by rw [hi_nat]; omega
      rw [hdiv, hmod, hd_nat, hbij.2.2.1]; ring
    have hc_eq : dqAccumColLocal ((i_f : ℕ) % 64) (d_f : ℕ) = 32 * g + t' % 32 := by
      have hmod : (i_f : ℕ) % 64 = readRowBase q t' := by rw [hi_nat]; omega
      rw [hmod, hd_nat, hbij.2.2.2]
    rw [hr_eq, hc_eq, hh_nat] at hload
    set addr := dqaPtrOf L + 4 * ((k : ℤ) * splitStrideOf L +
      ((batchRow + (64 * cid.x + 8 * q + t' / 32)) * (sz.H * 128) + cid.z * 128 + (32 * g + t' % 32) : ℕ))
    obtain ⟨ha0, halt, hml⟩ := hload
    have haddr_mod : addr % 2 ^ 64 = addr := Int.emod_eq_of_lt ha0 halt
    have hshift : ∀ (tX : SymTerm) (q0 g0 : ℕ) (delta : ℤ),
        q = q0 → g0 * 128 + delta = (g : ℤ) * 128 →
        exactVal eK M₀ tX = some (.int ((dqaPtrOf L + 4 * ((k : ℤ) * splitStrideOf L +
          ((batchRow + (64 * cid.x + 8 * q0 + t' / 32)) * (sz.H * 128) + cid.z * 128 + (32 * g0 + t' % 32) : ℕ))) % 2 ^ 64)) →
        exactVal eK M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) tX (.const delta)) = some (.int addr) := by
      intro tX q0 g0 delta hqq hdel htX
      subst hqq
      have h := exactVal_add_b64_mod htX (exactVal_const eK M₀ delta)
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod] at h
      have heq : (dqaPtrOf L + 4 * ((k : ℤ) * splitStrideOf L +
          ((batchRow + (64 * cid.x + 8 * q + t' / 32)) * (sz.H * 128) + cid.z * 128 + (32 * g0 + t' % 32) : ℕ)) + delta) = addr := by
        simp only [addr]; push_cast; linarith
      rwa [heq, haddr_mod] at h
    have hsame : ∀ (tX : SymTerm) (q0 g0 : ℕ), q = q0 → g = g0 →
        exactVal eK M₀ tX = some (.int ((dqaPtrOf L + 4 * ((k : ℤ) * splitStrideOf L +
          ((batchRow + (64 * cid.x + 8 * q0 + t' / 32)) * (sz.H * 128) + cid.z * 128 + (32 * g0 + t' % 32) : ℕ))) % 2 ^ 64)) →
        exactVal eK M₀ tX = some (.int addr) := by
      intro tX q0 g0 hqq hgg htX; subst hqq; subst hgg; rwa [haddr_mod] at htX
    refine ⟨addr, ha0, halt, hml,
      fun h0 h1 => hshift t_14 0 3 (-384) h0 (by omega) ht14,
      fun h0 h1 => hshift t_14 0 3 (-256) h0 (by omega) ht14,
      fun h0 h1 => hshift t_14 0 3 (-128) h0 (by omega) ht14,
      fun h0 h1 => hsame t_14 0 3 h0 h1 ht14,
      fun h0 h1 => hshift t_16 1 3 (-384) h0 (by omega) ht16,
      fun h0 h1 => hshift t_16 1 3 (-256) h0 (by omega) ht16,
      fun h0 h1 => hshift t_16 1 3 (-128) h0 (by omega) ht16,
      fun h0 h1 => hsame t_16 1 3 h0 h1 ht16,
      fun h0 h1 => hsame t_18 2 0 h0 h1 ht18,
      fun h0 h1 => hshift t_18 2 0 128 h0 (by omega) ht18,
      fun h0 h1 => hshift t_18 2 0 256 h0 (by omega) ht18,
      fun h0 h1 => hshift t_18 2 0 384 h0 (by omega) ht18,
      fun h0 h1 => hsame t_19 3 0 h0 h1 ht19,
      fun h0 h1 => hshift t_19 3 0 128 h0 (by omega) ht19,
      fun h0 h1 => hshift t_19 3 0 256 h0 (by omega) ht19,
      fun h0 h1 => hshift t_19 3 0 384 h0 (by omega) ht19,
      fun h0 h1 => hsame t_20 4 0 h0 h1 ht20,
      fun h0 h1 => hshift t_20 4 0 128 h0 (by omega) ht20,
      fun h0 h1 => hshift t_20 4 0 256 h0 (by omega) ht20,
      fun h0 h1 => hshift t_20 4 0 384 h0 (by omega) ht20,
      fun h0 h1 => hsame t_21 5 0 h0 h1 ht21,
      fun h0 h1 => hshift t_21 5 0 128 h0 (by omega) ht21,
      fun h0 h1 => hshift t_21 5 0 256 h0 (by omega) ht21,
      fun h0 h1 => hshift t_21 5 0 384 h0 (by omega) ht21,
      fun h0 h1 => hsame t_22 6 0 h0 h1 ht22,
      fun h0 h1 => hshift t_22 6 0 128 h0 (by omega) ht22,
      fun h0 h1 => hshift t_22 6 0 256 h0 (by omega) ht22,
      fun h0 h1 => hshift t_22 6 0 384 h0 (by omega) ht22,
      fun h0 h1 => hsame t_23 7 0 h0 h1 ht23,
      fun h0 h1 => hshift t_23 7 0 128 h0 (by omega) ht23,
      fun h0 h1 => hshift t_23 7 0 256 h0 (by omega) ht23,
      fun h0 h1 => hshift t_23 7 0 384 h0 (by omega) ht23⟩
  let aFn : ℕ → 𝕜 := fun k => if hk : k < sz.Nsplit then i.dq_accum ⟨k, hk⟩ b_f i_f h_f d_f else 0
  have hsum_eq : ∑ k ∈ Finset.range sz.Nsplit, aFn k = ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d_f := by
    simpa [aFn] using (Finset.sum_fin_eq_sum_range (fun sp : Fin sz.Nsplit => i.dq_accum sp b_f i_f h_f d_f)).symm
  have hrun_f : ∀ (f : FoldSummary) (hf : f ∈ asNumerics.folds)
      (hsite : f.site = 111) (hreg : f.reg = (3, foldReg q g)) (hdep : f.depth = 0)
      (hth : f.thread = .var .tid) (hinit : f.init = .const 0) (htrips : f.trips = some t_1)
      (addrTerm : SymTerm)
      (hupd : f.update = .app2 (.fbin .add { rnd := none, ftz := true, sat := false, approx := false, full := false } .f32)
        (.app1 (.initCell .w32) addrTerm) (.app2 (.carried 111 3 (foldReg q g)) (.var .tid) (.var (.iter 0))))
      (haddr : ∀ k : ℕ, (hk : k < sz.Nsplit) →
        ∃ addr : ℤ, 0 ≤ addr ∧ exactVal (envAt env 0 (t' : ℤ) (k : ℤ)) M₀ addrTerm = some (.int addr) ∧
          MemRead.load M₀ addr.toNat .w32 = some (.num .fp32 (i.dq_accum ⟨k, hk⟩ b_f i_f h_f d_f : ExtReal 𝕜))),
      exactVal env' M₀ (.app2 (.carried 111 3 (foldReg q g)) (.var .tid) t_1) =
        some (.num .fp32 ((∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d_f : 𝕜) : ExtReal 𝕜)) := by
    intro f hf hsite hreg hdep hth hinit htrips addrTerm hupd haddr
    have h1 := exactVal_sumFold_fp32 (N_sum := asNumerics) (f := f) (a := aFn)
      (exactDefsRun_asNumerics hruns) hagree hf hth hinit (by rw [hsite, hreg, hdep]; exact hupd) rfl htrips cf.hNsplit.1
      (by rw [exactVal_var, htid']) ht1_env'
      (by rw [hdep]; exact ht1_loop)
      (fun k hk => by
        rw [hdep]
        obtain ⟨addr, ha0, ha_ev, hml⟩ := haddr k hk
        refine ⟨.num .fp32 (i.dq_accum ⟨k, hk⟩ b_f i_f h_f d_f : ExtReal 𝕜), ?_, ?_⟩
        · rw [exactVal_initCell ha_ev ha0, hml]
        · simp [aFn, hk, FP.ofVal])
    rw [hsite, hreg, hsum_eq] at h1
    exact h1
  rcases g with _ | _ | _ | _ | g
  · rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q
    · exact hrun_f fold_13 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_12 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_15 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_14 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_1  (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_0  (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_3  (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_2  (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · omega
  · rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q
    · exact hrun_f fold_21 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_20 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_23 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_22 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_25 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_24 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_27 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_26 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · omega
  · rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q
    · exact hrun_f fold_29 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_28 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_31 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_30 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_9  (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_8  (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_11 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_10 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · omega
  · rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q
    · exact hrun_f fold_17 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_16 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_19 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_18 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_5  (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_4  (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_7  (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · exact hrun_f fold_6  (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl rfl _ rfl (fun k hk => by obtain ⟨a, ha0, _, hml, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hstep_base k hk; exact ⟨a, ha0, h rfl rfl, hml⟩)
    · omega
  · omega

private theorem exactVal_scaled_cvtPack {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {rHi rLo : Nat} {vs : Val 𝕜} {sc yHi yLo : 𝕜} {N : Nat}
    (hp648 : env (.param 648 .w32) = some (.int (N : ℤ))) (hN1 : 1 ≤ N) (hN2 : N ≤ 132)
    (hp384 : env (.param 384 .w32) = some vs) (hsc : FP.ofVal .fp32 vs = some (sc : ExtReal 𝕜))
    (hHi : exactVal env M₀ (.app2 (.carried 111 3 rHi) (.var .tid) t_1) = some (.num .fp32 (yHi : ExtReal 𝕜)))
    (hLo : exactVal env M₀ (.app2 (.carried 111 3 rLo) (.var .tid) t_1) = some (.num .fp32 (yLo : ExtReal 𝕜))) :
    let m : FMods := { rnd := none, ftz := true, sat := false, approx := false, full := false }
    let mk (r : Nat) := SymTerm.app2 (.fbin .mul m .f32) (.var (.param 384 .w32))
      (.app3 .selp t_0 (.const 0) (.app2 (.carried 111 3 r) (.var .tid) t_1))
    exactVal env M₀ (.app2 (.cvtPack .bf16x2) (mk rHi) (mk rLo)) =
      some (.pair (.num .bf16 ((sc * yLo : 𝕜) : ExtReal 𝕜)) (.num .bf16 ((sc * yHi : 𝕜) : ExtReal 𝕜))) := by
  have ht0 := exactVal_t0_of_param (M₀ := M₀) hp648 hN1 hN2
  have hsHi : exactVal env M₀ (.app3 .selp t_0 (.const 0) (.app2 (.carried 111 3 rHi) (.var .tid) t_1)) =
      some (.num .fp32 (yHi : ExtReal 𝕜)) := by rw [exactVal_selp_false ht0 (by decide), hHi]
  have hsLo : exactVal env M₀ (.app3 .selp t_0 (.const 0) (.app2 (.carried 111 3 rLo) (.var .tid) t_1)) =
      some (.num .fp32 (yLo : ExtReal 𝕜)) := by rw [exactVal_selp_false ht0 (by decide), hLo]
  let m : FMods := { rnd := none, ftz := true, sat := false, approx := false, full := false }
  have hmHi := exactVal_fbin_mul_f32 (m := m) rfl rfl (by rw [exactVal_var, hp384]) hsHi hsc rfl
  have hmLo := exactVal_fbin_mul_f32 (m := m) rfl rfl (by rw [exactVal_var, hp384]) hsLo hsc rfl
  exact exactVal_cvtPack_bf16x2 hmHi hmLo rfl rfl

private theorem prod_call_val {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env env' : Var → Option (Val 𝕜)} {cid : Dim3} {t pt p' site : Nat}
    {ptTerm pTerm : SymTerm} {allowed : List Var}
    (cf : ConvFacts L M₀ sz i)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hgrid_t : InGrid L 256 cid t) (hpt_lt : pt < 256) (hp'_lt : p' < 2)
    (hsite : site = 270 ∨ site = 273 ∨ site = 275 ∨ site = 277 ∨ site = 279 ∨ site = 281 ∨ site = 283 ∨ site = 285)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : summary.ExactDefsRun env M₀)
    (hagree : EnvGlobalAgree env env')
    (hpt : exactVal env' M₀ ptTerm = some (.int pt))
    (hiter : exactVal env' M₀ (.var (.iter 0)) = some (.int 0))
    (hpTerm : exactVal env' M₀ pTerm = some (.int p'))
    (hvars : ∀ v ∈ allowed, ∃ w, env' v = some (.int w))
    (hnp : isPureIntExpr allowed pTerm = true)
    {b_f : Fin sz.B} {i_f : Fin (sz.seqlen_q b_f)} {h_f : Fin sz.H} {d_lo d_hi : Fin sz.D}
    (hb_eq : (b_f : ℤ) = (cid.y : ℤ))
    (hi_lo : (i_f : ℤ) = ((64 * cid.x + readRowBase (prodQG site p').1.1 pt : Nat) : ℤ))
    (hi_hi : (i_f : ℤ) = ((64 * cid.x + readRowBase (prodQG site p').2.1 pt : Nat) : ℤ))
    (hh_eq : (h_f : ℤ) = (cid.z : ℤ))
    (hd_lo : (d_lo : ℤ) = (readColVal (prodQG site p').1.1 (prodQG site p').1.2 pt : ℤ))
    (hd_hi : (d_hi : ℤ) = (readColVal (prodQG site p').2.1 (prodQG site p').2.2 pt : ℤ)) :
    exactVal env' M₀ (.app3 (.familyReadOf 0 site 0) ptTerm (.var (.iter 0)) (.app2 .idxCons pTerm (.const 0))) =
      some (.pair
        (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d_lo : 𝕜) : ExtReal 𝕜))
        (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d_hi : 𝕜) : ExtReal 𝕜))) := by
  have hnm_p : noMathOps pTerm = true := noMathOps_of_isPureIntExpr hnp
  have his : (SymTerm.app2 .idxCons pTerm (.const 0)).readExp.indexInts env' = some [(p' : ℤ)] := by
    rw [readExp_of_noMathOps (by simp [noMathOps, hnm_p])]
    rw [exactVal, readExp_of_noMathOps hnm_p] at hpTerm
    have hev := eval_of_evalVal_pureInt hvars hnp hpTerm
    change (pTerm.eval (fun v => match env' v with | some (.int k) => some k | _ => none)).bind
      (fun z => (SymTerm.indexInts env' (.const 0)).map (fun rest => z :: rest)) = some [(p' : ℤ)]
    rw [hev]; rfl
  have hp648_env : env (.param 648 .w32) = some (.int (sz.Nsplit : ℤ)) := by
    rw [hbase (.param 648 .w32) rfl]
    simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_648]
  obtain ⟨vs, hload384, hsc⟩ := cf.hscale
  have hp384_env : env (.param 384 .w32) = some vs := by
    rw [hbase (.param 384 .w32) rfl]
    simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, hload384]
  have hdispatch : ∀ (d : ReadDefSummary) (hd : d ∈ asNumerics.familyDefs)
      (hg0 : d.group = 0) (hs : d.site = site) (hp0 : d.part = 0) (hdep : d.depth = 0)
      (hidxs : d.indices = [.partIndex site 0])
      (q0 g0 q1 g1 q2 g2 q3 g3 : Nat)
      (hq0 : q0 < 8) (hg0' : g0 < 4) (hq1 : q1 < 8) (hg1' : g1 < 4)
      (hq2 : q2 < 8) (hg2' : g2 < 4) (hq3 : q3 < 8) (hg3' : g3 < 4)
      (hprod0 : prodQG site 0 = ((q0, g0), (q1, g1)))
      (hprod1 : prodQG site 1 = ((q2, g2), (q3, g3)))
      (hbody : d.body =
        let m : FMods := { rnd := none, ftz := true, sat := false, approx := false, full := false }
        let mk (r : Nat) := SymTerm.app2 (.fbin .mul m .f32) (.var (.param 384 .w32))
          (.app3 .selp t_0 (.const 0) (.app2 (.carried 111 3 r) (.var .tid) t_1))
        .app3 .selp (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.partIndex site 0)) (.const 0))
          (.app2 (.cvtPack .bf16x2) (mk (foldReg q1 g1)) (mk (foldReg q0 g0)))
          (.app2 (.cvtPack .bf16x2) (mk (foldReg q3 g3)) (mk (foldReg q2 g2)))),
      exactVal env' M₀ (.app3 (.familyReadOf 0 site 0) ptTerm (.var (.iter 0)) (.app2 .idxCons pTerm (.const 0))) =
        some (.pair
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d_lo : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d_hi : 𝕜) : ExtReal 𝕜))) := by
    intro d hd hg0 hs hp0 hdep hidxs q0 g0 q1 g1 q2 g2 q3 g3 hq0 hg0' hq1 hg1' hq2 hg2' hq3 hg3' hprod0 hprod1 hbody
    have hfn_eq : Fn3.familyReadOf 0 site 0 = Fn3.familyReadOf d.group d.site d.part := by rw [hg0, hs, hp0]
    rw [hfn_eq, exactVal_familyReadOf (N := asNumerics) (exactDefsRun_asNumerics hruns) hagree hd hpt hiter his (by simp [hidxs]),
      hdep, hidxs, hbody]
    set envP := envAtIndices env 0 (pt : ℤ) 0 [.partIndex site 0] [(p' : ℤ)]
    have hagreeP : EnvGlobalAgree env envP := (EnvGlobalAgree.refl env).envAtIndices 0 (pt : ℤ) 0 rfl [(p' : ℤ)]
    have htidP : envP .tid = some (.int pt) := rfl
    have hp648P : envP (.param 648 .w32) = some (.int (sz.Nsplit : ℤ)) := hp648_env
    have hp384P : envP (.param 384 .w32) = some vs := hp384_env
    have hpiP : envP (.partIndex site 0) = some (.int (p' : ℤ)) := by simp [envP, envAtIndices, List.lookup]
    rcases p' with _ | _ | p'
    · have hcond : exactVal envP M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.partIndex site 0)) (.const 0)) = some (.int 1) :=
        exactVal_app2_int rfl (by rw [exactVal_var, hpiP]) (exactVal_const _ _ _) rfl
      rw [exactVal_selp_true hcond]; rw [hprod0] at hi_lo hi_hi hd_lo hd_hi
      have hLo := fold_val cf hL hgrid_t hpt_lt hbase hruns hagreeP htidP hq0 hg0' hb_eq hi_lo hh_eq hd_lo
      have hHi := fold_val cf hL hgrid_t hpt_lt hbase hruns hagreeP htidP hq1 hg1' hb_eq hi_hi hh_eq hd_hi
      exact exactVal_scaled_cvtPack hp648P cf.hNsplit.1 cf.hNsplit.2 hp384P hsc hHi hLo
    · have hcond : exactVal envP M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.partIndex site 0)) (.const 0)) = some (.int 0) :=
        exactVal_app2_int rfl (by rw [exactVal_var, hpiP]) (exactVal_const _ _ _) rfl
      rw [exactVal_selp_false hcond (by decide)]; rw [hprod1] at hi_lo hi_hi hd_lo hd_hi
      have hLo := fold_val cf hL hgrid_t hpt_lt hbase hruns hagreeP htidP hq2 hg2' hb_eq hi_lo hh_eq hd_lo
      have hHi := fold_val cf hL hgrid_t hpt_lt hbase hruns hagreeP htidP hq3 hg3' hb_eq hi_hi hh_eq hd_hi
      exact exactVal_scaled_cvtPack hp648P cf.hNsplit.1 cf.hNsplit.2 hp384P hsc hHi hLo
    · omega
  rcases hsite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hdispatch fd_0 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl 0 0 1 0 2 0 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  · exact hdispatch fd_1 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl 0 1 1 1 2 1 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  · exact hdispatch fd_4 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl 4 0 5 0 6 0 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  · exact hdispatch fd_5 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl 4 1 5 1 6 1 7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  · exact hdispatch fd_2 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl 0 2 1 2 2 2 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  · exact hdispatch fd_3 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl 0 3 1 3 2 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  · exact hdispatch fd_6 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl 4 2 5 2 6 2 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  · exact hdispatch fd_7 (by simp [asNumerics, summary]) rfl rfl rfl rfl rfl 4 3 5 3 6 3 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl

/-! ## 5. Per-Write Swizzle Proofs (`w_0..w_7`), Guard/Index Decoding, & Main `final_values` Theorem -/

private theorem eval_w0_val {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : Nat}
    (cf : ConvFacts L M₀ sz i)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hgrid : InGrid L 256 cid t)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : summary.ExactDefsRun env M₀)
    (ht25 : exactVal env M₀ t_25 = some (.int 1))
    {b_f : Fin sz.B} {i_f : Fin (sz.seqlen_q b_f)} {h_f : Fin sz.H}
    {d0 d1 d2 d3 : Fin sz.D}
    (hb_eq : (b_f : ℤ) = (cid.y : ℤ))
    (hi_eq : (i_f : ℤ) = ((64 * cid.x + t / 8 : Nat) : ℤ))
    (hh_eq : (h_f : ℤ) = (cid.z : ℤ))
    (hd0 : (d0 : ℤ) = (((t % 8) * 8 + 0 : Nat) : ℤ))
    (hd1 : (d1 : ℤ) = (((t % 8) * 8 + 1 : Nat) : ℤ))
    (hd2 : (d2 : ℤ) = (((t % 8) * 8 + 2 : Nat) : ℤ))
    (hd3 : (d3 : ℤ) = (((t % 8) * 8 + 3 : Nat) : ℤ)) :
    let val (d : Fin sz.D) : Val 𝕜 :=
      .num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d : 𝕜) : ExtReal 𝕜)
    exactVal env M₀ w_0.value = some (.pair (.pair (val d0) (val d1)) (.pair (val d2) (val d3))) := by
  have ht_lt : t < 256 := hgrid.2.2.2
  have htid : env .tid = some (.int t) := by
    rw [hbase .tid rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
  have hiter0 : exactVal env M₀ (.var (.iter 0)) = some (.int 0) := by
    rw [exactVal_var, hbase (.iter 0) rfl]; simp [writeBaseEnv, envAt]
  have ht41_bound : t41Val t < 4096 :=
    of_decide_eq_true (List.all_eq_true.mp t41_lt t (List.mem_range.mpr ht_lt))
  have ht41 : exactVal env M₀ t_41 = some (.int (t41Val t : ℤ)) := eval_t41_exact htid ht_lt
  have hvars : ∀ v ∈ ([.tid] : List Var), ∃ w, env v = some (.int w) := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact ⟨t, htid⟩
  have hhalf : ∀ (add4 : Nat) (hadd : add4 = 0 ∨ add4 = 4)
      (aTerm s0T s1T fw0T fw1T pt0T pt1T cd0T cd1T ps0T ps1T : SymTerm)
      (dL dH : Fin sz.D),
      let a := t41Val t + 0 + add4
      let s0 := swizInvNat a
      let s1 := swizInvNat (a ^^^ 64)
      let m0 := swizBranchHit a a 0 576
      let m1 := swizBranchHit a (a ^^^ 64) 64 448
      exactVal env M₀ cd0T = some (.int (if m0 then 1 else 0)) →
      exactVal env M₀ cd1T = some (.int (if m1 then 1 else 0)) →
      exactVal env M₀ pt0T = some (.int ((s0 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt1T = some (.int ((s1 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ (.app2 (.ibin .and { basic := .u, width := .w64 }) ps0T (.const 1)) = some (.int (((s0 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (.app2 (.ibin .and { basic := .u, width := .w64 }) ps1T (.const 1)) = some (.int (((s1 >>> 8) &&& 1 : Nat) : ℤ)) →
      isPureIntExpr [.tid] (.app2 (.ibin .and { basic := .u, width := .w64 }) ps0T (.const 1)) = true →
      isPureIntExpr [.tid] (.app2 (.ibin .and { basic := .u, width := .w64 }) ps1T (.const 1)) = true →
      (dL : ℤ) = (((t % 8) * 8 + 0 + (if add4 == 0 then 0 else 2) : Nat) : ℤ) →
      (dH : ℤ) = (((t % 8) * 8 + 0 + (if add4 == 0 then 0 else 2) + 1 : Nat) : ℤ) →
      exactVal env M₀
        (.app3 .selp (.app2 (.pbin .and) cd0T (.app1 .pnot cd1T))
          (.app3 (.familyReadOf 0 270 0) pt0T (.var (.iter 0)) (.app2 .idxCons (.app2 (.ibin .and { basic := .u, width := .w64 }) ps0T (.const 1)) (.const 0)))
          (.app3 .selp (.app2 (.pbin .and) cd1T (.app2 (.pbin .or) (.app1 .pnot cd0T) (.app2 (.setp .eq { basic := .s, width := .w64 }) pt0T pt1T)))
            (.app3 (.familyReadOf 0 273 0) pt1T (.var (.iter 0)) (.app2 .idxCons (.app2 (.ibin .and { basic := .u, width := .w64 }) ps1T (.const 1)) (.const 0)))
            (.app1 (.initShared .w32) aTerm))) =
        some (.pair
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dL : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dH : 𝕜) : ExtReal 𝕜))) := by
    intro add4 hadd aTerm s0T s1T fw0T fw1T pt0T pt1T cd0T cd1T ps0T ps1T dL dH
    dsimp only
    intro hb0 hb1 hpt0 hpt1 hp0T hp1T hnp0 hnp1 hdL hdH
    have hchk : checkW01Half 0 add4 t = true := by
      have h1 := List.all_eq_true.mp w01_check_all 0 (List.mem_range.mpr (by decide))
      have h2 := List.all_eq_true.mp h1 add4 (by rcases hadd with rfl | rfl <;> simp)
      exact List.all_eq_true.mp h2 t (List.mem_range.mpr ht_lt)
    unfold checkW01Half at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hxor, hbody⟩ := hchk
    rw [exactVal_selp2 hb0 hb1 hpt0 hpt1 hxor]
    split_ifs with hm0
    · simp only [hm0, ↓reduceIte, decide_eq_true_eq] at hbody
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hbody
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (Or.inl rfl)
        hbase hruns (EnvGlobalAgree.refl env) hpt0 hiter0 hp0T hvars hnp0
        hb_eq (by rw [hi_eq, hrL]) (by rw [hi_eq, hrH]) hh_eq (by rw [hdL, hcL]) (by rw [hdH, hcH])
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbody
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hbody
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (Or.inr (Or.inl rfl))
        hbase hruns (EnvGlobalAgree.refl env) hpt1 hiter0 hp1T hvars hnp1
        hb_eq (by rw [hi_eq, hrL]) (by rw [hi_eq, hrH]) hh_eq (by rw [hdL, hcL]) (by rw [hdH, hcH])
  -- Half 0 (add4 = 0)
  set a0 := t41Val t + 0 + 0
  have ha0_lt : a0 < 2 ^ 20 := by omega
  have ha0 : exactVal env M₀ t_41 = some (.int (a0 : ℤ)) := by simpa [a0] using ht41
  have hx01 : exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) t_41 (.const 64)) = some (.int ((a0 ^^^ 64 : Nat) : ℤ)) :=
    exactVal_xor_u32_const (by omega) (by decide) ha0
  have hs00 : exactVal env M₀ t_44 = some (.int (swizInvNat a0 : ℤ)) := exactVal_swizInv ha0 (by omega)
  have hs01 : exactVal env M₀ t_53 = some (.int (swizInvNat (a0 ^^^ 64) : ℤ)) :=
    exactVal_swizInv hx01 ((Nat.xor_lt_two_pow ha0_lt (by decide : 64 < 2 ^ 20)).trans (by decide))
  have hfw00 : exactVal env M₀ t_47 = some (.int (if swizBranchHit a0 a0 0 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_47 = some (.int (if swizFwdNat 0 576 (swizInvNat a0) == a0 then 1 else 0)) :=
      exactVal_swizFwd0 ht25 hs00 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hfw01 : exactVal env M₀ t_56 = some (.int (if swizBranchHit a0 (a0 ^^^ 64) 64 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_56 = some (.int (if swizFwdNat 64 448 (swizInvNat (a0 ^^^ 64)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 64) (c4 := 448) (by decide) (by decide) ht25 hs01 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt00 : exactVal env M₀ t_48 = some (.int ((swizInvNat a0 &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 a0; omega) (by decide) hs00
  have hpt01 : exactVal env M₀ t_57 = some (.int ((swizInvNat (a0 ^^^ 64) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 ^^^ 64); omega) (by decide) hs01
  have hcd00 := exactVal_branchCond ht25 hfw00 hpt00 htid
  have hcd01 := exactVal_branchCond ht25 hfw01 hpt01 htid
  have hp00 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat a0) 8; have := swizInvNat_lt_512 a0; omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs00)
  have hp01 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 ^^^ 64)) 8; have := swizInvNat_lt_512 (a0 ^^^ 64); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs01)
  have hH0 := hhalf 0 (Or.inl rfl) t_41 t_44 t_53 t_47 t_56 t_48 t_57 t_49 t_58 t_46 t_55 d0 d1
    hcd00 hcd01 hpt00 hpt01 hp00 hp01 (by decide) (by decide) (by simp only [beq_self_eq_true, ↓reduceIte, add_zero]; omega) (by simp only [beq_self_eq_true, ↓reduceIte, add_zero]; omega)
  -- Half 1 (add4 = 4)
  set a4 := t41Val t + 0 + 4
  have ha4_lt : a4 < 2 ^ 20 := by omega
  have ha4 : exactVal env M₀ t_59 = some (.int (a4 : ℤ)) := by rw [t_59]; simpa [a4, a0] using exactVal_add_u32_4 (by omega) ha0
  have hx41 : exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) t_59 (.const 64)) = some (.int ((a4 ^^^ 64 : Nat) : ℤ)) :=
    exactVal_xor_u32_const (by omega) (by decide) ha4
  have hs40 : exactVal env M₀ t_62 = some (.int (swizInvNat a4 : ℤ)) := exactVal_swizInv ha4 (by omega)
  have hs41 : exactVal env M₀ t_71 = some (.int (swizInvNat (a4 ^^^ 64) : ℤ)) :=
    exactVal_swizInv hx41 ((Nat.xor_lt_two_pow ha4_lt (by decide : 64 < 2 ^ 20)).trans (by decide))
  have hfw40 : exactVal env M₀ t_65 = some (.int (if swizBranchHit a4 a4 0 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_65 = some (.int (if swizFwdNat 0 576 (swizInvNat a4) == a4 then 1 else 0)) :=
      exactVal_swizFwd0 ht25 hs40 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hfw41 : exactVal env M₀ t_74 = some (.int (if swizBranchHit a4 (a4 ^^^ 64) 64 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_74 = some (.int (if swizFwdNat 64 448 (swizInvNat (a4 ^^^ 64)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 64) (c4 := 448) (by decide) (by decide) ht25 hs41 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt40 : exactVal env M₀ t_66 = some (.int ((swizInvNat a4 &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 a4; omega) (by decide) hs40
  have hpt41 : exactVal env M₀ t_75 = some (.int ((swizInvNat (a4 ^^^ 64) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 ^^^ 64); omega) (by decide) hs41
  have hcd40 := exactVal_branchCond ht25 hfw40 hpt40 htid
  have hcd41 := exactVal_branchCond ht25 hfw41 hpt41 htid
  have hp40 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat a4) 8; have := swizInvNat_lt_512 a4; omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs40)
  have hp41 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 ^^^ 64)) 8; have := swizInvNat_lt_512 (a4 ^^^ 64); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs41)
  have hH1 := hhalf 4 (Or.inr rfl) t_59 t_62 t_71 t_65 t_74 t_66 t_75 t_67 t_76 t_64 t_73 d2 d3
    hcd40 hcd41 hpt40 hpt41 hp40 hp41 (by decide) (by decide) (by rw [hd2]; push_cast; ring) (by rw [hd3]; push_cast; ring)
  exact exactVal_pack_b64 hH0 hH1 (by intro x y h; cases h.1)

private theorem eval_w1_val {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : Nat}
    (cf : ConvFacts L M₀ sz i)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hgrid : InGrid L 256 cid t)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : summary.ExactDefsRun env M₀)
    (ht25 : exactVal env M₀ t_25 = some (.int 1))
    {b_f : Fin sz.B} {i_f : Fin (sz.seqlen_q b_f)} {h_f : Fin sz.H}
    {d0 d1 d2 d3 : Fin sz.D}
    (hb_eq : (b_f : ℤ) = (cid.y : ℤ))
    (hi_eq : (i_f : ℤ) = ((64 * cid.x + t / 8 : Nat) : ℤ))
    (hh_eq : (h_f : ℤ) = (cid.z : ℤ))
    (hd0 : (d0 : ℤ) = (((t % 8) * 8 + 4 : Nat) : ℤ))
    (hd1 : (d1 : ℤ) = (((t % 8) * 8 + 5 : Nat) : ℤ))
    (hd2 : (d2 : ℤ) = (((t % 8) * 8 + 6 : Nat) : ℤ))
    (hd3 : (d3 : ℤ) = (((t % 8) * 8 + 7 : Nat) : ℤ)) :
    let val (d : Fin sz.D) : Val 𝕜 :=
      .num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d : 𝕜) : ExtReal 𝕜)
    exactVal env M₀ w_1.value = some (.pair (.pair (val d0) (val d1)) (.pair (val d2) (val d3))) := by
  have ht_lt : t < 256 := hgrid.2.2.2
  have htid : env .tid = some (.int t) := by
    rw [hbase .tid rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
  have hiter0 : exactVal env M₀ (.var (.iter 0)) = some (.int 0) := by
    rw [exactVal_var, hbase (.iter 0) rfl]; simp [writeBaseEnv, envAt]
  have ht41_bound : t41Val t < 4096 :=
    of_decide_eq_true (List.all_eq_true.mp t41_lt t (List.mem_range.mpr ht_lt))
  have ht41 : exactVal env M₀ t_41 = some (.int (t41Val t : ℤ)) := eval_t41_exact htid ht_lt
  have hvars : ∀ v ∈ ([.tid] : List Var), ∃ w, env v = some (.int w) := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact ⟨t, htid⟩
  have hhalf : ∀ (add4 : Nat) (hadd : add4 = 0 ∨ add4 = 4)
      (aTerm s0T s1T fw0T fw1T pt0T pt1T cd0T cd1T ps0T ps1T : SymTerm)
      (dL dH : Fin sz.D),
      let a := t41Val t + 8 + add4
      let s0 := swizInvNat a
      let s1 := swizInvNat (a ^^^ 64)
      let m0 := swizBranchHit a a 0 576
      let m1 := swizBranchHit a (a ^^^ 64) 64 448
      exactVal env M₀ cd0T = some (.int (if m0 then 1 else 0)) →
      exactVal env M₀ cd1T = some (.int (if m1 then 1 else 0)) →
      exactVal env M₀ pt0T = some (.int ((s0 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt1T = some (.int ((s1 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ (.app2 (.ibin .and { basic := .u, width := .w64 }) ps0T (.const 1)) = some (.int (((s0 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (.app2 (.ibin .and { basic := .u, width := .w64 }) ps1T (.const 1)) = some (.int (((s1 >>> 8) &&& 1 : Nat) : ℤ)) →
      isPureIntExpr [.tid] (.app2 (.ibin .and { basic := .u, width := .w64 }) ps0T (.const 1)) = true →
      isPureIntExpr [.tid] (.app2 (.ibin .and { basic := .u, width := .w64 }) ps1T (.const 1)) = true →
      (dL : ℤ) = (((t % 8) * 8 + 4 + (if add4 == 0 then 0 else 2) : Nat) : ℤ) →
      (dH : ℤ) = (((t % 8) * 8 + 4 + (if add4 == 0 then 0 else 2) + 1 : Nat) : ℤ) →
      exactVal env M₀
        (.app3 .selp (.app2 (.pbin .and) cd0T (.app1 .pnot cd1T))
          (.app3 (.familyReadOf 0 270 0) pt0T (.var (.iter 0)) (.app2 .idxCons (.app2 (.ibin .and { basic := .u, width := .w64 }) ps0T (.const 1)) (.const 0)))
          (.app3 .selp (.app2 (.pbin .and) cd1T (.app2 (.pbin .or) (.app1 .pnot cd0T) (.app2 (.setp .eq { basic := .s, width := .w64 }) pt0T pt1T)))
            (.app3 (.familyReadOf 0 273 0) pt1T (.var (.iter 0)) (.app2 .idxCons (.app2 (.ibin .and { basic := .u, width := .w64 }) ps1T (.const 1)) (.const 0)))
            (.app1 (.initShared .w32) aTerm))) =
        some (.pair
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dL : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dH : 𝕜) : ExtReal 𝕜))) := by
    intro add4 hadd aTerm s0T s1T fw0T fw1T pt0T pt1T cd0T cd1T ps0T ps1T dL dH
    dsimp only
    intro hb0 hb1 hpt0 hpt1 hp0T hp1T hnp0 hnp1 hdL hdH
    have hchk : checkW01Half 1 add4 t = true := by
      have h1 := List.all_eq_true.mp w01_check_all 1 (List.mem_range.mpr (by decide))
      have h2 := List.all_eq_true.mp h1 add4 (by rcases hadd with rfl | rfl <;> simp)
      exact List.all_eq_true.mp h2 t (List.mem_range.mpr ht_lt)
    unfold checkW01Half at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hxor, hbody⟩ := hchk
    rw [exactVal_selp2 hb0 hb1 hpt0 hpt1 hxor]
    split_ifs with hm0
    · simp only [hm0, ↓reduceIte, decide_eq_true_eq] at hbody
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hbody
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (Or.inl rfl)
        hbase hruns (EnvGlobalAgree.refl env) hpt0 hiter0 hp0T hvars hnp0
        hb_eq (by rw [hi_eq, hrL]) (by rw [hi_eq, hrH]) hh_eq (by rw [hdL, hcL]) (by rw [hdH, hcH])
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbody
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hbody
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (Or.inr (Or.inl rfl))
        hbase hruns (EnvGlobalAgree.refl env) hpt1 hiter0 hp1T hvars hnp1
        hb_eq (by rw [hi_eq, hrL]) (by rw [hi_eq, hrH]) hh_eq (by rw [hdL, hcL]) (by rw [hdH, hcH])
  -- Half 0 (add4 = 0)
  set a0 := t41Val t + 8 + 0
  have ha0_lt : a0 < 2 ^ 20 := by omega
  have ha0 : exactVal env M₀ t_78 = some (.int (a0 : ℤ)) := by rw [t_78]; simpa [a0] using exactVal_add_s32_const (c := 8) (by omega) (by decide) ht41
  have hx01 : exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) t_78 (.const 64)) = some (.int ((a0 ^^^ 64 : Nat) : ℤ)) :=
    exactVal_xor_u32_const (by omega) (by decide) ha0
  have hs00 : exactVal env M₀ t_81 = some (.int (swizInvNat a0 : ℤ)) := exactVal_swizInv ha0 (by omega)
  have hs01 : exactVal env M₀ t_90 = some (.int (swizInvNat (a0 ^^^ 64) : ℤ)) :=
    exactVal_swizInv hx01 ((Nat.xor_lt_two_pow ha0_lt (by decide : 64 < 2 ^ 20)).trans (by decide))
  have hfw00 : exactVal env M₀ t_84 = some (.int (if swizBranchHit a0 a0 0 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_84 = some (.int (if swizFwdNat 0 576 (swizInvNat a0) == a0 then 1 else 0)) :=
      exactVal_swizFwd0 ht25 hs00 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hfw01 : exactVal env M₀ t_93 = some (.int (if swizBranchHit a0 (a0 ^^^ 64) 64 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_93 = some (.int (if swizFwdNat 64 448 (swizInvNat (a0 ^^^ 64)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 64) (c4 := 448) (by decide) (by decide) ht25 hs01 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt00 : exactVal env M₀ t_85 = some (.int ((swizInvNat a0 &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 a0; omega) (by decide) hs00
  have hpt01 : exactVal env M₀ t_94 = some (.int ((swizInvNat (a0 ^^^ 64) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 ^^^ 64); omega) (by decide) hs01
  have hcd00 := exactVal_branchCond ht25 hfw00 hpt00 htid
  have hcd01 := exactVal_branchCond ht25 hfw01 hpt01 htid
  have hp00 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat a0) 8; have := swizInvNat_lt_512 a0; omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs00)
  have hp01 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 ^^^ 64)) 8; have := swizInvNat_lt_512 (a0 ^^^ 64); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs01)
  have hH0 := hhalf 0 (Or.inl rfl) t_78 t_81 t_90 t_84 t_93 t_85 t_94 t_86 t_95 t_83 t_92 d0 d1
    hcd00 hcd01 hpt00 hpt01 hp00 hp01 (by decide) (by decide) (by simp only [beq_self_eq_true, ↓reduceIte, add_zero]; omega) (by simp only [beq_self_eq_true, ↓reduceIte, add_zero]; omega)
  -- Half 1 (add4 = 4)
  set a4 := t41Val t + 8 + 4
  have ha4_lt : a4 < 2 ^ 20 := by omega
  have ha4 : exactVal env M₀ t_96 = some (.int (a4 : ℤ)) := by rw [t_96]; simpa [a4, a0] using exactVal_add_u32_4 (by omega) ha0
  have hx41 : exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) t_96 (.const 64)) = some (.int ((a4 ^^^ 64 : Nat) : ℤ)) :=
    exactVal_xor_u32_const (by omega) (by decide) ha4
  have hs40 : exactVal env M₀ t_99 = some (.int (swizInvNat a4 : ℤ)) := exactVal_swizInv ha4 (by omega)
  have hs41 : exactVal env M₀ t_108 = some (.int (swizInvNat (a4 ^^^ 64) : ℤ)) :=
    exactVal_swizInv hx41 ((Nat.xor_lt_two_pow ha4_lt (by decide : 64 < 2 ^ 20)).trans (by decide))
  have hfw40 : exactVal env M₀ t_102 = some (.int (if swizBranchHit a4 a4 0 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_102 = some (.int (if swizFwdNat 0 576 (swizInvNat a4) == a4 then 1 else 0)) :=
      exactVal_swizFwd0 ht25 hs40 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hfw41 : exactVal env M₀ t_111 = some (.int (if swizBranchHit a4 (a4 ^^^ 64) 64 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_111 = some (.int (if swizFwdNat 64 448 (swizInvNat (a4 ^^^ 64)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 64) (c4 := 448) (by decide) (by decide) ht25 hs41 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt40 : exactVal env M₀ t_103 = some (.int ((swizInvNat a4 &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 a4; omega) (by decide) hs40
  have hpt41 : exactVal env M₀ t_112 = some (.int ((swizInvNat (a4 ^^^ 64) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 ^^^ 64); omega) (by decide) hs41
  have hcd40 := exactVal_branchCond ht25 hfw40 hpt40 htid
  have hcd41 := exactVal_branchCond ht25 hfw41 hpt41 htid
  have hp40 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat a4) 8; have := swizInvNat_lt_512 a4; omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs40)
  have hp41 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 ^^^ 64)) 8; have := swizInvNat_lt_512 (a4 ^^^ 64); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs41)
  have hH1 := hhalf 4 (Or.inr rfl) t_96 t_99 t_108 t_102 t_111 t_103 t_112 t_104 t_113 t_101 t_110 d2 d3
    hcd40 hcd41 hpt40 hpt41 hp40 hp41 (by decide) (by decide) (by rw [hd2]; push_cast; ring) (by rw [hd3]; push_cast; ring)
  exact exactVal_pack_b64 hH0 hH1 (by intro x y h; cases h.1)

private theorem eval_w2_val {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : Nat}
    (cf : ConvFacts L M₀ sz i)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hgrid : InGrid L 256 cid t)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : summary.ExactDefsRun env M₀)
    (ht25 : exactVal env M₀ t_25 = some (.int 1))
    {b_f : Fin sz.B} {i_f : Fin (sz.seqlen_q b_f)} {h_f : Fin sz.H}
    {d0 d1 d2 d3 : Fin sz.D}
    (hb_eq : (b_f : ℤ) = (cid.y : ℤ))
    (hi_eq : (i_f : ℤ) = ((64 * cid.x + t / 8 : Nat) : ℤ))
    (hh_eq : (h_f : ℤ) = (cid.z : ℤ))
    (hd0 : (d0 : ℤ) = ((64 + (t % 8) * 8 + 0 : Nat) : ℤ))
    (hd1 : (d1 : ℤ) = ((64 + (t % 8) * 8 + 1 : Nat) : ℤ))
    (hd2 : (d2 : ℤ) = ((64 + (t % 8) * 8 + 2 : Nat) : ℤ))
    (hd3 : (d3 : ℤ) = ((64 + (t % 8) * 8 + 3 : Nat) : ℤ)) :
    let val (d : Fin sz.D) : Val 𝕜 :=
      .num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d : 𝕜) : ExtReal 𝕜)
    exactVal env M₀ w_2.value = some (.pair (.pair (val d0) (val d1)) (.pair (val d2) (val d3))) := by
  have ht_lt : t < 256 := hgrid.2.2.2
  have htid : env .tid = some (.int t) := by
    rw [hbase .tid rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
  have hiter0 : exactVal env M₀ (.var (.iter 0)) = some (.int 0) := by
    rw [exactVal_var, hbase (.iter 0) rfl]; simp [writeBaseEnv, envAt]
  have ht41_bound : t41Val t < 4096 :=
    of_decide_eq_true (List.all_eq_true.mp t41_lt t (List.mem_range.mpr ht_lt))
  have ht41 : exactVal env M₀ t_41 = some (.int (t41Val t : ℤ)) := eval_t41_exact htid ht_lt
  have hvars : ∀ v ∈ ([.tid] : List Var), ∃ w, env v = some (.int w) := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact ⟨t, htid⟩
  have hhalf : ∀ (add4 : Nat) (hadd : add4 = 0 ∨ add4 = 4)
      (aTerm s0T s1T fw0T fw1T pt0T pt1T cd0T cd1T ps0T ps1T : SymTerm)
      (dL dH : Fin sz.D),
      let a := t41Val t + 8192 + add4
      let s0 := swizInvNat (a - 8192)
      let s1 := swizInvNat (a ^^^ 8256)
      let m0 := swizBranchHit a (a - 8192) 8192 576
      let m1 := swizBranchHit a (a ^^^ 8256) 8256 448
      exactVal env M₀ cd0T = some (.int (if m0 then 1 else 0)) →
      exactVal env M₀ cd1T = some (.int (if m1 then 1 else 0)) →
      exactVal env M₀ pt0T = some (.int ((s0 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt1T = some (.int ((s1 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ (.app2 (.ibin .and { basic := .u, width := .w64 }) ps0T (.const 1)) = some (.int (((s0 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (.app2 (.ibin .and { basic := .u, width := .w64 }) ps1T (.const 1)) = some (.int (((s1 >>> 8) &&& 1 : Nat) : ℤ)) →
      isPureIntExpr [.tid] (.app2 (.ibin .and { basic := .u, width := .w64 }) ps0T (.const 1)) = true →
      isPureIntExpr [.tid] (.app2 (.ibin .and { basic := .u, width := .w64 }) ps1T (.const 1)) = true →
      (dL : ℤ) = ((64 + (t % 8) * 8 + 0 + (if add4 == 0 then 0 else 2) : Nat) : ℤ) →
      (dH : ℤ) = ((64 + (t % 8) * 8 + 0 + (if add4 == 0 then 0 else 2) + 1 : Nat) : ℤ) →
      exactVal env M₀
        (.app3 .selp (.app2 (.pbin .and) cd0T (.app1 .pnot cd1T))
          (.app3 (.familyReadOf 0 279 0) pt0T (.var (.iter 0)) (.app2 .idxCons (.app2 (.ibin .and { basic := .u, width := .w64 }) ps0T (.const 1)) (.const 0)))
          (.app3 .selp (.app2 (.pbin .and) cd1T (.app2 (.pbin .or) (.app1 .pnot cd0T) (.app2 (.setp .eq { basic := .s, width := .w64 }) pt0T pt1T)))
            (.app3 (.familyReadOf 0 281 0) pt1T (.var (.iter 0)) (.app2 .idxCons (.app2 (.ibin .and { basic := .u, width := .w64 }) ps1T (.const 1)) (.const 0)))
            (.app1 (.initShared .w32) aTerm))) =
        some (.pair
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dL : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dH : 𝕜) : ExtReal 𝕜))) := by
    intro add4 hadd aTerm s0T s1T fw0T fw1T pt0T pt1T cd0T cd1T ps0T ps1T dL dH
    dsimp only
    intro hb0 hb1 hpt0 hpt1 hp0T hp1T hnp0 hnp1 hdL hdH
    have hchk : checkW23Half 0 add4 t = true := by
      have h1 := List.all_eq_true.mp w23_check_all 0 (List.mem_range.mpr (by decide))
      have h2 := List.all_eq_true.mp h1 add4 (by rcases hadd with rfl | rfl <;> simp)
      exact List.all_eq_true.mp h2 t (List.mem_range.mpr ht_lt)
    unfold checkW23Half at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨_, hxor⟩, hbody⟩ := hchk
    have ha_eq : t41Val t + 8192 + 0 * 8 + add4 = t41Val t + 8192 + add4 := by omega
    rw [ha_eq] at hxor hbody
    rw [exactVal_selp2 hb0 hb1 hpt0 hpt1 hxor]
    split_ifs with hm0
    · simp only [hm0, ↓reduceIte, decide_eq_true_eq] at hbody
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hbody
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        hbase hruns (EnvGlobalAgree.refl env) hpt0 hiter0 hp0T hvars hnp0
        hb_eq (by rw [hi_eq, hrL]) (by rw [hi_eq, hrH]) hh_eq (by rw [hdL, hcL]) (by rw [hdH, hcH])
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbody
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hbody
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        hbase hruns (EnvGlobalAgree.refl env) hpt1 hiter0 hp1T hvars hnp1
        hb_eq (by rw [hi_eq, hrL]) (by rw [hi_eq, hrH]) hh_eq (by rw [hdL, hcL]) (by rw [hdH, hcH])
  -- Half 0 (add4 = 0)
  set a0 := t41Val t + 8192 + 0
  have ha0_lt : a0 < 2 ^ 20 := by omega
  have ha0 : exactVal env M₀ t_117 = some (.int (a0 : ℤ)) := by
    rw [t_117]; simpa [a0] using exactVal_add_b32_n (by omega) (by decide) ht41 (exactVal_const env M₀ 8192)
  have hx00 : exactVal env M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) t_117 (.const 8192)) = some (.int ((a0 - 8192 : Nat) : ℤ)) := by
    have h := exactVal_sub_u64_const (c := 8192) (by omega) (by decide) ha0
    simpa [subU64Nat, (by omega : 8192 ≤ a0)] using h
  have hx01 : exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) t_117 (.const 8256)) = some (.int ((a0 ^^^ 8256 : Nat) : ℤ)) :=
    exactVal_xor_u32_const (by omega) (by decide) ha0
  have hs00 : exactVal env M₀ t_121 = some (.int (swizInvNat (a0 - 8192) : ℤ)) := exactVal_swizInv hx00 (by omega)
  have hs01 : exactVal env M₀ t_130 = some (.int (swizInvNat (a0 ^^^ 8256) : ℤ)) :=
    exactVal_swizInv hx01 ((Nat.xor_lt_two_pow ha0_lt (by decide : 8256 < 2 ^ 20)).trans (by decide))
  have hfw00 : exactVal env M₀ t_124 = some (.int (if swizBranchHit a0 (a0 - 8192) 8192 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_124 = some (.int (if swizFwdNat 8192 576 (swizInvNat (a0 - 8192)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8192) (c4 := 576) (by decide) (by decide) ht25 hs00 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hfw01 : exactVal env M₀ t_133 = some (.int (if swizBranchHit a0 (a0 ^^^ 8256) 8256 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_133 = some (.int (if swizFwdNat 8256 448 (swizInvNat (a0 ^^^ 8256)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8256) (c4 := 448) (by decide) (by decide) ht25 hs01 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt00 : exactVal env M₀ t_125 = some (.int ((swizInvNat (a0 - 8192) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 - 8192); omega) (by decide) hs00
  have hpt01 : exactVal env M₀ t_134 = some (.int ((swizInvNat (a0 ^^^ 8256) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 ^^^ 8256); omega) (by decide) hs01
  have hcd00 := exactVal_branchCond ht25 hfw00 hpt00 htid
  have hcd01 := exactVal_branchCond ht25 hfw01 hpt01 htid
  have hp00 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 - 8192)) 8; have := swizInvNat_lt_512 (a0 - 8192); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs00)
  have hp01 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 ^^^ 8256)) 8; have := swizInvNat_lt_512 (a0 ^^^ 8256); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs01)
  have hH0 := hhalf 0 (Or.inl rfl) t_117 t_121 t_130 t_124 t_133 t_125 t_134 t_126 t_135 t_123 t_132 d0 d1
    hcd00 hcd01 hpt00 hpt01 hp00 hp01 (by decide) (by decide) (by simp only [beq_self_eq_true, ↓reduceIte, add_zero]; omega) (by simp only [beq_self_eq_true, ↓reduceIte, add_zero]; omega)
  -- Half 1 (add4 = 4)
  set a4 := t41Val t + 8192 + 4
  have ha4_lt : a4 < 2 ^ 20 := by omega
  have ha4 : exactVal env M₀ t_136 = some (.int (a4 : ℤ)) := by rw [t_136]; simpa [a4, a0] using exactVal_add_u32_4 (by omega) ha0
  have hx40 : exactVal env M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) t_136 (.const 8192)) = some (.int ((a4 - 8192 : Nat) : ℤ)) := by
    have h := exactVal_sub_u64_const (c := 8192) (by omega) (by decide) ha4
    simpa [subU64Nat, (by omega : 8192 ≤ a4)] using h
  have hx41 : exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) t_136 (.const 8256)) = some (.int ((a4 ^^^ 8256 : Nat) : ℤ)) :=
    exactVal_xor_u32_const (by omega) (by decide) ha4
  have hs40 : exactVal env M₀ t_140 = some (.int (swizInvNat (a4 - 8192) : ℤ)) := exactVal_swizInv hx40 (by omega)
  have hs41 : exactVal env M₀ t_149 = some (.int (swizInvNat (a4 ^^^ 8256) : ℤ)) :=
    exactVal_swizInv hx41 ((Nat.xor_lt_two_pow ha4_lt (by decide : 8256 < 2 ^ 20)).trans (by decide))
  have hfw40 : exactVal env M₀ t_143 = some (.int (if swizBranchHit a4 (a4 - 8192) 8192 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_143 = some (.int (if swizFwdNat 8192 576 (swizInvNat (a4 - 8192)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8192) (c4 := 576) (by decide) (by decide) ht25 hs40 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hfw41 : exactVal env M₀ t_152 = some (.int (if swizBranchHit a4 (a4 ^^^ 8256) 8256 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_152 = some (.int (if swizFwdNat 8256 448 (swizInvNat (a4 ^^^ 8256)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8256) (c4 := 448) (by decide) (by decide) ht25 hs41 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt40 : exactVal env M₀ t_144 = some (.int ((swizInvNat (a4 - 8192) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 - 8192); omega) (by decide) hs40
  have hpt41 : exactVal env M₀ t_153 = some (.int ((swizInvNat (a4 ^^^ 8256) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 ^^^ 8256); omega) (by decide) hs41
  have hcd40 := exactVal_branchCond ht25 hfw40 hpt40 htid
  have hcd41 := exactVal_branchCond ht25 hfw41 hpt41 htid
  have hp40 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 - 8192)) 8; have := swizInvNat_lt_512 (a4 - 8192); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs40)
  have hp41 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 ^^^ 8256)) 8; have := swizInvNat_lt_512 (a4 ^^^ 8256); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs41)
  have hH1 := hhalf 4 (Or.inr rfl) t_136 t_140 t_149 t_143 t_152 t_144 t_153 t_145 t_154 t_142 t_151 d2 d3
    hcd40 hcd41 hpt40 hpt41 hp40 hp41 (by decide) (by decide) (by rw [hd2]; push_cast; ring) (by rw [hd3]; push_cast; ring)
  exact exactVal_pack_b64 hH0 hH1 (by intro x y h; cases h.1)

private theorem eval_w3_val {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : Nat}
    (cf : ConvFacts L M₀ sz i)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hgrid : InGrid L 256 cid t)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : summary.ExactDefsRun env M₀)
    (ht25 : exactVal env M₀ t_25 = some (.int 1))
    {b_f : Fin sz.B} {i_f : Fin (sz.seqlen_q b_f)} {h_f : Fin sz.H}
    {d0 d1 d2 d3 : Fin sz.D}
    (hb_eq : (b_f : ℤ) = (cid.y : ℤ))
    (hi_eq : (i_f : ℤ) = ((64 * cid.x + t / 8 : Nat) : ℤ))
    (hh_eq : (h_f : ℤ) = (cid.z : ℤ))
    (hd0 : (d0 : ℤ) = ((64 + (t % 8) * 8 + 4 : Nat) : ℤ))
    (hd1 : (d1 : ℤ) = ((64 + (t % 8) * 8 + 5 : Nat) : ℤ))
    (hd2 : (d2 : ℤ) = ((64 + (t % 8) * 8 + 6 : Nat) : ℤ))
    (hd3 : (d3 : ℤ) = ((64 + (t % 8) * 8 + 7 : Nat) : ℤ)) :
    let val (d : Fin sz.D) : Val 𝕜 :=
      .num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d : 𝕜) : ExtReal 𝕜)
    exactVal env M₀ w_3.value = some (.pair (.pair (val d0) (val d1)) (.pair (val d2) (val d3))) := by
  have ht_lt : t < 256 := hgrid.2.2.2
  have htid : env .tid = some (.int t) := by
    rw [hbase .tid rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
  have hiter0 : exactVal env M₀ (.var (.iter 0)) = some (.int 0) := by
    rw [exactVal_var, hbase (.iter 0) rfl]; simp [writeBaseEnv, envAt]
  have ht41_bound : t41Val t < 4096 :=
    of_decide_eq_true (List.all_eq_true.mp t41_lt t (List.mem_range.mpr ht_lt))
  have ht41 : exactVal env M₀ t_41 = some (.int (t41Val t : ℤ)) := eval_t41_exact htid ht_lt
  have hvars : ∀ v ∈ ([.tid] : List Var), ∃ w, env v = some (.int w) := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact ⟨t, htid⟩
  have hhalf : ∀ (add4 : Nat) (hadd : add4 = 0 ∨ add4 = 4)
      (aTerm s0T s1T fw0T fw1T pt0T pt1T cd0T cd1T ps0T ps1T : SymTerm)
      (dL dH : Fin sz.D),
      let a := t41Val t + 8200 + add4
      let s0 := swizInvNat (a - 8192)
      let s1 := swizInvNat (a ^^^ 8256)
      let m0 := swizBranchHit a (a - 8192) 8192 576
      let m1 := swizBranchHit a (a ^^^ 8256) 8256 448
      exactVal env M₀ cd0T = some (.int (if m0 then 1 else 0)) →
      exactVal env M₀ cd1T = some (.int (if m1 then 1 else 0)) →
      exactVal env M₀ pt0T = some (.int ((s0 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt1T = some (.int ((s1 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ (.app2 (.ibin .and { basic := .u, width := .w64 }) ps0T (.const 1)) = some (.int (((s0 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (.app2 (.ibin .and { basic := .u, width := .w64 }) ps1T (.const 1)) = some (.int (((s1 >>> 8) &&& 1 : Nat) : ℤ)) →
      isPureIntExpr [.tid] (.app2 (.ibin .and { basic := .u, width := .w64 }) ps0T (.const 1)) = true →
      isPureIntExpr [.tid] (.app2 (.ibin .and { basic := .u, width := .w64 }) ps1T (.const 1)) = true →
      (dL : ℤ) = ((64 + (t % 8) * 8 + 4 + (if add4 == 0 then 0 else 2) : Nat) : ℤ) →
      (dH : ℤ) = ((64 + (t % 8) * 8 + 4 + (if add4 == 0 then 0 else 2) + 1 : Nat) : ℤ) →
      exactVal env M₀
        (.app3 .selp (.app2 (.pbin .and) cd0T (.app1 .pnot cd1T))
          (.app3 (.familyReadOf 0 279 0) pt0T (.var (.iter 0)) (.app2 .idxCons (.app2 (.ibin .and { basic := .u, width := .w64 }) ps0T (.const 1)) (.const 0)))
          (.app3 .selp (.app2 (.pbin .and) cd1T (.app2 (.pbin .or) (.app1 .pnot cd0T) (.app2 (.setp .eq { basic := .s, width := .w64 }) pt0T pt1T)))
            (.app3 (.familyReadOf 0 281 0) pt1T (.var (.iter 0)) (.app2 .idxCons (.app2 (.ibin .and { basic := .u, width := .w64 }) ps1T (.const 1)) (.const 0)))
            (.app1 (.initShared .w32) aTerm))) =
        some (.pair
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dL : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dH : 𝕜) : ExtReal 𝕜))) := by
    intro add4 hadd aTerm s0T s1T fw0T fw1T pt0T pt1T cd0T cd1T ps0T ps1T dL dH
    dsimp only
    intro hb0 hb1 hpt0 hpt1 hp0T hp1T hnp0 hnp1 hdL hdH
    have hchk : checkW23Half 1 add4 t = true := by
      have h1 := List.all_eq_true.mp w23_check_all 1 (List.mem_range.mpr (by decide))
      have h2 := List.all_eq_true.mp h1 add4 (by rcases hadd with rfl | rfl <;> simp)
      exact List.all_eq_true.mp h2 t (List.mem_range.mpr ht_lt)
    unfold checkW23Half at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨_, hxor⟩, hbody⟩ := hchk
    have ha_eq : t41Val t + 8192 + 1 * 8 + add4 = t41Val t + 8200 + add4 := by omega
    rw [ha_eq] at hxor hbody
    rw [exactVal_selp2 hb0 hb1 hpt0 hpt1 hxor]
    split_ifs with hm0
    · simp only [hm0, ↓reduceIte, decide_eq_true_eq] at hbody
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hbody
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        hbase hruns (EnvGlobalAgree.refl env) hpt0 hiter0 hp0T hvars hnp0
        hb_eq (by rw [hi_eq, hrL]) (by rw [hi_eq, hrH]) hh_eq (by rw [hdL, hcL]) (by rw [hdH, hcH])
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbody
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hbody
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        hbase hruns (EnvGlobalAgree.refl env) hpt1 hiter0 hp1T hvars hnp1
        hb_eq (by rw [hi_eq, hrL]) (by rw [hi_eq, hrH]) hh_eq (by rw [hdL, hcL]) (by rw [hdH, hcH])
  -- Half 0 (add4 = 0)
  set a0 := t41Val t + 8200 + 0
  have ha0_lt : a0 < 2 ^ 20 := by omega
  have ha0 : exactVal env M₀ t_156 = some (.int (a0 : ℤ)) := by
    rw [t_156]; simpa [a0] using exactVal_add_b32_n (by omega) (by decide) ht41 (exactVal_const env M₀ 8200)
  have hx00 : exactVal env M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) t_156 (.const 8192)) = some (.int ((a0 - 8192 : Nat) : ℤ)) := by
    have h := exactVal_sub_u64_const (c := 8192) (by omega) (by decide) ha0
    simpa [subU64Nat, (by omega : 8192 ≤ a0)] using h
  have hx01 : exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) t_156 (.const 8256)) = some (.int ((a0 ^^^ 8256 : Nat) : ℤ)) :=
    exactVal_xor_u32_const (by omega) (by decide) ha0
  have hs00 : exactVal env M₀ t_160 = some (.int (swizInvNat (a0 - 8192) : ℤ)) := exactVal_swizInv hx00 (by omega)
  have hs01 : exactVal env M₀ t_169 = some (.int (swizInvNat (a0 ^^^ 8256) : ℤ)) :=
    exactVal_swizInv hx01 ((Nat.xor_lt_two_pow ha0_lt (by decide : 8256 < 2 ^ 20)).trans (by decide))
  have hfw00 : exactVal env M₀ t_163 = some (.int (if swizBranchHit a0 (a0 - 8192) 8192 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_163 = some (.int (if swizFwdNat 8192 576 (swizInvNat (a0 - 8192)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8192) (c4 := 576) (by decide) (by decide) ht25 hs00 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hfw01 : exactVal env M₀ t_172 = some (.int (if swizBranchHit a0 (a0 ^^^ 8256) 8256 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_172 = some (.int (if swizFwdNat 8256 448 (swizInvNat (a0 ^^^ 8256)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8256) (c4 := 448) (by decide) (by decide) ht25 hs01 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt00 : exactVal env M₀ t_164 = some (.int ((swizInvNat (a0 - 8192) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 - 8192); omega) (by decide) hs00
  have hpt01 : exactVal env M₀ t_173 = some (.int ((swizInvNat (a0 ^^^ 8256) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 ^^^ 8256); omega) (by decide) hs01
  have hcd00 := exactVal_branchCond ht25 hfw00 hpt00 htid
  have hcd01 := exactVal_branchCond ht25 hfw01 hpt01 htid
  have hp00 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 - 8192)) 8; have := swizInvNat_lt_512 (a0 - 8192); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs00)
  have hp01 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 ^^^ 8256)) 8; have := swizInvNat_lt_512 (a0 ^^^ 8256); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs01)
  have hH0 := hhalf 0 (Or.inl rfl) t_156 t_160 t_169 t_163 t_172 t_164 t_173 t_165 t_174 t_162 t_171 d0 d1
    hcd00 hcd01 hpt00 hpt01 hp00 hp01 (by decide) (by decide) (by simp only [beq_self_eq_true, ↓reduceIte, add_zero]; omega) (by simp only [beq_self_eq_true, ↓reduceIte, add_zero]; omega)
  -- Half 1 (add4 = 4)
  set a4 := t41Val t + 8200 + 4
  have ha4_lt : a4 < 2 ^ 20 := by omega
  have ha4 : exactVal env M₀ t_175 = some (.int (a4 : ℤ)) := by rw [t_175]; simpa [a4, a0] using exactVal_add_u32_4 (by omega) ha0
  have hx40 : exactVal env M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) t_175 (.const 8192)) = some (.int ((a4 - 8192 : Nat) : ℤ)) := by
    have h := exactVal_sub_u64_const (c := 8192) (by omega) (by decide) ha4
    simpa [subU64Nat, (by omega : 8192 ≤ a4)] using h
  have hx41 : exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) t_175 (.const 8256)) = some (.int ((a4 ^^^ 8256 : Nat) : ℤ)) :=
    exactVal_xor_u32_const (by omega) (by decide) ha4
  have hs40 : exactVal env M₀ t_179 = some (.int (swizInvNat (a4 - 8192) : ℤ)) := exactVal_swizInv hx40 (by omega)
  have hs41 : exactVal env M₀ t_188 = some (.int (swizInvNat (a4 ^^^ 8256) : ℤ)) :=
    exactVal_swizInv hx41 ((Nat.xor_lt_two_pow ha4_lt (by decide : 8256 < 2 ^ 20)).trans (by decide))
  have hfw40 : exactVal env M₀ t_182 = some (.int (if swizBranchHit a4 (a4 - 8192) 8192 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_182 = some (.int (if swizFwdNat 8192 576 (swizInvNat (a4 - 8192)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8192) (c4 := 576) (by decide) (by decide) ht25 hs40 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hfw41 : exactVal env M₀ t_191 = some (.int (if swizBranchHit a4 (a4 ^^^ 8256) 8256 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_191 = some (.int (if swizFwdNat 8256 448 (swizInvNat (a4 ^^^ 8256)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8256) (c4 := 448) (by decide) (by decide) ht25 hs41 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt40 : exactVal env M₀ t_183 = some (.int ((swizInvNat (a4 - 8192) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 - 8192); omega) (by decide) hs40
  have hpt41 : exactVal env M₀ t_192 = some (.int ((swizInvNat (a4 ^^^ 8256) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 ^^^ 8256); omega) (by decide) hs41
  have hcd40 := exactVal_branchCond ht25 hfw40 hpt40 htid
  have hcd41 := exactVal_branchCond ht25 hfw41 hpt41 htid
  have hp40 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 - 8192)) 8; have := swizInvNat_lt_512 (a4 - 8192); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs40)
  have hp41 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 ^^^ 8256)) 8; have := swizInvNat_lt_512 (a4 ^^^ 8256); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs41)
  have hH1 := hhalf 4 (Or.inr rfl) t_175 t_179 t_188 t_182 t_191 t_183 t_192 t_184 t_193 t_181 t_190 d2 d3
    hcd40 hcd41 hpt40 hpt41 hp40 hp41 (by decide) (by decide) (by rw [hd2]; push_cast; ring) (by rw [hd3]; push_cast; ring)
  exact exactVal_pack_b64 hH0 hH1 (by intro x y h; cases h.1)

set_option maxHeartbeats 600000 in
private theorem eval_w4_val {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : Nat}
    (cf : ConvFacts L M₀ sz i)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hgrid : InGrid L 256 cid t)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : summary.ExactDefsRun env M₀)
    (ht25 : exactVal env M₀ t_25 = some (.int 1))
    {b_f : Fin sz.B} {i_f : Fin (sz.seqlen_q b_f)} {h_f : Fin sz.H}
    {d0 d1 d2 d3 : Fin sz.D}
    (hb_eq : (b_f : ℤ) = (cid.y : ℤ))
    (hi_eq : (i_f : ℤ) = ((64 * cid.x + 32 + t / 8 : Nat) : ℤ))
    (hh_eq : (h_f : ℤ) = (cid.z : ℤ))
    (hd0 : (d0 : ℤ) = ((0 + (t % 8) * 8 : Nat) : ℤ))
    (hd1 : (d1 : ℤ) = ((0 + (t % 8) * 8 + 1 : Nat) : ℤ))
    (hd2 : (d2 : ℤ) = ((0 + (t % 8) * 8 + 2 : Nat) : ℤ))
    (hd3 : (d3 : ℤ) = ((0 + (t % 8) * 8 + 3 : Nat) : ℤ)) :
    let val (d : Fin sz.D) : Val 𝕜 :=
      .num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d : 𝕜) : ExtReal 𝕜)
    exactVal env M₀ w_4.value = some (.pair (.pair (val d0) (val d1)) (.pair (val d2) (val d3))) := by
  have ht_lt : t < 256 := hgrid.2.2.2
  have htid : env .tid = some (.int t) := by
    rw [hbase .tid rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
  have hiter0 : exactVal env M₀ (.var (.iter 0)) = some (.int 0) := by
    rw [exactVal_var, hbase (.iter 0) rfl]; simp [writeBaseEnv, envAt]
  have ht41_bound : t41Val t < 4096 :=
    of_decide_eq_true (List.all_eq_true.mp t41_lt t (List.mem_range.mpr ht_lt))
  have ht41 : exactVal env M₀ t_41 = some (.int (t41Val t : ℤ)) := eval_t41_exact htid ht_lt
  have hvars : ∀ v ∈ ([.tid] : List Var), ∃ w, env v = some (.int w) := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact ⟨t, htid⟩
  have hhalf : ∀ (add4 : Nat) (hadd : add4 = 0 ∨ add4 = 4)
      (aTerm b0 b1 b2 b3 b4 b5 pt0 pt1 pt2 pt3 pt4 pt5 ps0 ps1 ps2 ps3 ps4 ps5 : SymTerm)
      (dL dH : Fin sz.D),
      let a := t41Val t + 4096 + add4
      let s0 := swizInvNat (subU64Nat a 4096 % 2 ^ 32)
      let s1 := swizInvNat (a ^^^ 4160)
      let s2 := swizInvNat (subU64Nat a 8192 % 2 ^ 32)
      let s3 := swizInvNat (a ^^^ 8256)
      let s4 := swizInvNat (subU64Nat a 12288 % 2 ^ 32)
      let s5 := swizInvNat (a ^^^ 12352)
      let m0 := swizBranchHit a (subU64Nat a 4096 % 2 ^ 32) 4096 576
      let m1 := swizBranchHit a (a ^^^ 4160) 4160 448
      let m2 := swizBranchHit a (subU64Nat a 8192 % 2 ^ 32) 8192 576
      let m3 := swizBranchHit a (a ^^^ 8256) 8256 448
      let m4 := swizBranchHit a (subU64Nat a 12288 % 2 ^ 32) 12288 576
      let m5 := swizBranchHit a (a ^^^ 12352) 12352 448
      let mkP (ps : SymTerm) := SymTerm.app2 (.ibin .and { basic := .u, width := .w64 }) ps (.const 1)
      let nb0 := SymTerm.app1 .pnot b0
      let nb1 := SymTerm.app1 .pnot b1
      let nb2 := SymTerm.app1 .pnot b2
      let nb3 := SymTerm.app1 .pnot b3
      let nb4 := SymTerm.app1 .pnot b4
      let nb5 := SymTerm.app1 .pnot b5
      let eq (x y : SymTerm) := SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) x y
      let pand (x y : SymTerm) := SymTerm.app2 (.pbin .and) x y
      let por (x y : SymTerm) := SymTerm.app2 (.pbin .or) x y
      let c0 := SymTerm.app3 (.familyReadOf 0 275 0) pt0 (.var (.iter 0)) (.app2 .idxCons (mkP ps0) (.const 0))
      let c1 := SymTerm.app3 (.familyReadOf 0 277 0) pt1 (.var (.iter 0)) (.app2 .idxCons (mkP ps1) (.const 0))
      let c2 := SymTerm.app3 (.familyReadOf 0 279 0) pt2 (.var (.iter 0)) (.app2 .idxCons (mkP ps2) (.const 0))
      let c3 := SymTerm.app3 (.familyReadOf 0 281 0) pt3 (.var (.iter 0)) (.app2 .idxCons (mkP ps3) (.const 0))
      let c4 := SymTerm.app3 (.familyReadOf 0 283 0) pt4 (.var (.iter 0)) (.app2 .idxCons (mkP ps4) (.const 0))
      let c5 := SymTerm.app3 (.familyReadOf 0 285 0) pt5 (.var (.iter 0)) (.app2 .idxCons (mkP ps5) (.const 0))
      let s5T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b5 (por nb0 (eq pt0 pt5))) (por nb1 (eq pt1 pt5))) (por nb2 (eq pt2 pt5))) (por nb3 (eq pt3 pt5))) (por nb4 (eq pt4 pt5))) c5 (.app1 (.initShared .w32) aTerm)
      let s4T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b4 (por nb0 (eq pt0 pt4))) (por nb1 (eq pt1 pt4))) (por nb2 (eq pt2 pt4))) (por nb3 (eq pt3 pt4))) nb5) c4 s5T
      let s3T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b3 (por nb0 (eq pt0 pt3))) (por nb1 (eq pt1 pt3))) (por nb2 (eq pt2 pt3))) nb4) nb5) c3 s4T
      let s2T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b2 (por nb0 (eq pt0 pt2))) (por nb1 (eq pt1 pt2))) nb3) nb4) nb5) c2 s3T
      let s1T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b1 (por nb0 (eq pt0 pt1))) nb2) nb3) nb4) nb5) c1 s2T
      let s0T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b0 nb1) nb2) nb3) nb4) nb5) c0 s1T
      exactVal env M₀ b0 = some (.int (if m0 then 1 else 0)) →
      exactVal env M₀ b1 = some (.int (if m1 then 1 else 0)) →
      exactVal env M₀ b2 = some (.int (if m2 then 1 else 0)) →
      exactVal env M₀ b3 = some (.int (if m3 then 1 else 0)) →
      exactVal env M₀ b4 = some (.int (if m4 then 1 else 0)) →
      exactVal env M₀ b5 = some (.int (if m5 then 1 else 0)) →
      exactVal env M₀ pt0 = some (.int ((s0 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt1 = some (.int ((s1 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt2 = some (.int ((s2 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt3 = some (.int ((s3 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt4 = some (.int ((s4 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt5 = some (.int ((s5 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps0) = some (.int (((s0 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps1) = some (.int (((s1 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps2) = some (.int (((s2 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps3) = some (.int (((s3 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps4) = some (.int (((s4 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps5) = some (.int (((s5 >>> 8) &&& 1 : Nat) : ℤ)) →
      isPureIntExpr [.tid] (mkP ps0) = true →
      isPureIntExpr [.tid] (mkP ps1) = true →
      isPureIntExpr [.tid] (mkP ps2) = true →
      isPureIntExpr [.tid] (mkP ps3) = true →
      isPureIntExpr [.tid] (mkP ps4) = true →
      isPureIntExpr [.tid] (mkP ps5) = true →
      (dL : ℤ) = ((0 + (t % 8) * 8 + (if add4 == 0 then 0 else 2) : Nat) : ℤ) →
      (dH : ℤ) = ((0 + (t % 8) * 8 + (if add4 == 0 then 0 else 2) + 1 : Nat) : ℤ) →
      exactVal env M₀ s0T =
        some (.pair
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dL : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dH : 𝕜) : ExtReal 𝕜))) := by
    intro add4 hadd aTerm b0 b1 b2 b3 b4 b5 pt0 pt1 pt2 pt3 pt4 pt5 ps0 ps1 ps2 ps3 ps4 ps5 dL dH
    dsimp only
    intro hb0 hb1 hb2 hb3 hb4 hb5 hpt0 hpt1 hpt2 hpt3 hpt4 hpt5 hp0T hp1T hp2T hp3T hp4T hp5T
      hnp0 hnp1 hnp2 hnp3 hnp4 hnp5 hdL hdH
    have hchk : checkW47Half 0 0 add4 t = true := by
      have h1 := List.all_eq_true.mp w47_check_all 0 (List.mem_range.mpr (by decide))
      have h2 := List.all_eq_true.mp h1 0 (List.mem_range.mpr (by decide))
      have h3 := List.all_eq_true.mp h2 add4 (by rcases hadd with rfl | rfl <;> simp)
      exact List.all_eq_true.mp h3 t (List.mem_range.mpr ht_lt)
    unfold checkW47Half at hchk
    dsimp only at hchk
    have ha_eq : t41Val t + 0 * 8 + 4096 + 0 * 8192 + add4 = t41Val t + 4096 + add4 := by omega
    rw [ha_eq] at hchk
    set a := t41Val t + 4096 + add4
    set m0 := swizBranchHit a (subU64Nat a 4096 % 2 ^ 32) 4096 576
    set m1 := swizBranchHit a (a ^^^ 4160) 4160 448
    set m2 := swizBranchHit a (subU64Nat a 8192 % 2 ^ 32) 8192 576
    set m3 := swizBranchHit a (a ^^^ 8256) 8256 448
    set m4 := swizBranchHit a (subU64Nat a 12288 % 2 ^ 32) 12288 576
    set m5 := swizBranchHit a (a ^^^ 12352) 12352 448
    have hone :
        ((m0 && !m1 && !m2 && !m3 && !m4 && !m5) ||
         (!m0 && m1 && !m2 && !m3 && !m4 && !m5) ||
         (!m0 && !m1 && m2 && !m3 && !m4 && !m5) ||
         (!m0 && !m1 && !m2 && m3 && !m4 && !m5) ||
         (!m0 && !m1 && !m2 && !m3 && m4 && !m5) ||
         (!m0 && !m1 && !m2 && !m3 && !m4 && m5)) = true := by
      have hchk' := hchk
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hchk' ⊢
      rcases hchk' with (((((h | h) | h) | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h.1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h.1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h.1)))
      · exact Or.inl (Or.inl (Or.inr h.1))
      · exact Or.inl (Or.inr h.1)
      · exact Or.inr h.1
    rw [exactVal_selp6 hb0 hb1 hb2 hb3 hb4 hb5 hpt0 hpt1 hpt2 hpt3 hpt4 hpt5 hone]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hone
    rcases hone with (((((⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩ | ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩) |
        ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩) | ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩) |
        ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩) | ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt0 hiter0 hp0T hvars hnp0
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt1 hiter0 hp1T hvars hnp1
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt2 hiter0 hp2T hvars hnp2
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt3 hiter0 hp3T hvars hnp3
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt4 hiter0 hp4T hvars hnp4
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt5 hiter0 hp5T hvars hnp5
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
  have mk6 : ∀ (add4 : Nat) (aTerm : SymTerm),
      let a := t41Val t + 4096 + add4
      add4 ≤ 4 → exactVal env M₀ aTerm = some (.int (a : ℤ)) →
      (exactVal env M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) aTerm (.const 4096)) = some (.int (subU64Nat a 4096 : ℤ))) ∧
      (exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) aTerm (.const 4160)) = some (.int ((a ^^^ 4160 : Nat) : ℤ))) ∧
      (exactVal env M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) aTerm (.const 8192)) = some (.int (subU64Nat a 8192 : ℤ))) ∧
      (exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) aTerm (.const 8256)) = some (.int ((a ^^^ 8256 : Nat) : ℤ))) ∧
      (exactVal env M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) aTerm (.const 12288)) = some (.int (subU64Nat a 12288 : ℤ))) ∧
      (exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) aTerm (.const 12352)) = some (.int ((a ^^^ 12352 : Nat) : ℤ))) := by
    intro add4 aTerm; dsimp only; intro hle haT
    exact ⟨exactVal_sub_u64_const (by omega) (by decide) haT,
           exactVal_xor_u32_const (by omega) (by decide) haT,
           exactVal_sub_u64_const (by omega) (by decide) haT,
           exactVal_xor_u32_const (by omega) (by decide) haT,
           exactVal_sub_u64_const (by omega) (by decide) haT,
           exactVal_xor_u32_const (by omega) (by decide) haT⟩
  set a0 := t41Val t + 4096 + 0
  have ha0_lt : a0 < 2 ^ 20 := by omega
  have ha0 : exactVal env M₀ t_197 = some (.int (a0 : ℤ)) := by rw [t_197]; simpa [a0] using exactVal_add_b32_n (by omega) (by decide) ht41 (exactVal_const env M₀ 4096)
  obtain ⟨hx0_a0, hx1_a0, hx2_a0, hx3_a0, hx4_a0, hx5_a0⟩ := mk6 0 t_197 (by decide) ha0
  have hs0_a0 : exactVal env M₀ t_201 = some (.int (swizInvNat (subU64Nat a0 4096 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx0_a0
  have hfw0_a0 : exactVal env M₀ t_204 = some (.int (if swizBranchHit a0 (subU64Nat a0 4096 % 2 ^ 32) 4096 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_204 = some (.int (if swizFwdNat 4096 576 (swizInvNat (subU64Nat a0 4096 % 2 ^ 32)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 4096) (c4 := 576) (by decide) (by decide) ht25 hs0_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt0_a0 : exactVal env M₀ t_205 = some (.int ((swizInvNat (subU64Nat a0 4096 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a0 4096 % 2 ^ 32); omega) (by decide) hs0_a0
  have hcd0_a0 := exactVal_branchCond ht25 hfw0_a0 hpt0_a0 htid
  have hp0_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a0 4096 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a0 4096 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs0_a0)
  have hs1_a0 : exactVal env M₀ t_210 = some (.int (swizInvNat (a0 ^^^ 4160) : ℤ)) := exactVal_swizInv hx1_a0 ((Nat.xor_lt_two_pow ha0_lt (by decide : 4160 < 2 ^ 20)).trans (by decide))
  have hfw1_a0 : exactVal env M₀ t_213 = some (.int (if swizBranchHit a0 (a0 ^^^ 4160) 4160 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_213 = some (.int (if swizFwdNat 4160 448 (swizInvNat (a0 ^^^ 4160)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 4160) (c4 := 448) (by decide) (by decide) ht25 hs1_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt1_a0 : exactVal env M₀ t_214 = some (.int ((swizInvNat (a0 ^^^ 4160) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 ^^^ 4160); omega) (by decide) hs1_a0
  have hcd1_a0 := exactVal_branchCond ht25 hfw1_a0 hpt1_a0 htid
  have hp1_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 ^^^ 4160)) 8; have := swizInvNat_lt_512 (a0 ^^^ 4160); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs1_a0)
  have hs2_a0 : exactVal env M₀ t_220 = some (.int (swizInvNat (subU64Nat a0 8192 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx2_a0
  have hfw2_a0 : exactVal env M₀ t_223 = some (.int (if swizBranchHit a0 (subU64Nat a0 8192 % 2 ^ 32) 8192 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_223 = some (.int (if swizFwdNat 8192 576 (swizInvNat (subU64Nat a0 8192 % 2 ^ 32)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8192) (c4 := 576) (by decide) (by decide) ht25 hs2_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt2_a0 : exactVal env M₀ t_224 = some (.int ((swizInvNat (subU64Nat a0 8192 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a0 8192 % 2 ^ 32); omega) (by decide) hs2_a0
  have hcd2_a0 := exactVal_branchCond ht25 hfw2_a0 hpt2_a0 htid
  have hp2_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a0 8192 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a0 8192 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs2_a0)
  have hs3_a0 : exactVal env M₀ t_230 = some (.int (swizInvNat (a0 ^^^ 8256) : ℤ)) := exactVal_swizInv hx3_a0 ((Nat.xor_lt_two_pow ha0_lt (by decide : 8256 < 2 ^ 20)).trans (by decide))
  have hfw3_a0 : exactVal env M₀ t_233 = some (.int (if swizBranchHit a0 (a0 ^^^ 8256) 8256 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_233 = some (.int (if swizFwdNat 8256 448 (swizInvNat (a0 ^^^ 8256)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8256) (c4 := 448) (by decide) (by decide) ht25 hs3_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt3_a0 : exactVal env M₀ t_234 = some (.int ((swizInvNat (a0 ^^^ 8256) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 ^^^ 8256); omega) (by decide) hs3_a0
  have hcd3_a0 := exactVal_branchCond ht25 hfw3_a0 hpt3_a0 htid
  have hp3_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 ^^^ 8256)) 8; have := swizInvNat_lt_512 (a0 ^^^ 8256); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs3_a0)
  have hs4_a0 : exactVal env M₀ t_240 = some (.int (swizInvNat (subU64Nat a0 12288 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx4_a0
  have hfw4_a0 : exactVal env M₀ t_243 = some (.int (if swizBranchHit a0 (subU64Nat a0 12288 % 2 ^ 32) 12288 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_243 = some (.int (if swizFwdNat 12288 576 (swizInvNat (subU64Nat a0 12288 % 2 ^ 32)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 12288) (c4 := 576) (by decide) (by decide) ht25 hs4_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt4_a0 : exactVal env M₀ t_244 = some (.int ((swizInvNat (subU64Nat a0 12288 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a0 12288 % 2 ^ 32); omega) (by decide) hs4_a0
  have hcd4_a0 := exactVal_branchCond ht25 hfw4_a0 hpt4_a0 htid
  have hp4_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a0 12288 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a0 12288 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs4_a0)
  have hs5_a0 : exactVal env M₀ t_250 = some (.int (swizInvNat (a0 ^^^ 12352) : ℤ)) := exactVal_swizInv hx5_a0 ((Nat.xor_lt_two_pow ha0_lt (by decide : 12352 < 2 ^ 20)).trans (by decide))
  have hfw5_a0 : exactVal env M₀ t_253 = some (.int (if swizBranchHit a0 (a0 ^^^ 12352) 12352 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_253 = some (.int (if swizFwdNat 12352 448 (swizInvNat (a0 ^^^ 12352)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 12352) (c4 := 448) (by decide) (by decide) ht25 hs5_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt5_a0 : exactVal env M₀ t_254 = some (.int ((swizInvNat (a0 ^^^ 12352) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 ^^^ 12352); omega) (by decide) hs5_a0
  have hcd5_a0 := exactVal_branchCond ht25 hfw5_a0 hpt5_a0 htid
  have hp5_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 ^^^ 12352)) 8; have := swizInvNat_lt_512 (a0 ^^^ 12352); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs5_a0)
  have hH_a0 := hhalf 0 (Or.inl rfl) t_197 t_206 t_215 t_225 t_235 t_245 t_255 t_205 t_214 t_224 t_234 t_244 t_254 t_203 t_212 t_222 t_232 t_242 t_252 d0 d1
    hcd0_a0 hcd1_a0 hcd2_a0 hcd3_a0 hcd4_a0 hcd5_a0 hpt0_a0 hpt1_a0 hpt2_a0 hpt3_a0 hpt4_a0 hpt5_a0 hp0_a0 hp1_a0 hp2_a0 hp3_a0 hp4_a0 hp5_a0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, add_zero]; omega) (by simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, add_zero]; omega)
  set a4 := t41Val t + 4096 + 4
  have ha4_lt : a4 < 2 ^ 20 := by omega
  have ha4 : exactVal env M₀ t_258 = some (.int (a4 : ℤ)) := by rw [t_258]; simpa [a4, a0] using exactVal_add_u32_4 (by omega) ha0
  obtain ⟨hx0_a4, hx1_a4, hx2_a4, hx3_a4, hx4_a4, hx5_a4⟩ := mk6 4 t_258 (by decide) ha4
  have hs0_a4 : exactVal env M₀ t_262 = some (.int (swizInvNat (subU64Nat a4 4096 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx0_a4
  have hfw0_a4 : exactVal env M₀ t_265 = some (.int (if swizBranchHit a4 (subU64Nat a4 4096 % 2 ^ 32) 4096 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_265 = some (.int (if swizFwdNat 4096 576 (swizInvNat (subU64Nat a4 4096 % 2 ^ 32)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 4096) (c4 := 576) (by decide) (by decide) ht25 hs0_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt0_a4 : exactVal env M₀ t_266 = some (.int ((swizInvNat (subU64Nat a4 4096 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a4 4096 % 2 ^ 32); omega) (by decide) hs0_a4
  have hcd0_a4 := exactVal_branchCond ht25 hfw0_a4 hpt0_a4 htid
  have hp0_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a4 4096 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a4 4096 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs0_a4)
  have hs1_a4 : exactVal env M₀ t_271 = some (.int (swizInvNat (a4 ^^^ 4160) : ℤ)) := exactVal_swizInv hx1_a4 ((Nat.xor_lt_two_pow ha4_lt (by decide : 4160 < 2 ^ 20)).trans (by decide))
  have hfw1_a4 : exactVal env M₀ t_274 = some (.int (if swizBranchHit a4 (a4 ^^^ 4160) 4160 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_274 = some (.int (if swizFwdNat 4160 448 (swizInvNat (a4 ^^^ 4160)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 4160) (c4 := 448) (by decide) (by decide) ht25 hs1_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt1_a4 : exactVal env M₀ t_275 = some (.int ((swizInvNat (a4 ^^^ 4160) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 ^^^ 4160); omega) (by decide) hs1_a4
  have hcd1_a4 := exactVal_branchCond ht25 hfw1_a4 hpt1_a4 htid
  have hp1_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 ^^^ 4160)) 8; have := swizInvNat_lt_512 (a4 ^^^ 4160); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs1_a4)
  have hs2_a4 : exactVal env M₀ t_281 = some (.int (swizInvNat (subU64Nat a4 8192 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx2_a4
  have hfw2_a4 : exactVal env M₀ t_284 = some (.int (if swizBranchHit a4 (subU64Nat a4 8192 % 2 ^ 32) 8192 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_284 = some (.int (if swizFwdNat 8192 576 (swizInvNat (subU64Nat a4 8192 % 2 ^ 32)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8192) (c4 := 576) (by decide) (by decide) ht25 hs2_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt2_a4 : exactVal env M₀ t_285 = some (.int ((swizInvNat (subU64Nat a4 8192 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a4 8192 % 2 ^ 32); omega) (by decide) hs2_a4
  have hcd2_a4 := exactVal_branchCond ht25 hfw2_a4 hpt2_a4 htid
  have hp2_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a4 8192 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a4 8192 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs2_a4)
  have hs3_a4 : exactVal env M₀ t_291 = some (.int (swizInvNat (a4 ^^^ 8256) : ℤ)) := exactVal_swizInv hx3_a4 ((Nat.xor_lt_two_pow ha4_lt (by decide : 8256 < 2 ^ 20)).trans (by decide))
  have hfw3_a4 : exactVal env M₀ t_294 = some (.int (if swizBranchHit a4 (a4 ^^^ 8256) 8256 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_294 = some (.int (if swizFwdNat 8256 448 (swizInvNat (a4 ^^^ 8256)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8256) (c4 := 448) (by decide) (by decide) ht25 hs3_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt3_a4 : exactVal env M₀ t_295 = some (.int ((swizInvNat (a4 ^^^ 8256) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 ^^^ 8256); omega) (by decide) hs3_a4
  have hcd3_a4 := exactVal_branchCond ht25 hfw3_a4 hpt3_a4 htid
  have hp3_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 ^^^ 8256)) 8; have := swizInvNat_lt_512 (a4 ^^^ 8256); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs3_a4)
  have hs4_a4 : exactVal env M₀ t_301 = some (.int (swizInvNat (subU64Nat a4 12288 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx4_a4
  have hfw4_a4 : exactVal env M₀ t_304 = some (.int (if swizBranchHit a4 (subU64Nat a4 12288 % 2 ^ 32) 12288 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_304 = some (.int (if swizFwdNat 12288 576 (swizInvNat (subU64Nat a4 12288 % 2 ^ 32)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 12288) (c4 := 576) (by decide) (by decide) ht25 hs4_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt4_a4 : exactVal env M₀ t_305 = some (.int ((swizInvNat (subU64Nat a4 12288 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a4 12288 % 2 ^ 32); omega) (by decide) hs4_a4
  have hcd4_a4 := exactVal_branchCond ht25 hfw4_a4 hpt4_a4 htid
  have hp4_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a4 12288 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a4 12288 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs4_a4)
  have hs5_a4 : exactVal env M₀ t_311 = some (.int (swizInvNat (a4 ^^^ 12352) : ℤ)) := exactVal_swizInv hx5_a4 ((Nat.xor_lt_two_pow ha4_lt (by decide : 12352 < 2 ^ 20)).trans (by decide))
  have hfw5_a4 : exactVal env M₀ t_314 = some (.int (if swizBranchHit a4 (a4 ^^^ 12352) 12352 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_314 = some (.int (if swizFwdNat 12352 448 (swizInvNat (a4 ^^^ 12352)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 12352) (c4 := 448) (by decide) (by decide) ht25 hs5_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt5_a4 : exactVal env M₀ t_315 = some (.int ((swizInvNat (a4 ^^^ 12352) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 ^^^ 12352); omega) (by decide) hs5_a4
  have hcd5_a4 := exactVal_branchCond ht25 hfw5_a4 hpt5_a4 htid
  have hp5_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 ^^^ 12352)) 8; have := swizInvNat_lt_512 (a4 ^^^ 12352); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs5_a4)
  have hH_a4 := hhalf 4 (Or.inr rfl) t_258 t_267 t_276 t_286 t_296 t_306 t_316 t_266 t_275 t_285 t_295 t_305 t_315 t_264 t_273 t_283 t_293 t_303 t_313 d2 d3
    hcd0_a4 hcd1_a4 hcd2_a4 hcd3_a4 hcd4_a4 hcd5_a4 hpt0_a4 hpt1_a4 hpt2_a4 hpt3_a4 hpt4_a4 hpt5_a4 hp0_a4 hp1_a4 hp2_a4 hp3_a4 hp4_a4 hp5_a4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, add_zero]; omega) (by simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, add_zero]; omega)
  exact exactVal_pack_b64 hH_a0 hH_a4 (by intro x y h; cases h.1)

set_option maxHeartbeats 600000 in
private theorem eval_w5_val {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : Nat}
    (cf : ConvFacts L M₀ sz i)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hgrid : InGrid L 256 cid t)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : summary.ExactDefsRun env M₀)
    (ht25 : exactVal env M₀ t_25 = some (.int 1))
    {b_f : Fin sz.B} {i_f : Fin (sz.seqlen_q b_f)} {h_f : Fin sz.H}
    {d0 d1 d2 d3 : Fin sz.D}
    (hb_eq : (b_f : ℤ) = (cid.y : ℤ))
    (hi_eq : (i_f : ℤ) = ((64 * cid.x + 32 + t / 8 : Nat) : ℤ))
    (hh_eq : (h_f : ℤ) = (cid.z : ℤ))
    (hd0 : (d0 : ℤ) = ((4 + (t % 8) * 8 : Nat) : ℤ))
    (hd1 : (d1 : ℤ) = ((4 + (t % 8) * 8 + 1 : Nat) : ℤ))
    (hd2 : (d2 : ℤ) = ((4 + (t % 8) * 8 + 2 : Nat) : ℤ))
    (hd3 : (d3 : ℤ) = ((4 + (t % 8) * 8 + 3 : Nat) : ℤ)) :
    let val (d : Fin sz.D) : Val 𝕜 :=
      .num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d : 𝕜) : ExtReal 𝕜)
    exactVal env M₀ w_5.value = some (.pair (.pair (val d0) (val d1)) (.pair (val d2) (val d3))) := by
  have ht_lt : t < 256 := hgrid.2.2.2
  have htid : env .tid = some (.int t) := by
    rw [hbase .tid rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
  have hiter0 : exactVal env M₀ (.var (.iter 0)) = some (.int 0) := by
    rw [exactVal_var, hbase (.iter 0) rfl]; simp [writeBaseEnv, envAt]
  have ht41_bound : t41Val t < 4096 :=
    of_decide_eq_true (List.all_eq_true.mp t41_lt t (List.mem_range.mpr ht_lt))
  have ht41 : exactVal env M₀ t_41 = some (.int (t41Val t : ℤ)) := eval_t41_exact htid ht_lt
  have hvars : ∀ v ∈ ([.tid] : List Var), ∃ w, env v = some (.int w) := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact ⟨t, htid⟩
  have hhalf : ∀ (add4 : Nat) (hadd : add4 = 0 ∨ add4 = 4)
      (aTerm b0 b1 b2 b3 b4 b5 pt0 pt1 pt2 pt3 pt4 pt5 ps0 ps1 ps2 ps3 ps4 ps5 : SymTerm)
      (dL dH : Fin sz.D),
      let a := t41Val t + 4104 + add4
      let s0 := swizInvNat (subU64Nat a 4096 % 2 ^ 32)
      let s1 := swizInvNat (a ^^^ 4160)
      let s2 := swizInvNat (subU64Nat a 8192 % 2 ^ 32)
      let s3 := swizInvNat (a ^^^ 8256)
      let s4 := swizInvNat (subU64Nat a 12288 % 2 ^ 32)
      let s5 := swizInvNat (a ^^^ 12352)
      let m0 := swizBranchHit a (subU64Nat a 4096 % 2 ^ 32) 4096 576
      let m1 := swizBranchHit a (a ^^^ 4160) 4160 448
      let m2 := swizBranchHit a (subU64Nat a 8192 % 2 ^ 32) 8192 576
      let m3 := swizBranchHit a (a ^^^ 8256) 8256 448
      let m4 := swizBranchHit a (subU64Nat a 12288 % 2 ^ 32) 12288 576
      let m5 := swizBranchHit a (a ^^^ 12352) 12352 448
      let mkP (ps : SymTerm) := SymTerm.app2 (.ibin .and { basic := .u, width := .w64 }) ps (.const 1)
      let nb0 := SymTerm.app1 .pnot b0
      let nb1 := SymTerm.app1 .pnot b1
      let nb2 := SymTerm.app1 .pnot b2
      let nb3 := SymTerm.app1 .pnot b3
      let nb4 := SymTerm.app1 .pnot b4
      let nb5 := SymTerm.app1 .pnot b5
      let eq (x y : SymTerm) := SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) x y
      let pand (x y : SymTerm) := SymTerm.app2 (.pbin .and) x y
      let por (x y : SymTerm) := SymTerm.app2 (.pbin .or) x y
      let c0 := SymTerm.app3 (.familyReadOf 0 275 0) pt0 (.var (.iter 0)) (.app2 .idxCons (mkP ps0) (.const 0))
      let c1 := SymTerm.app3 (.familyReadOf 0 277 0) pt1 (.var (.iter 0)) (.app2 .idxCons (mkP ps1) (.const 0))
      let c2 := SymTerm.app3 (.familyReadOf 0 279 0) pt2 (.var (.iter 0)) (.app2 .idxCons (mkP ps2) (.const 0))
      let c3 := SymTerm.app3 (.familyReadOf 0 281 0) pt3 (.var (.iter 0)) (.app2 .idxCons (mkP ps3) (.const 0))
      let c4 := SymTerm.app3 (.familyReadOf 0 283 0) pt4 (.var (.iter 0)) (.app2 .idxCons (mkP ps4) (.const 0))
      let c5 := SymTerm.app3 (.familyReadOf 0 285 0) pt5 (.var (.iter 0)) (.app2 .idxCons (mkP ps5) (.const 0))
      let s5T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b5 (por nb0 (eq pt0 pt5))) (por nb1 (eq pt1 pt5))) (por nb2 (eq pt2 pt5))) (por nb3 (eq pt3 pt5))) (por nb4 (eq pt4 pt5))) c5 (.app1 (.initShared .w32) aTerm)
      let s4T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b4 (por nb0 (eq pt0 pt4))) (por nb1 (eq pt1 pt4))) (por nb2 (eq pt2 pt4))) (por nb3 (eq pt3 pt4))) nb5) c4 s5T
      let s3T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b3 (por nb0 (eq pt0 pt3))) (por nb1 (eq pt1 pt3))) (por nb2 (eq pt2 pt3))) nb4) nb5) c3 s4T
      let s2T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b2 (por nb0 (eq pt0 pt2))) (por nb1 (eq pt1 pt2))) nb3) nb4) nb5) c2 s3T
      let s1T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b1 (por nb0 (eq pt0 pt1))) nb2) nb3) nb4) nb5) c1 s2T
      let s0T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b0 nb1) nb2) nb3) nb4) nb5) c0 s1T
      exactVal env M₀ b0 = some (.int (if m0 then 1 else 0)) →
      exactVal env M₀ b1 = some (.int (if m1 then 1 else 0)) →
      exactVal env M₀ b2 = some (.int (if m2 then 1 else 0)) →
      exactVal env M₀ b3 = some (.int (if m3 then 1 else 0)) →
      exactVal env M₀ b4 = some (.int (if m4 then 1 else 0)) →
      exactVal env M₀ b5 = some (.int (if m5 then 1 else 0)) →
      exactVal env M₀ pt0 = some (.int ((s0 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt1 = some (.int ((s1 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt2 = some (.int ((s2 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt3 = some (.int ((s3 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt4 = some (.int ((s4 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt5 = some (.int ((s5 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps0) = some (.int (((s0 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps1) = some (.int (((s1 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps2) = some (.int (((s2 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps3) = some (.int (((s3 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps4) = some (.int (((s4 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps5) = some (.int (((s5 >>> 8) &&& 1 : Nat) : ℤ)) →
      isPureIntExpr [.tid] (mkP ps0) = true →
      isPureIntExpr [.tid] (mkP ps1) = true →
      isPureIntExpr [.tid] (mkP ps2) = true →
      isPureIntExpr [.tid] (mkP ps3) = true →
      isPureIntExpr [.tid] (mkP ps4) = true →
      isPureIntExpr [.tid] (mkP ps5) = true →
      (dL : ℤ) = ((4 + (t % 8) * 8 + (if add4 == 0 then 0 else 2) : Nat) : ℤ) →
      (dH : ℤ) = ((4 + (t % 8) * 8 + (if add4 == 0 then 0 else 2) + 1 : Nat) : ℤ) →
      exactVal env M₀ s0T =
        some (.pair
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dL : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dH : 𝕜) : ExtReal 𝕜))) := by
    intro add4 hadd aTerm b0 b1 b2 b3 b4 b5 pt0 pt1 pt2 pt3 pt4 pt5 ps0 ps1 ps2 ps3 ps4 ps5 dL dH
    dsimp only
    intro hb0 hb1 hb2 hb3 hb4 hb5 hpt0 hpt1 hpt2 hpt3 hpt4 hpt5 hp0T hp1T hp2T hp3T hp4T hp5T
      hnp0 hnp1 hnp2 hnp3 hnp4 hnp5 hdL hdH
    have hchk : checkW47Half 1 0 add4 t = true := by
      have h1 := List.all_eq_true.mp w47_check_all 1 (List.mem_range.mpr (by decide))
      have h2 := List.all_eq_true.mp h1 0 (List.mem_range.mpr (by decide))
      have h3 := List.all_eq_true.mp h2 add4 (by rcases hadd with rfl | rfl <;> simp)
      exact List.all_eq_true.mp h3 t (List.mem_range.mpr ht_lt)
    unfold checkW47Half at hchk
    dsimp only at hchk
    have ha_eq : t41Val t + 1 * 8 + 4096 + 0 * 8192 + add4 = t41Val t + 4104 + add4 := by omega
    rw [ha_eq] at hchk
    set a := t41Val t + 4104 + add4
    set m0 := swizBranchHit a (subU64Nat a 4096 % 2 ^ 32) 4096 576
    set m1 := swizBranchHit a (a ^^^ 4160) 4160 448
    set m2 := swizBranchHit a (subU64Nat a 8192 % 2 ^ 32) 8192 576
    set m3 := swizBranchHit a (a ^^^ 8256) 8256 448
    set m4 := swizBranchHit a (subU64Nat a 12288 % 2 ^ 32) 12288 576
    set m5 := swizBranchHit a (a ^^^ 12352) 12352 448
    have hone :
        ((m0 && !m1 && !m2 && !m3 && !m4 && !m5) ||
         (!m0 && m1 && !m2 && !m3 && !m4 && !m5) ||
         (!m0 && !m1 && m2 && !m3 && !m4 && !m5) ||
         (!m0 && !m1 && !m2 && m3 && !m4 && !m5) ||
         (!m0 && !m1 && !m2 && !m3 && m4 && !m5) ||
         (!m0 && !m1 && !m2 && !m3 && !m4 && m5)) = true := by
      have hchk' := hchk
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hchk' ⊢
      rcases hchk' with (((((h | h) | h) | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h.1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h.1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h.1)))
      · exact Or.inl (Or.inl (Or.inr h.1))
      · exact Or.inl (Or.inr h.1)
      · exact Or.inr h.1
    rw [exactVal_selp6 hb0 hb1 hb2 hb3 hb4 hb5 hpt0 hpt1 hpt2 hpt3 hpt4 hpt5 hone]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hone
    rcases hone with (((((⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩ | ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩) |
        ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩) | ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩) |
        ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩) | ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt0 hiter0 hp0T hvars hnp0
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt1 hiter0 hp1T hvars hnp1
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt2 hiter0 hp2T hvars hnp2
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt3 hiter0 hp3T hvars hnp3
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt4 hiter0 hp4T hvars hnp4
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt5 hiter0 hp5T hvars hnp5
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
  have mk6 : ∀ (add4 : Nat) (aTerm : SymTerm),
      let a := t41Val t + 4104 + add4
      add4 ≤ 4 → exactVal env M₀ aTerm = some (.int (a : ℤ)) →
      (exactVal env M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) aTerm (.const 4096)) = some (.int (subU64Nat a 4096 : ℤ))) ∧
      (exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) aTerm (.const 4160)) = some (.int ((a ^^^ 4160 : Nat) : ℤ))) ∧
      (exactVal env M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) aTerm (.const 8192)) = some (.int (subU64Nat a 8192 : ℤ))) ∧
      (exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) aTerm (.const 8256)) = some (.int ((a ^^^ 8256 : Nat) : ℤ))) ∧
      (exactVal env M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) aTerm (.const 12288)) = some (.int (subU64Nat a 12288 : ℤ))) ∧
      (exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) aTerm (.const 12352)) = some (.int ((a ^^^ 12352 : Nat) : ℤ))) := by
    intro add4 aTerm; dsimp only; intro hle haT
    exact ⟨exactVal_sub_u64_const (by omega) (by decide) haT,
           exactVal_xor_u32_const (by omega) (by decide) haT,
           exactVal_sub_u64_const (by omega) (by decide) haT,
           exactVal_xor_u32_const (by omega) (by decide) haT,
           exactVal_sub_u64_const (by omega) (by decide) haT,
           exactVal_xor_u32_const (by omega) (by decide) haT⟩
  set a0 := t41Val t + 4104 + 0
  have ha0_lt : a0 < 2 ^ 20 := by omega
  have ha0 : exactVal env M₀ t_319 = some (.int (a0 : ℤ)) := by rw [t_319]; simpa [a0] using exactVal_add_b32_n (by omega) (by decide) ht41 (exactVal_const env M₀ 4104)
  obtain ⟨hx0_a0, hx1_a0, hx2_a0, hx3_a0, hx4_a0, hx5_a0⟩ := mk6 0 t_319 (by decide) ha0
  have hs0_a0 : exactVal env M₀ t_323 = some (.int (swizInvNat (subU64Nat a0 4096 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx0_a0
  have hfw0_a0 : exactVal env M₀ t_326 = some (.int (if swizBranchHit a0 (subU64Nat a0 4096 % 2 ^ 32) 4096 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_326 = some (.int (if swizFwdNat 4096 576 (swizInvNat (subU64Nat a0 4096 % 2 ^ 32)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 4096) (c4 := 576) (by decide) (by decide) ht25 hs0_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt0_a0 : exactVal env M₀ t_327 = some (.int ((swizInvNat (subU64Nat a0 4096 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a0 4096 % 2 ^ 32); omega) (by decide) hs0_a0
  have hcd0_a0 := exactVal_branchCond ht25 hfw0_a0 hpt0_a0 htid
  have hp0_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a0 4096 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a0 4096 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs0_a0)
  have hs1_a0 : exactVal env M₀ t_332 = some (.int (swizInvNat (a0 ^^^ 4160) : ℤ)) := exactVal_swizInv hx1_a0 ((Nat.xor_lt_two_pow ha0_lt (by decide : 4160 < 2 ^ 20)).trans (by decide))
  have hfw1_a0 : exactVal env M₀ t_335 = some (.int (if swizBranchHit a0 (a0 ^^^ 4160) 4160 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_335 = some (.int (if swizFwdNat 4160 448 (swizInvNat (a0 ^^^ 4160)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 4160) (c4 := 448) (by decide) (by decide) ht25 hs1_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt1_a0 : exactVal env M₀ t_336 = some (.int ((swizInvNat (a0 ^^^ 4160) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 ^^^ 4160); omega) (by decide) hs1_a0
  have hcd1_a0 := exactVal_branchCond ht25 hfw1_a0 hpt1_a0 htid
  have hp1_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 ^^^ 4160)) 8; have := swizInvNat_lt_512 (a0 ^^^ 4160); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs1_a0)
  have hs2_a0 : exactVal env M₀ t_342 = some (.int (swizInvNat (subU64Nat a0 8192 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx2_a0
  have hfw2_a0 : exactVal env M₀ t_345 = some (.int (if swizBranchHit a0 (subU64Nat a0 8192 % 2 ^ 32) 8192 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_345 = some (.int (if swizFwdNat 8192 576 (swizInvNat (subU64Nat a0 8192 % 2 ^ 32)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8192) (c4 := 576) (by decide) (by decide) ht25 hs2_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt2_a0 : exactVal env M₀ t_346 = some (.int ((swizInvNat (subU64Nat a0 8192 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a0 8192 % 2 ^ 32); omega) (by decide) hs2_a0
  have hcd2_a0 := exactVal_branchCond ht25 hfw2_a0 hpt2_a0 htid
  have hp2_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a0 8192 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a0 8192 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs2_a0)
  have hs3_a0 : exactVal env M₀ t_352 = some (.int (swizInvNat (a0 ^^^ 8256) : ℤ)) := exactVal_swizInv hx3_a0 ((Nat.xor_lt_two_pow ha0_lt (by decide : 8256 < 2 ^ 20)).trans (by decide))
  have hfw3_a0 : exactVal env M₀ t_355 = some (.int (if swizBranchHit a0 (a0 ^^^ 8256) 8256 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_355 = some (.int (if swizFwdNat 8256 448 (swizInvNat (a0 ^^^ 8256)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8256) (c4 := 448) (by decide) (by decide) ht25 hs3_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt3_a0 : exactVal env M₀ t_356 = some (.int ((swizInvNat (a0 ^^^ 8256) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 ^^^ 8256); omega) (by decide) hs3_a0
  have hcd3_a0 := exactVal_branchCond ht25 hfw3_a0 hpt3_a0 htid
  have hp3_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 ^^^ 8256)) 8; have := swizInvNat_lt_512 (a0 ^^^ 8256); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs3_a0)
  have hs4_a0 : exactVal env M₀ t_362 = some (.int (swizInvNat (subU64Nat a0 12288 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx4_a0
  have hfw4_a0 : exactVal env M₀ t_365 = some (.int (if swizBranchHit a0 (subU64Nat a0 12288 % 2 ^ 32) 12288 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_365 = some (.int (if swizFwdNat 12288 576 (swizInvNat (subU64Nat a0 12288 % 2 ^ 32)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 12288) (c4 := 576) (by decide) (by decide) ht25 hs4_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt4_a0 : exactVal env M₀ t_366 = some (.int ((swizInvNat (subU64Nat a0 12288 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a0 12288 % 2 ^ 32); omega) (by decide) hs4_a0
  have hcd4_a0 := exactVal_branchCond ht25 hfw4_a0 hpt4_a0 htid
  have hp4_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a0 12288 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a0 12288 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs4_a0)
  have hs5_a0 : exactVal env M₀ t_372 = some (.int (swizInvNat (a0 ^^^ 12352) : ℤ)) := exactVal_swizInv hx5_a0 ((Nat.xor_lt_two_pow ha0_lt (by decide : 12352 < 2 ^ 20)).trans (by decide))
  have hfw5_a0 : exactVal env M₀ t_375 = some (.int (if swizBranchHit a0 (a0 ^^^ 12352) 12352 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_375 = some (.int (if swizFwdNat 12352 448 (swizInvNat (a0 ^^^ 12352)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 12352) (c4 := 448) (by decide) (by decide) ht25 hs5_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt5_a0 : exactVal env M₀ t_376 = some (.int ((swizInvNat (a0 ^^^ 12352) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 ^^^ 12352); omega) (by decide) hs5_a0
  have hcd5_a0 := exactVal_branchCond ht25 hfw5_a0 hpt5_a0 htid
  have hp5_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 ^^^ 12352)) 8; have := swizInvNat_lt_512 (a0 ^^^ 12352); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs5_a0)
  have hH_a0 := hhalf 0 (Or.inl rfl) t_319 t_328 t_337 t_347 t_357 t_367 t_377 t_327 t_336 t_346 t_356 t_366 t_376 t_325 t_334 t_344 t_354 t_364 t_374 d0 d1
    hcd0_a0 hcd1_a0 hcd2_a0 hcd3_a0 hcd4_a0 hcd5_a0 hpt0_a0 hpt1_a0 hpt2_a0 hpt3_a0 hpt4_a0 hpt5_a0 hp0_a0 hp1_a0 hp2_a0 hp3_a0 hp4_a0 hp5_a0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, add_zero]; omega) (by simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, add_zero]; omega)
  set a4 := t41Val t + 4104 + 4
  have ha4_lt : a4 < 2 ^ 20 := by omega
  have ha4 : exactVal env M₀ t_380 = some (.int (a4 : ℤ)) := by rw [t_380]; simpa [a4, a0] using exactVal_add_u32_4 (by omega) ha0
  obtain ⟨hx0_a4, hx1_a4, hx2_a4, hx3_a4, hx4_a4, hx5_a4⟩ := mk6 4 t_380 (by decide) ha4
  have hs0_a4 : exactVal env M₀ t_384 = some (.int (swizInvNat (subU64Nat a4 4096 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx0_a4
  have hfw0_a4 : exactVal env M₀ t_387 = some (.int (if swizBranchHit a4 (subU64Nat a4 4096 % 2 ^ 32) 4096 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_387 = some (.int (if swizFwdNat 4096 576 (swizInvNat (subU64Nat a4 4096 % 2 ^ 32)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 4096) (c4 := 576) (by decide) (by decide) ht25 hs0_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt0_a4 : exactVal env M₀ t_388 = some (.int ((swizInvNat (subU64Nat a4 4096 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a4 4096 % 2 ^ 32); omega) (by decide) hs0_a4
  have hcd0_a4 := exactVal_branchCond ht25 hfw0_a4 hpt0_a4 htid
  have hp0_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a4 4096 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a4 4096 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs0_a4)
  have hs1_a4 : exactVal env M₀ t_393 = some (.int (swizInvNat (a4 ^^^ 4160) : ℤ)) := exactVal_swizInv hx1_a4 ((Nat.xor_lt_two_pow ha4_lt (by decide : 4160 < 2 ^ 20)).trans (by decide))
  have hfw1_a4 : exactVal env M₀ t_396 = some (.int (if swizBranchHit a4 (a4 ^^^ 4160) 4160 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_396 = some (.int (if swizFwdNat 4160 448 (swizInvNat (a4 ^^^ 4160)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 4160) (c4 := 448) (by decide) (by decide) ht25 hs1_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt1_a4 : exactVal env M₀ t_397 = some (.int ((swizInvNat (a4 ^^^ 4160) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 ^^^ 4160); omega) (by decide) hs1_a4
  have hcd1_a4 := exactVal_branchCond ht25 hfw1_a4 hpt1_a4 htid
  have hp1_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 ^^^ 4160)) 8; have := swizInvNat_lt_512 (a4 ^^^ 4160); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs1_a4)
  have hs2_a4 : exactVal env M₀ t_403 = some (.int (swizInvNat (subU64Nat a4 8192 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx2_a4
  have hfw2_a4 : exactVal env M₀ t_406 = some (.int (if swizBranchHit a4 (subU64Nat a4 8192 % 2 ^ 32) 8192 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_406 = some (.int (if swizFwdNat 8192 576 (swizInvNat (subU64Nat a4 8192 % 2 ^ 32)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8192) (c4 := 576) (by decide) (by decide) ht25 hs2_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt2_a4 : exactVal env M₀ t_407 = some (.int ((swizInvNat (subU64Nat a4 8192 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a4 8192 % 2 ^ 32); omega) (by decide) hs2_a4
  have hcd2_a4 := exactVal_branchCond ht25 hfw2_a4 hpt2_a4 htid
  have hp2_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a4 8192 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a4 8192 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs2_a4)
  have hs3_a4 : exactVal env M₀ t_413 = some (.int (swizInvNat (a4 ^^^ 8256) : ℤ)) := exactVal_swizInv hx3_a4 ((Nat.xor_lt_two_pow ha4_lt (by decide : 8256 < 2 ^ 20)).trans (by decide))
  have hfw3_a4 : exactVal env M₀ t_416 = some (.int (if swizBranchHit a4 (a4 ^^^ 8256) 8256 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_416 = some (.int (if swizFwdNat 8256 448 (swizInvNat (a4 ^^^ 8256)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8256) (c4 := 448) (by decide) (by decide) ht25 hs3_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt3_a4 : exactVal env M₀ t_417 = some (.int ((swizInvNat (a4 ^^^ 8256) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 ^^^ 8256); omega) (by decide) hs3_a4
  have hcd3_a4 := exactVal_branchCond ht25 hfw3_a4 hpt3_a4 htid
  have hp3_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 ^^^ 8256)) 8; have := swizInvNat_lt_512 (a4 ^^^ 8256); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs3_a4)
  have hs4_a4 : exactVal env M₀ t_423 = some (.int (swizInvNat (subU64Nat a4 12288 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx4_a4
  have hfw4_a4 : exactVal env M₀ t_426 = some (.int (if swizBranchHit a4 (subU64Nat a4 12288 % 2 ^ 32) 12288 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_426 = some (.int (if swizFwdNat 12288 576 (swizInvNat (subU64Nat a4 12288 % 2 ^ 32)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 12288) (c4 := 576) (by decide) (by decide) ht25 hs4_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt4_a4 : exactVal env M₀ t_427 = some (.int ((swizInvNat (subU64Nat a4 12288 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a4 12288 % 2 ^ 32); omega) (by decide) hs4_a4
  have hcd4_a4 := exactVal_branchCond ht25 hfw4_a4 hpt4_a4 htid
  have hp4_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a4 12288 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a4 12288 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs4_a4)
  have hs5_a4 : exactVal env M₀ t_433 = some (.int (swizInvNat (a4 ^^^ 12352) : ℤ)) := exactVal_swizInv hx5_a4 ((Nat.xor_lt_two_pow ha4_lt (by decide : 12352 < 2 ^ 20)).trans (by decide))
  have hfw5_a4 : exactVal env M₀ t_436 = some (.int (if swizBranchHit a4 (a4 ^^^ 12352) 12352 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_436 = some (.int (if swizFwdNat 12352 448 (swizInvNat (a4 ^^^ 12352)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 12352) (c4 := 448) (by decide) (by decide) ht25 hs5_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt5_a4 : exactVal env M₀ t_437 = some (.int ((swizInvNat (a4 ^^^ 12352) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 ^^^ 12352); omega) (by decide) hs5_a4
  have hcd5_a4 := exactVal_branchCond ht25 hfw5_a4 hpt5_a4 htid
  have hp5_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 ^^^ 12352)) 8; have := swizInvNat_lt_512 (a4 ^^^ 12352); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs5_a4)
  have hH_a4 := hhalf 4 (Or.inr rfl) t_380 t_389 t_398 t_408 t_418 t_428 t_438 t_388 t_397 t_407 t_417 t_427 t_437 t_386 t_395 t_405 t_415 t_425 t_435 d2 d3
    hcd0_a4 hcd1_a4 hcd2_a4 hcd3_a4 hcd4_a4 hcd5_a4 hpt0_a4 hpt1_a4 hpt2_a4 hpt3_a4 hpt4_a4 hpt5_a4 hp0_a4 hp1_a4 hp2_a4 hp3_a4 hp4_a4 hp5_a4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, add_zero]; omega) (by simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, add_zero]; omega)
  exact exactVal_pack_b64 hH_a0 hH_a4 (by intro x y h; cases h.1)

set_option maxHeartbeats 600000 in
private theorem eval_w6_val {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : Nat}
    (cf : ConvFacts L M₀ sz i)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hgrid : InGrid L 256 cid t)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : summary.ExactDefsRun env M₀)
    (ht25 : exactVal env M₀ t_25 = some (.int 1))
    {b_f : Fin sz.B} {i_f : Fin (sz.seqlen_q b_f)} {h_f : Fin sz.H}
    {d0 d1 d2 d3 : Fin sz.D}
    (hb_eq : (b_f : ℤ) = (cid.y : ℤ))
    (hi_eq : (i_f : ℤ) = ((64 * cid.x + 32 + t / 8 : Nat) : ℤ))
    (hh_eq : (h_f : ℤ) = (cid.z : ℤ))
    (hd0 : (d0 : ℤ) = ((64 + (t % 8) * 8 : Nat) : ℤ))
    (hd1 : (d1 : ℤ) = ((64 + (t % 8) * 8 + 1 : Nat) : ℤ))
    (hd2 : (d2 : ℤ) = ((64 + (t % 8) * 8 + 2 : Nat) : ℤ))
    (hd3 : (d3 : ℤ) = ((64 + (t % 8) * 8 + 3 : Nat) : ℤ)) :
    let val (d : Fin sz.D) : Val 𝕜 :=
      .num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d : 𝕜) : ExtReal 𝕜)
    exactVal env M₀ w_6.value = some (.pair (.pair (val d0) (val d1)) (.pair (val d2) (val d3))) := by
  have ht_lt : t < 256 := hgrid.2.2.2
  have htid : env .tid = some (.int t) := by
    rw [hbase .tid rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
  have hiter0 : exactVal env M₀ (.var (.iter 0)) = some (.int 0) := by
    rw [exactVal_var, hbase (.iter 0) rfl]; simp [writeBaseEnv, envAt]
  have ht41_bound : t41Val t < 4096 :=
    of_decide_eq_true (List.all_eq_true.mp t41_lt t (List.mem_range.mpr ht_lt))
  have ht41 : exactVal env M₀ t_41 = some (.int (t41Val t : ℤ)) := eval_t41_exact htid ht_lt
  have hvars : ∀ v ∈ ([.tid] : List Var), ∃ w, env v = some (.int w) := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact ⟨t, htid⟩
  have hhalf : ∀ (add4 : Nat) (hadd : add4 = 0 ∨ add4 = 4)
      (aTerm b0 b1 b2 b3 b4 b5 pt0 pt1 pt2 pt3 pt4 pt5 ps0 ps1 ps2 ps3 ps4 ps5 : SymTerm)
      (dL dH : Fin sz.D),
      let a := t41Val t + 12288 + add4
      let s0 := swizInvNat (subU64Nat a 4096 % 2 ^ 32)
      let s1 := swizInvNat (a ^^^ 4160)
      let s2 := swizInvNat (subU64Nat a 8192 % 2 ^ 32)
      let s3 := swizInvNat (a ^^^ 8256)
      let s4 := swizInvNat (subU64Nat a 12288 % 2 ^ 32)
      let s5 := swizInvNat (a ^^^ 12352)
      let m0 := swizBranchHit a (subU64Nat a 4096 % 2 ^ 32) 4096 576
      let m1 := swizBranchHit a (a ^^^ 4160) 4160 448
      let m2 := swizBranchHit a (subU64Nat a 8192 % 2 ^ 32) 8192 576
      let m3 := swizBranchHit a (a ^^^ 8256) 8256 448
      let m4 := swizBranchHit a (subU64Nat a 12288 % 2 ^ 32) 12288 576
      let m5 := swizBranchHit a (a ^^^ 12352) 12352 448
      let mkP (ps : SymTerm) := SymTerm.app2 (.ibin .and { basic := .u, width := .w64 }) ps (.const 1)
      let nb0 := SymTerm.app1 .pnot b0
      let nb1 := SymTerm.app1 .pnot b1
      let nb2 := SymTerm.app1 .pnot b2
      let nb3 := SymTerm.app1 .pnot b3
      let nb4 := SymTerm.app1 .pnot b4
      let nb5 := SymTerm.app1 .pnot b5
      let eq (x y : SymTerm) := SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) x y
      let pand (x y : SymTerm) := SymTerm.app2 (.pbin .and) x y
      let por (x y : SymTerm) := SymTerm.app2 (.pbin .or) x y
      let c0 := SymTerm.app3 (.familyReadOf 0 275 0) pt0 (.var (.iter 0)) (.app2 .idxCons (mkP ps0) (.const 0))
      let c1 := SymTerm.app3 (.familyReadOf 0 277 0) pt1 (.var (.iter 0)) (.app2 .idxCons (mkP ps1) (.const 0))
      let c2 := SymTerm.app3 (.familyReadOf 0 279 0) pt2 (.var (.iter 0)) (.app2 .idxCons (mkP ps2) (.const 0))
      let c3 := SymTerm.app3 (.familyReadOf 0 281 0) pt3 (.var (.iter 0)) (.app2 .idxCons (mkP ps3) (.const 0))
      let c4 := SymTerm.app3 (.familyReadOf 0 283 0) pt4 (.var (.iter 0)) (.app2 .idxCons (mkP ps4) (.const 0))
      let c5 := SymTerm.app3 (.familyReadOf 0 285 0) pt5 (.var (.iter 0)) (.app2 .idxCons (mkP ps5) (.const 0))
      let s5T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b5 (por nb0 (eq pt0 pt5))) (por nb1 (eq pt1 pt5))) (por nb2 (eq pt2 pt5))) (por nb3 (eq pt3 pt5))) (por nb4 (eq pt4 pt5))) c5 (.app1 (.initShared .w32) aTerm)
      let s4T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b4 (por nb0 (eq pt0 pt4))) (por nb1 (eq pt1 pt4))) (por nb2 (eq pt2 pt4))) (por nb3 (eq pt3 pt4))) nb5) c4 s5T
      let s3T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b3 (por nb0 (eq pt0 pt3))) (por nb1 (eq pt1 pt3))) (por nb2 (eq pt2 pt3))) nb4) nb5) c3 s4T
      let s2T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b2 (por nb0 (eq pt0 pt2))) (por nb1 (eq pt1 pt2))) nb3) nb4) nb5) c2 s3T
      let s1T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b1 (por nb0 (eq pt0 pt1))) nb2) nb3) nb4) nb5) c1 s2T
      let s0T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b0 nb1) nb2) nb3) nb4) nb5) c0 s1T
      exactVal env M₀ b0 = some (.int (if m0 then 1 else 0)) →
      exactVal env M₀ b1 = some (.int (if m1 then 1 else 0)) →
      exactVal env M₀ b2 = some (.int (if m2 then 1 else 0)) →
      exactVal env M₀ b3 = some (.int (if m3 then 1 else 0)) →
      exactVal env M₀ b4 = some (.int (if m4 then 1 else 0)) →
      exactVal env M₀ b5 = some (.int (if m5 then 1 else 0)) →
      exactVal env M₀ pt0 = some (.int ((s0 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt1 = some (.int ((s1 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt2 = some (.int ((s2 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt3 = some (.int ((s3 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt4 = some (.int ((s4 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt5 = some (.int ((s5 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps0) = some (.int (((s0 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps1) = some (.int (((s1 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps2) = some (.int (((s2 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps3) = some (.int (((s3 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps4) = some (.int (((s4 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps5) = some (.int (((s5 >>> 8) &&& 1 : Nat) : ℤ)) →
      isPureIntExpr [.tid] (mkP ps0) = true →
      isPureIntExpr [.tid] (mkP ps1) = true →
      isPureIntExpr [.tid] (mkP ps2) = true →
      isPureIntExpr [.tid] (mkP ps3) = true →
      isPureIntExpr [.tid] (mkP ps4) = true →
      isPureIntExpr [.tid] (mkP ps5) = true →
      (dL : ℤ) = ((64 + (t % 8) * 8 + (if add4 == 0 then 0 else 2) : Nat) : ℤ) →
      (dH : ℤ) = ((64 + (t % 8) * 8 + (if add4 == 0 then 0 else 2) + 1 : Nat) : ℤ) →
      exactVal env M₀ s0T =
        some (.pair
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dL : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dH : 𝕜) : ExtReal 𝕜))) := by
    intro add4 hadd aTerm b0 b1 b2 b3 b4 b5 pt0 pt1 pt2 pt3 pt4 pt5 ps0 ps1 ps2 ps3 ps4 ps5 dL dH
    dsimp only
    intro hb0 hb1 hb2 hb3 hb4 hb5 hpt0 hpt1 hpt2 hpt3 hpt4 hpt5 hp0T hp1T hp2T hp3T hp4T hp5T
      hnp0 hnp1 hnp2 hnp3 hnp4 hnp5 hdL hdH
    have hchk : checkW47Half 0 1 add4 t = true := by
      have h1 := List.all_eq_true.mp w47_check_all 0 (List.mem_range.mpr (by decide))
      have h2 := List.all_eq_true.mp h1 1 (List.mem_range.mpr (by decide))
      have h3 := List.all_eq_true.mp h2 add4 (by rcases hadd with rfl | rfl <;> simp)
      exact List.all_eq_true.mp h3 t (List.mem_range.mpr ht_lt)
    unfold checkW47Half at hchk
    dsimp only at hchk
    have ha_eq : t41Val t + 0 * 8 + 4096 + 1 * 8192 + add4 = t41Val t + 12288 + add4 := by omega
    rw [ha_eq] at hchk
    set a := t41Val t + 12288 + add4
    set m0 := swizBranchHit a (subU64Nat a 4096 % 2 ^ 32) 4096 576
    set m1 := swizBranchHit a (a ^^^ 4160) 4160 448
    set m2 := swizBranchHit a (subU64Nat a 8192 % 2 ^ 32) 8192 576
    set m3 := swizBranchHit a (a ^^^ 8256) 8256 448
    set m4 := swizBranchHit a (subU64Nat a 12288 % 2 ^ 32) 12288 576
    set m5 := swizBranchHit a (a ^^^ 12352) 12352 448
    have hone :
        ((m0 && !m1 && !m2 && !m3 && !m4 && !m5) ||
         (!m0 && m1 && !m2 && !m3 && !m4 && !m5) ||
         (!m0 && !m1 && m2 && !m3 && !m4 && !m5) ||
         (!m0 && !m1 && !m2 && m3 && !m4 && !m5) ||
         (!m0 && !m1 && !m2 && !m3 && m4 && !m5) ||
         (!m0 && !m1 && !m2 && !m3 && !m4 && m5)) = true := by
      have hchk' := hchk
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hchk' ⊢
      rcases hchk' with (((((h | h) | h) | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h.1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h.1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h.1)))
      · exact Or.inl (Or.inl (Or.inr h.1))
      · exact Or.inl (Or.inr h.1)
      · exact Or.inr h.1
    rw [exactVal_selp6 hb0 hb1 hb2 hb3 hb4 hb5 hpt0 hpt1 hpt2 hpt3 hpt4 hpt5 hone]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hone
    rcases hone with (((((⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩ | ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩) |
        ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩) | ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩) |
        ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩) | ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt0 hiter0 hp0T hvars hnp0
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt1 hiter0 hp1T hvars hnp1
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt2 hiter0 hp2T hvars hnp2
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt3 hiter0 hp3T hvars hnp3
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt4 hiter0 hp4T hvars hnp4
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt5 hiter0 hp5T hvars hnp5
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
  have mk6 : ∀ (add4 : Nat) (aTerm : SymTerm),
      let a := t41Val t + 12288 + add4
      add4 ≤ 4 → exactVal env M₀ aTerm = some (.int (a : ℤ)) →
      (exactVal env M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) aTerm (.const 4096)) = some (.int (subU64Nat a 4096 : ℤ))) ∧
      (exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) aTerm (.const 4160)) = some (.int ((a ^^^ 4160 : Nat) : ℤ))) ∧
      (exactVal env M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) aTerm (.const 8192)) = some (.int (subU64Nat a 8192 : ℤ))) ∧
      (exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) aTerm (.const 8256)) = some (.int ((a ^^^ 8256 : Nat) : ℤ))) ∧
      (exactVal env M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) aTerm (.const 12288)) = some (.int (subU64Nat a 12288 : ℤ))) ∧
      (exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) aTerm (.const 12352)) = some (.int ((a ^^^ 12352 : Nat) : ℤ))) := by
    intro add4 aTerm; dsimp only; intro hle haT
    exact ⟨exactVal_sub_u64_const (by omega) (by decide) haT,
           exactVal_xor_u32_const (by omega) (by decide) haT,
           exactVal_sub_u64_const (by omega) (by decide) haT,
           exactVal_xor_u32_const (by omega) (by decide) haT,
           exactVal_sub_u64_const (by omega) (by decide) haT,
           exactVal_xor_u32_const (by omega) (by decide) haT⟩
  set a0 := t41Val t + 12288 + 0
  have ha0_lt : a0 < 2 ^ 20 := by omega
  have ha0 : exactVal env M₀ t_442 = some (.int (a0 : ℤ)) := by rw [t_442]; simpa [a0] using exactVal_add_b32_n (by omega) (by decide) ht41 (exactVal_const env M₀ 12288)
  obtain ⟨hx0_a0, hx1_a0, hx2_a0, hx3_a0, hx4_a0, hx5_a0⟩ := mk6 0 t_442 (by decide) ha0
  have hs0_a0 : exactVal env M₀ t_446 = some (.int (swizInvNat (subU64Nat a0 4096 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx0_a0
  have hfw0_a0 : exactVal env M₀ t_449 = some (.int (if swizBranchHit a0 (subU64Nat a0 4096 % 2 ^ 32) 4096 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_449 = some (.int (if swizFwdNat 4096 576 (swizInvNat (subU64Nat a0 4096 % 2 ^ 32)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 4096) (c4 := 576) (by decide) (by decide) ht25 hs0_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt0_a0 : exactVal env M₀ t_450 = some (.int ((swizInvNat (subU64Nat a0 4096 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a0 4096 % 2 ^ 32); omega) (by decide) hs0_a0
  have hcd0_a0 := exactVal_branchCond ht25 hfw0_a0 hpt0_a0 htid
  have hp0_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a0 4096 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a0 4096 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs0_a0)
  have hs1_a0 : exactVal env M₀ t_455 = some (.int (swizInvNat (a0 ^^^ 4160) : ℤ)) := exactVal_swizInv hx1_a0 ((Nat.xor_lt_two_pow ha0_lt (by decide : 4160 < 2 ^ 20)).trans (by decide))
  have hfw1_a0 : exactVal env M₀ t_458 = some (.int (if swizBranchHit a0 (a0 ^^^ 4160) 4160 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_458 = some (.int (if swizFwdNat 4160 448 (swizInvNat (a0 ^^^ 4160)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 4160) (c4 := 448) (by decide) (by decide) ht25 hs1_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt1_a0 : exactVal env M₀ t_459 = some (.int ((swizInvNat (a0 ^^^ 4160) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 ^^^ 4160); omega) (by decide) hs1_a0
  have hcd1_a0 := exactVal_branchCond ht25 hfw1_a0 hpt1_a0 htid
  have hp1_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 ^^^ 4160)) 8; have := swizInvNat_lt_512 (a0 ^^^ 4160); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs1_a0)
  have hs2_a0 : exactVal env M₀ t_465 = some (.int (swizInvNat (subU64Nat a0 8192 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx2_a0
  have hfw2_a0 : exactVal env M₀ t_468 = some (.int (if swizBranchHit a0 (subU64Nat a0 8192 % 2 ^ 32) 8192 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_468 = some (.int (if swizFwdNat 8192 576 (swizInvNat (subU64Nat a0 8192 % 2 ^ 32)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8192) (c4 := 576) (by decide) (by decide) ht25 hs2_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt2_a0 : exactVal env M₀ t_469 = some (.int ((swizInvNat (subU64Nat a0 8192 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a0 8192 % 2 ^ 32); omega) (by decide) hs2_a0
  have hcd2_a0 := exactVal_branchCond ht25 hfw2_a0 hpt2_a0 htid
  have hp2_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a0 8192 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a0 8192 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs2_a0)
  have hs3_a0 : exactVal env M₀ t_475 = some (.int (swizInvNat (a0 ^^^ 8256) : ℤ)) := exactVal_swizInv hx3_a0 ((Nat.xor_lt_two_pow ha0_lt (by decide : 8256 < 2 ^ 20)).trans (by decide))
  have hfw3_a0 : exactVal env M₀ t_478 = some (.int (if swizBranchHit a0 (a0 ^^^ 8256) 8256 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_478 = some (.int (if swizFwdNat 8256 448 (swizInvNat (a0 ^^^ 8256)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8256) (c4 := 448) (by decide) (by decide) ht25 hs3_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt3_a0 : exactVal env M₀ t_479 = some (.int ((swizInvNat (a0 ^^^ 8256) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 ^^^ 8256); omega) (by decide) hs3_a0
  have hcd3_a0 := exactVal_branchCond ht25 hfw3_a0 hpt3_a0 htid
  have hp3_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 ^^^ 8256)) 8; have := swizInvNat_lt_512 (a0 ^^^ 8256); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs3_a0)
  have hs4_a0 : exactVal env M₀ t_485 = some (.int (swizInvNat (subU64Nat a0 12288 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx4_a0
  have hfw4_a0 : exactVal env M₀ t_488 = some (.int (if swizBranchHit a0 (subU64Nat a0 12288 % 2 ^ 32) 12288 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_488 = some (.int (if swizFwdNat 12288 576 (swizInvNat (subU64Nat a0 12288 % 2 ^ 32)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 12288) (c4 := 576) (by decide) (by decide) ht25 hs4_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt4_a0 : exactVal env M₀ t_489 = some (.int ((swizInvNat (subU64Nat a0 12288 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a0 12288 % 2 ^ 32); omega) (by decide) hs4_a0
  have hcd4_a0 := exactVal_branchCond ht25 hfw4_a0 hpt4_a0 htid
  have hp4_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a0 12288 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a0 12288 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs4_a0)
  have hs5_a0 : exactVal env M₀ t_495 = some (.int (swizInvNat (a0 ^^^ 12352) : ℤ)) := exactVal_swizInv hx5_a0 ((Nat.xor_lt_two_pow ha0_lt (by decide : 12352 < 2 ^ 20)).trans (by decide))
  have hfw5_a0 : exactVal env M₀ t_498 = some (.int (if swizBranchHit a0 (a0 ^^^ 12352) 12352 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_498 = some (.int (if swizFwdNat 12352 448 (swizInvNat (a0 ^^^ 12352)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 12352) (c4 := 448) (by decide) (by decide) ht25 hs5_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt5_a0 : exactVal env M₀ t_499 = some (.int ((swizInvNat (a0 ^^^ 12352) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 ^^^ 12352); omega) (by decide) hs5_a0
  have hcd5_a0 := exactVal_branchCond ht25 hfw5_a0 hpt5_a0 htid
  have hp5_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 ^^^ 12352)) 8; have := swizInvNat_lt_512 (a0 ^^^ 12352); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs5_a0)
  have hH_a0 := hhalf 0 (Or.inl rfl) t_442 t_451 t_460 t_470 t_480 t_490 t_500 t_450 t_459 t_469 t_479 t_489 t_499 t_448 t_457 t_467 t_477 t_487 t_497 d0 d1
    hcd0_a0 hcd1_a0 hcd2_a0 hcd3_a0 hcd4_a0 hcd5_a0 hpt0_a0 hpt1_a0 hpt2_a0 hpt3_a0 hpt4_a0 hpt5_a0 hp0_a0 hp1_a0 hp2_a0 hp3_a0 hp4_a0 hp5_a0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, add_zero]; omega) (by simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, add_zero]; omega)
  set a4 := t41Val t + 12288 + 4
  have ha4_lt : a4 < 2 ^ 20 := by omega
  have ha4 : exactVal env M₀ t_503 = some (.int (a4 : ℤ)) := by rw [t_503]; simpa [a4, a0] using exactVal_add_u32_4 (by omega) ha0
  obtain ⟨hx0_a4, hx1_a4, hx2_a4, hx3_a4, hx4_a4, hx5_a4⟩ := mk6 4 t_503 (by decide) ha4
  have hs0_a4 : exactVal env M₀ t_507 = some (.int (swizInvNat (subU64Nat a4 4096 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx0_a4
  have hfw0_a4 : exactVal env M₀ t_510 = some (.int (if swizBranchHit a4 (subU64Nat a4 4096 % 2 ^ 32) 4096 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_510 = some (.int (if swizFwdNat 4096 576 (swizInvNat (subU64Nat a4 4096 % 2 ^ 32)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 4096) (c4 := 576) (by decide) (by decide) ht25 hs0_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt0_a4 : exactVal env M₀ t_511 = some (.int ((swizInvNat (subU64Nat a4 4096 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a4 4096 % 2 ^ 32); omega) (by decide) hs0_a4
  have hcd0_a4 := exactVal_branchCond ht25 hfw0_a4 hpt0_a4 htid
  have hp0_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a4 4096 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a4 4096 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs0_a4)
  have hs1_a4 : exactVal env M₀ t_516 = some (.int (swizInvNat (a4 ^^^ 4160) : ℤ)) := exactVal_swizInv hx1_a4 ((Nat.xor_lt_two_pow ha4_lt (by decide : 4160 < 2 ^ 20)).trans (by decide))
  have hfw1_a4 : exactVal env M₀ t_519 = some (.int (if swizBranchHit a4 (a4 ^^^ 4160) 4160 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_519 = some (.int (if swizFwdNat 4160 448 (swizInvNat (a4 ^^^ 4160)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 4160) (c4 := 448) (by decide) (by decide) ht25 hs1_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt1_a4 : exactVal env M₀ t_520 = some (.int ((swizInvNat (a4 ^^^ 4160) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 ^^^ 4160); omega) (by decide) hs1_a4
  have hcd1_a4 := exactVal_branchCond ht25 hfw1_a4 hpt1_a4 htid
  have hp1_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 ^^^ 4160)) 8; have := swizInvNat_lt_512 (a4 ^^^ 4160); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs1_a4)
  have hs2_a4 : exactVal env M₀ t_526 = some (.int (swizInvNat (subU64Nat a4 8192 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx2_a4
  have hfw2_a4 : exactVal env M₀ t_529 = some (.int (if swizBranchHit a4 (subU64Nat a4 8192 % 2 ^ 32) 8192 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_529 = some (.int (if swizFwdNat 8192 576 (swizInvNat (subU64Nat a4 8192 % 2 ^ 32)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8192) (c4 := 576) (by decide) (by decide) ht25 hs2_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt2_a4 : exactVal env M₀ t_530 = some (.int ((swizInvNat (subU64Nat a4 8192 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a4 8192 % 2 ^ 32); omega) (by decide) hs2_a4
  have hcd2_a4 := exactVal_branchCond ht25 hfw2_a4 hpt2_a4 htid
  have hp2_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a4 8192 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a4 8192 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs2_a4)
  have hs3_a4 : exactVal env M₀ t_536 = some (.int (swizInvNat (a4 ^^^ 8256) : ℤ)) := exactVal_swizInv hx3_a4 ((Nat.xor_lt_two_pow ha4_lt (by decide : 8256 < 2 ^ 20)).trans (by decide))
  have hfw3_a4 : exactVal env M₀ t_539 = some (.int (if swizBranchHit a4 (a4 ^^^ 8256) 8256 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_539 = some (.int (if swizFwdNat 8256 448 (swizInvNat (a4 ^^^ 8256)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8256) (c4 := 448) (by decide) (by decide) ht25 hs3_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt3_a4 : exactVal env M₀ t_540 = some (.int ((swizInvNat (a4 ^^^ 8256) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 ^^^ 8256); omega) (by decide) hs3_a4
  have hcd3_a4 := exactVal_branchCond ht25 hfw3_a4 hpt3_a4 htid
  have hp3_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 ^^^ 8256)) 8; have := swizInvNat_lt_512 (a4 ^^^ 8256); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs3_a4)
  have hs4_a4 : exactVal env M₀ t_546 = some (.int (swizInvNat (subU64Nat a4 12288 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx4_a4
  have hfw4_a4 : exactVal env M₀ t_549 = some (.int (if swizBranchHit a4 (subU64Nat a4 12288 % 2 ^ 32) 12288 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_549 = some (.int (if swizFwdNat 12288 576 (swizInvNat (subU64Nat a4 12288 % 2 ^ 32)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 12288) (c4 := 576) (by decide) (by decide) ht25 hs4_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt4_a4 : exactVal env M₀ t_550 = some (.int ((swizInvNat (subU64Nat a4 12288 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a4 12288 % 2 ^ 32); omega) (by decide) hs4_a4
  have hcd4_a4 := exactVal_branchCond ht25 hfw4_a4 hpt4_a4 htid
  have hp4_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a4 12288 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a4 12288 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs4_a4)
  have hs5_a4 : exactVal env M₀ t_556 = some (.int (swizInvNat (a4 ^^^ 12352) : ℤ)) := exactVal_swizInv hx5_a4 ((Nat.xor_lt_two_pow ha4_lt (by decide : 12352 < 2 ^ 20)).trans (by decide))
  have hfw5_a4 : exactVal env M₀ t_559 = some (.int (if swizBranchHit a4 (a4 ^^^ 12352) 12352 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_559 = some (.int (if swizFwdNat 12352 448 (swizInvNat (a4 ^^^ 12352)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 12352) (c4 := 448) (by decide) (by decide) ht25 hs5_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt5_a4 : exactVal env M₀ t_560 = some (.int ((swizInvNat (a4 ^^^ 12352) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 ^^^ 12352); omega) (by decide) hs5_a4
  have hcd5_a4 := exactVal_branchCond ht25 hfw5_a4 hpt5_a4 htid
  have hp5_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 ^^^ 12352)) 8; have := swizInvNat_lt_512 (a4 ^^^ 12352); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs5_a4)
  have hH_a4 := hhalf 4 (Or.inr rfl) t_503 t_512 t_521 t_531 t_541 t_551 t_561 t_511 t_520 t_530 t_540 t_550 t_560 t_509 t_518 t_528 t_538 t_548 t_558 d2 d3
    hcd0_a4 hcd1_a4 hcd2_a4 hcd3_a4 hcd4_a4 hcd5_a4 hpt0_a4 hpt1_a4 hpt2_a4 hpt3_a4 hpt4_a4 hpt5_a4 hp0_a4 hp1_a4 hp2_a4 hp3_a4 hp4_a4 hp5_a4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, add_zero]; omega) (by simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, add_zero]; omega)
  exact exactVal_pack_b64 hH_a0 hH_a4 (by intro x y h; cases h.1)

set_option maxHeartbeats 600000 in
private theorem eval_w7_val {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t : Nat}
    (cf : ConvFacts L M₀ sz i)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hgrid : InGrid L 256 cid t)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : summary.ExactDefsRun env M₀)
    (ht25 : exactVal env M₀ t_25 = some (.int 1))
    {b_f : Fin sz.B} {i_f : Fin (sz.seqlen_q b_f)} {h_f : Fin sz.H}
    {d0 d1 d2 d3 : Fin sz.D}
    (hb_eq : (b_f : ℤ) = (cid.y : ℤ))
    (hi_eq : (i_f : ℤ) = ((64 * cid.x + 32 + t / 8 : Nat) : ℤ))
    (hh_eq : (h_f : ℤ) = (cid.z : ℤ))
    (hd0 : (d0 : ℤ) = ((68 + (t % 8) * 8 : Nat) : ℤ))
    (hd1 : (d1 : ℤ) = ((68 + (t % 8) * 8 + 1 : Nat) : ℤ))
    (hd2 : (d2 : ℤ) = ((68 + (t % 8) * 8 + 2 : Nat) : ℤ))
    (hd3 : (d3 : ℤ) = ((68 + (t % 8) * 8 + 3 : Nat) : ℤ)) :
    let val (d : Fin sz.D) : Val 𝕜 :=
      .num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d : 𝕜) : ExtReal 𝕜)
    exactVal env M₀ w_7.value = some (.pair (.pair (val d0) (val d1)) (.pair (val d2) (val d3))) := by
  have ht_lt : t < 256 := hgrid.2.2.2
  have htid : env .tid = some (.int t) := by
    rw [hbase .tid rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
  have hiter0 : exactVal env M₀ (.var (.iter 0)) = some (.int 0) := by
    rw [exactVal_var, hbase (.iter 0) rfl]; simp [writeBaseEnv, envAt]
  have ht41_bound : t41Val t < 4096 :=
    of_decide_eq_true (List.all_eq_true.mp t41_lt t (List.mem_range.mpr ht_lt))
  have ht41 : exactVal env M₀ t_41 = some (.int (t41Val t : ℤ)) := eval_t41_exact htid ht_lt
  have hvars : ∀ v ∈ ([.tid] : List Var), ∃ w, env v = some (.int w) := by
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact ⟨t, htid⟩
  have hhalf : ∀ (add4 : Nat) (hadd : add4 = 0 ∨ add4 = 4)
      (aTerm b0 b1 b2 b3 b4 b5 pt0 pt1 pt2 pt3 pt4 pt5 ps0 ps1 ps2 ps3 ps4 ps5 : SymTerm)
      (dL dH : Fin sz.D),
      let a := t41Val t + 12296 + add4
      let s0 := swizInvNat (subU64Nat a 4096 % 2 ^ 32)
      let s1 := swizInvNat (a ^^^ 4160)
      let s2 := swizInvNat (subU64Nat a 8192 % 2 ^ 32)
      let s3 := swizInvNat (a ^^^ 8256)
      let s4 := swizInvNat (subU64Nat a 12288 % 2 ^ 32)
      let s5 := swizInvNat (a ^^^ 12352)
      let m0 := swizBranchHit a (subU64Nat a 4096 % 2 ^ 32) 4096 576
      let m1 := swizBranchHit a (a ^^^ 4160) 4160 448
      let m2 := swizBranchHit a (subU64Nat a 8192 % 2 ^ 32) 8192 576
      let m3 := swizBranchHit a (a ^^^ 8256) 8256 448
      let m4 := swizBranchHit a (subU64Nat a 12288 % 2 ^ 32) 12288 576
      let m5 := swizBranchHit a (a ^^^ 12352) 12352 448
      let mkP (ps : SymTerm) := SymTerm.app2 (.ibin .and { basic := .u, width := .w64 }) ps (.const 1)
      let nb0 := SymTerm.app1 .pnot b0
      let nb1 := SymTerm.app1 .pnot b1
      let nb2 := SymTerm.app1 .pnot b2
      let nb3 := SymTerm.app1 .pnot b3
      let nb4 := SymTerm.app1 .pnot b4
      let nb5 := SymTerm.app1 .pnot b5
      let eq (x y : SymTerm) := SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) x y
      let pand (x y : SymTerm) := SymTerm.app2 (.pbin .and) x y
      let por (x y : SymTerm) := SymTerm.app2 (.pbin .or) x y
      let c0 := SymTerm.app3 (.familyReadOf 0 275 0) pt0 (.var (.iter 0)) (.app2 .idxCons (mkP ps0) (.const 0))
      let c1 := SymTerm.app3 (.familyReadOf 0 277 0) pt1 (.var (.iter 0)) (.app2 .idxCons (mkP ps1) (.const 0))
      let c2 := SymTerm.app3 (.familyReadOf 0 279 0) pt2 (.var (.iter 0)) (.app2 .idxCons (mkP ps2) (.const 0))
      let c3 := SymTerm.app3 (.familyReadOf 0 281 0) pt3 (.var (.iter 0)) (.app2 .idxCons (mkP ps3) (.const 0))
      let c4 := SymTerm.app3 (.familyReadOf 0 283 0) pt4 (.var (.iter 0)) (.app2 .idxCons (mkP ps4) (.const 0))
      let c5 := SymTerm.app3 (.familyReadOf 0 285 0) pt5 (.var (.iter 0)) (.app2 .idxCons (mkP ps5) (.const 0))
      let s5T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b5 (por nb0 (eq pt0 pt5))) (por nb1 (eq pt1 pt5))) (por nb2 (eq pt2 pt5))) (por nb3 (eq pt3 pt5))) (por nb4 (eq pt4 pt5))) c5 (.app1 (.initShared .w32) aTerm)
      let s4T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b4 (por nb0 (eq pt0 pt4))) (por nb1 (eq pt1 pt4))) (por nb2 (eq pt2 pt4))) (por nb3 (eq pt3 pt4))) nb5) c4 s5T
      let s3T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b3 (por nb0 (eq pt0 pt3))) (por nb1 (eq pt1 pt3))) (por nb2 (eq pt2 pt3))) nb4) nb5) c3 s4T
      let s2T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b2 (por nb0 (eq pt0 pt2))) (por nb1 (eq pt1 pt2))) nb3) nb4) nb5) c2 s3T
      let s1T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b1 (por nb0 (eq pt0 pt1))) nb2) nb3) nb4) nb5) c1 s2T
      let s0T := SymTerm.app3 .selp (pand (pand (pand (pand (pand b0 nb1) nb2) nb3) nb4) nb5) c0 s1T
      exactVal env M₀ b0 = some (.int (if m0 then 1 else 0)) →
      exactVal env M₀ b1 = some (.int (if m1 then 1 else 0)) →
      exactVal env M₀ b2 = some (.int (if m2 then 1 else 0)) →
      exactVal env M₀ b3 = some (.int (if m3 then 1 else 0)) →
      exactVal env M₀ b4 = some (.int (if m4 then 1 else 0)) →
      exactVal env M₀ b5 = some (.int (if m5 then 1 else 0)) →
      exactVal env M₀ pt0 = some (.int ((s0 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt1 = some (.int ((s1 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt2 = some (.int ((s2 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt3 = some (.int ((s3 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt4 = some (.int ((s4 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ pt5 = some (.int ((s5 &&& 255 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps0) = some (.int (((s0 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps1) = some (.int (((s1 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps2) = some (.int (((s2 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps3) = some (.int (((s3 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps4) = some (.int (((s4 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal env M₀ (mkP ps5) = some (.int (((s5 >>> 8) &&& 1 : Nat) : ℤ)) →
      isPureIntExpr [.tid] (mkP ps0) = true →
      isPureIntExpr [.tid] (mkP ps1) = true →
      isPureIntExpr [.tid] (mkP ps2) = true →
      isPureIntExpr [.tid] (mkP ps3) = true →
      isPureIntExpr [.tid] (mkP ps4) = true →
      isPureIntExpr [.tid] (mkP ps5) = true →
      (dL : ℤ) = ((68 + (t % 8) * 8 + (if add4 == 0 then 0 else 2) : Nat) : ℤ) →
      (dH : ℤ) = ((68 + (t % 8) * 8 + (if add4 == 0 then 0 else 2) + 1 : Nat) : ℤ) →
      exactVal env M₀ s0T =
        some (.pair
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dL : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dH : 𝕜) : ExtReal 𝕜))) := by
    intro add4 hadd aTerm b0 b1 b2 b3 b4 b5 pt0 pt1 pt2 pt3 pt4 pt5 ps0 ps1 ps2 ps3 ps4 ps5 dL dH
    dsimp only
    intro hb0 hb1 hb2 hb3 hb4 hb5 hpt0 hpt1 hpt2 hpt3 hpt4 hpt5 hp0T hp1T hp2T hp3T hp4T hp5T
      hnp0 hnp1 hnp2 hnp3 hnp4 hnp5 hdL hdH
    have hchk : checkW47Half 1 1 add4 t = true := by
      have h1 := List.all_eq_true.mp w47_check_all 1 (List.mem_range.mpr (by decide))
      have h2 := List.all_eq_true.mp h1 1 (List.mem_range.mpr (by decide))
      have h3 := List.all_eq_true.mp h2 add4 (by rcases hadd with rfl | rfl <;> simp)
      exact List.all_eq_true.mp h3 t (List.mem_range.mpr ht_lt)
    unfold checkW47Half at hchk
    dsimp only at hchk
    have ha_eq : t41Val t + 1 * 8 + 4096 + 1 * 8192 + add4 = t41Val t + 12296 + add4 := by omega
    rw [ha_eq] at hchk
    set a := t41Val t + 12296 + add4
    set m0 := swizBranchHit a (subU64Nat a 4096 % 2 ^ 32) 4096 576
    set m1 := swizBranchHit a (a ^^^ 4160) 4160 448
    set m2 := swizBranchHit a (subU64Nat a 8192 % 2 ^ 32) 8192 576
    set m3 := swizBranchHit a (a ^^^ 8256) 8256 448
    set m4 := swizBranchHit a (subU64Nat a 12288 % 2 ^ 32) 12288 576
    set m5 := swizBranchHit a (a ^^^ 12352) 12352 448
    have hone :
        ((m0 && !m1 && !m2 && !m3 && !m4 && !m5) ||
         (!m0 && m1 && !m2 && !m3 && !m4 && !m5) ||
         (!m0 && !m1 && m2 && !m3 && !m4 && !m5) ||
         (!m0 && !m1 && !m2 && m3 && !m4 && !m5) ||
         (!m0 && !m1 && !m2 && !m3 && m4 && !m5) ||
         (!m0 && !m1 && !m2 && !m3 && !m4 && m5)) = true := by
      have hchk' := hchk
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hchk' ⊢
      rcases hchk' with (((((h | h) | h) | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h.1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h.1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h.1)))
      · exact Or.inl (Or.inl (Or.inr h.1))
      · exact Or.inl (Or.inr h.1)
      · exact Or.inr h.1
    rw [exactVal_selp6 hb0 hb1 hb2 hb3 hb4 hb5 hpt0 hpt1 hpt2 hpt3 hpt4 hpt5 hone]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hone
    rcases hone with (((((⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩ | ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩) |
        ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩) | ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩) |
        ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩) | ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt0 hiter0 hp0T hvars hnp0
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt1 hiter0 hp1T hvars hnp1
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt2 hiter0 hp2T hvars hnp2
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt3 hiter0 hp3T hvars hnp3
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt4 hiter0 hp4T hvars hnp4
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hgrid hpt_lt (Nat.lt_succ_of_le Nat.and_le_right) (by omega)
        hbase hruns (EnvGlobalAgree.refl env) hpt5 hiter0 hp5T hvars hnp5
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]; omega) (by rw [hdH, hcH]; omega)
  have mk6 : ∀ (add4 : Nat) (aTerm : SymTerm),
      let a := t41Val t + 12296 + add4
      add4 ≤ 4 → exactVal env M₀ aTerm = some (.int (a : ℤ)) →
      (exactVal env M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) aTerm (.const 4096)) = some (.int (subU64Nat a 4096 : ℤ))) ∧
      (exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) aTerm (.const 4160)) = some (.int ((a ^^^ 4160 : Nat) : ℤ))) ∧
      (exactVal env M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) aTerm (.const 8192)) = some (.int (subU64Nat a 8192 : ℤ))) ∧
      (exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) aTerm (.const 8256)) = some (.int ((a ^^^ 8256 : Nat) : ℤ))) ∧
      (exactVal env M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) aTerm (.const 12288)) = some (.int (subU64Nat a 12288 : ℤ))) ∧
      (exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) aTerm (.const 12352)) = some (.int ((a ^^^ 12352 : Nat) : ℤ))) := by
    intro add4 aTerm; dsimp only; intro hle haT
    exact ⟨exactVal_sub_u64_const (by omega) (by decide) haT,
           exactVal_xor_u32_const (by omega) (by decide) haT,
           exactVal_sub_u64_const (by omega) (by decide) haT,
           exactVal_xor_u32_const (by omega) (by decide) haT,
           exactVal_sub_u64_const (by omega) (by decide) haT,
           exactVal_xor_u32_const (by omega) (by decide) haT⟩
  set a0 := t41Val t + 12296 + 0
  have ha0_lt : a0 < 2 ^ 20 := by omega
  have ha0 : exactVal env M₀ t_564 = some (.int (a0 : ℤ)) := by rw [t_564]; simpa [a0] using exactVal_add_b32_n (by omega) (by decide) ht41 (exactVal_const env M₀ 12296)
  obtain ⟨hx0_a0, hx1_a0, hx2_a0, hx3_a0, hx4_a0, hx5_a0⟩ := mk6 0 t_564 (by decide) ha0
  have hs0_a0 : exactVal env M₀ t_568 = some (.int (swizInvNat (subU64Nat a0 4096 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx0_a0
  have hfw0_a0 : exactVal env M₀ t_571 = some (.int (if swizBranchHit a0 (subU64Nat a0 4096 % 2 ^ 32) 4096 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_571 = some (.int (if swizFwdNat 4096 576 (swizInvNat (subU64Nat a0 4096 % 2 ^ 32)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 4096) (c4 := 576) (by decide) (by decide) ht25 hs0_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt0_a0 : exactVal env M₀ t_572 = some (.int ((swizInvNat (subU64Nat a0 4096 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a0 4096 % 2 ^ 32); omega) (by decide) hs0_a0
  have hcd0_a0 := exactVal_branchCond ht25 hfw0_a0 hpt0_a0 htid
  have hp0_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a0 4096 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a0 4096 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs0_a0)
  have hs1_a0 : exactVal env M₀ t_577 = some (.int (swizInvNat (a0 ^^^ 4160) : ℤ)) := exactVal_swizInv hx1_a0 ((Nat.xor_lt_two_pow ha0_lt (by decide : 4160 < 2 ^ 20)).trans (by decide))
  have hfw1_a0 : exactVal env M₀ t_580 = some (.int (if swizBranchHit a0 (a0 ^^^ 4160) 4160 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_580 = some (.int (if swizFwdNat 4160 448 (swizInvNat (a0 ^^^ 4160)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 4160) (c4 := 448) (by decide) (by decide) ht25 hs1_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt1_a0 : exactVal env M₀ t_581 = some (.int ((swizInvNat (a0 ^^^ 4160) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 ^^^ 4160); omega) (by decide) hs1_a0
  have hcd1_a0 := exactVal_branchCond ht25 hfw1_a0 hpt1_a0 htid
  have hp1_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 ^^^ 4160)) 8; have := swizInvNat_lt_512 (a0 ^^^ 4160); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs1_a0)
  have hs2_a0 : exactVal env M₀ t_587 = some (.int (swizInvNat (subU64Nat a0 8192 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx2_a0
  have hfw2_a0 : exactVal env M₀ t_590 = some (.int (if swizBranchHit a0 (subU64Nat a0 8192 % 2 ^ 32) 8192 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_590 = some (.int (if swizFwdNat 8192 576 (swizInvNat (subU64Nat a0 8192 % 2 ^ 32)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8192) (c4 := 576) (by decide) (by decide) ht25 hs2_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt2_a0 : exactVal env M₀ t_591 = some (.int ((swizInvNat (subU64Nat a0 8192 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a0 8192 % 2 ^ 32); omega) (by decide) hs2_a0
  have hcd2_a0 := exactVal_branchCond ht25 hfw2_a0 hpt2_a0 htid
  have hp2_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a0 8192 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a0 8192 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs2_a0)
  have hs3_a0 : exactVal env M₀ t_597 = some (.int (swizInvNat (a0 ^^^ 8256) : ℤ)) := exactVal_swizInv hx3_a0 ((Nat.xor_lt_two_pow ha0_lt (by decide : 8256 < 2 ^ 20)).trans (by decide))
  have hfw3_a0 : exactVal env M₀ t_600 = some (.int (if swizBranchHit a0 (a0 ^^^ 8256) 8256 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_600 = some (.int (if swizFwdNat 8256 448 (swizInvNat (a0 ^^^ 8256)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8256) (c4 := 448) (by decide) (by decide) ht25 hs3_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt3_a0 : exactVal env M₀ t_601 = some (.int ((swizInvNat (a0 ^^^ 8256) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 ^^^ 8256); omega) (by decide) hs3_a0
  have hcd3_a0 := exactVal_branchCond ht25 hfw3_a0 hpt3_a0 htid
  have hp3_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 ^^^ 8256)) 8; have := swizInvNat_lt_512 (a0 ^^^ 8256); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs3_a0)
  have hs4_a0 : exactVal env M₀ t_607 = some (.int (swizInvNat (subU64Nat a0 12288 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx4_a0
  have hfw4_a0 : exactVal env M₀ t_610 = some (.int (if swizBranchHit a0 (subU64Nat a0 12288 % 2 ^ 32) 12288 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_610 = some (.int (if swizFwdNat 12288 576 (swizInvNat (subU64Nat a0 12288 % 2 ^ 32)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 12288) (c4 := 576) (by decide) (by decide) ht25 hs4_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt4_a0 : exactVal env M₀ t_611 = some (.int ((swizInvNat (subU64Nat a0 12288 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a0 12288 % 2 ^ 32); omega) (by decide) hs4_a0
  have hcd4_a0 := exactVal_branchCond ht25 hfw4_a0 hpt4_a0 htid
  have hp4_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a0 12288 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a0 12288 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs4_a0)
  have hs5_a0 : exactVal env M₀ t_617 = some (.int (swizInvNat (a0 ^^^ 12352) : ℤ)) := exactVal_swizInv hx5_a0 ((Nat.xor_lt_two_pow ha0_lt (by decide : 12352 < 2 ^ 20)).trans (by decide))
  have hfw5_a0 : exactVal env M₀ t_620 = some (.int (if swizBranchHit a0 (a0 ^^^ 12352) 12352 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_620 = some (.int (if swizFwdNat 12352 448 (swizInvNat (a0 ^^^ 12352)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 12352) (c4 := 448) (by decide) (by decide) ht25 hs5_a0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt5_a0 : exactVal env M₀ t_621 = some (.int ((swizInvNat (a0 ^^^ 12352) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 ^^^ 12352); omega) (by decide) hs5_a0
  have hcd5_a0 := exactVal_branchCond ht25 hfw5_a0 hpt5_a0 htid
  have hp5_a0 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 ^^^ 12352)) 8; have := swizInvNat_lt_512 (a0 ^^^ 12352); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs5_a0)
  have hH_a0 := hhalf 0 (Or.inl rfl) t_564 t_573 t_582 t_592 t_602 t_612 t_622 t_572 t_581 t_591 t_601 t_611 t_621 t_570 t_579 t_589 t_599 t_609 t_619 d0 d1
    hcd0_a0 hcd1_a0 hcd2_a0 hcd3_a0 hcd4_a0 hcd5_a0 hpt0_a0 hpt1_a0 hpt2_a0 hpt3_a0 hpt4_a0 hpt5_a0 hp0_a0 hp1_a0 hp2_a0 hp3_a0 hp4_a0 hp5_a0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, add_zero]; omega) (by simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, add_zero]; omega)
  set a4 := t41Val t + 12296 + 4
  have ha4_lt : a4 < 2 ^ 20 := by omega
  have ha4 : exactVal env M₀ t_625 = some (.int (a4 : ℤ)) := by rw [t_625]; simpa [a4, a0] using exactVal_add_u32_4 (by omega) ha0
  obtain ⟨hx0_a4, hx1_a4, hx2_a4, hx3_a4, hx4_a4, hx5_a4⟩ := mk6 4 t_625 (by decide) ha4
  have hs0_a4 : exactVal env M₀ t_629 = some (.int (swizInvNat (subU64Nat a4 4096 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx0_a4
  have hfw0_a4 : exactVal env M₀ t_632 = some (.int (if swizBranchHit a4 (subU64Nat a4 4096 % 2 ^ 32) 4096 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_632 = some (.int (if swizFwdNat 4096 576 (swizInvNat (subU64Nat a4 4096 % 2 ^ 32)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 4096) (c4 := 576) (by decide) (by decide) ht25 hs0_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt0_a4 : exactVal env M₀ t_633 = some (.int ((swizInvNat (subU64Nat a4 4096 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a4 4096 % 2 ^ 32); omega) (by decide) hs0_a4
  have hcd0_a4 := exactVal_branchCond ht25 hfw0_a4 hpt0_a4 htid
  have hp0_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a4 4096 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a4 4096 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs0_a4)
  have hs1_a4 : exactVal env M₀ t_638 = some (.int (swizInvNat (a4 ^^^ 4160) : ℤ)) := exactVal_swizInv hx1_a4 ((Nat.xor_lt_two_pow ha4_lt (by decide : 4160 < 2 ^ 20)).trans (by decide))
  have hfw1_a4 : exactVal env M₀ t_641 = some (.int (if swizBranchHit a4 (a4 ^^^ 4160) 4160 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_641 = some (.int (if swizFwdNat 4160 448 (swizInvNat (a4 ^^^ 4160)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 4160) (c4 := 448) (by decide) (by decide) ht25 hs1_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt1_a4 : exactVal env M₀ t_642 = some (.int ((swizInvNat (a4 ^^^ 4160) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 ^^^ 4160); omega) (by decide) hs1_a4
  have hcd1_a4 := exactVal_branchCond ht25 hfw1_a4 hpt1_a4 htid
  have hp1_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 ^^^ 4160)) 8; have := swizInvNat_lt_512 (a4 ^^^ 4160); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs1_a4)
  have hs2_a4 : exactVal env M₀ t_648 = some (.int (swizInvNat (subU64Nat a4 8192 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx2_a4
  have hfw2_a4 : exactVal env M₀ t_651 = some (.int (if swizBranchHit a4 (subU64Nat a4 8192 % 2 ^ 32) 8192 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_651 = some (.int (if swizFwdNat 8192 576 (swizInvNat (subU64Nat a4 8192 % 2 ^ 32)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8192) (c4 := 576) (by decide) (by decide) ht25 hs2_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt2_a4 : exactVal env M₀ t_652 = some (.int ((swizInvNat (subU64Nat a4 8192 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a4 8192 % 2 ^ 32); omega) (by decide) hs2_a4
  have hcd2_a4 := exactVal_branchCond ht25 hfw2_a4 hpt2_a4 htid
  have hp2_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a4 8192 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a4 8192 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs2_a4)
  have hs3_a4 : exactVal env M₀ t_658 = some (.int (swizInvNat (a4 ^^^ 8256) : ℤ)) := exactVal_swizInv hx3_a4 ((Nat.xor_lt_two_pow ha4_lt (by decide : 8256 < 2 ^ 20)).trans (by decide))
  have hfw3_a4 : exactVal env M₀ t_661 = some (.int (if swizBranchHit a4 (a4 ^^^ 8256) 8256 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_661 = some (.int (if swizFwdNat 8256 448 (swizInvNat (a4 ^^^ 8256)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8256) (c4 := 448) (by decide) (by decide) ht25 hs3_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt3_a4 : exactVal env M₀ t_662 = some (.int ((swizInvNat (a4 ^^^ 8256) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 ^^^ 8256); omega) (by decide) hs3_a4
  have hcd3_a4 := exactVal_branchCond ht25 hfw3_a4 hpt3_a4 htid
  have hp3_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 ^^^ 8256)) 8; have := swizInvNat_lt_512 (a4 ^^^ 8256); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs3_a4)
  have hs4_a4 : exactVal env M₀ t_668 = some (.int (swizInvNat (subU64Nat a4 12288 % 2 ^ 32) : ℤ)) := exactVal_swizInv_u64 hx4_a4
  have hfw4_a4 : exactVal env M₀ t_671 = some (.int (if swizBranchHit a4 (subU64Nat a4 12288 % 2 ^ 32) 12288 576 then 1 else 0)) := by
    have h : exactVal env M₀ t_671 = some (.int (if swizFwdNat 12288 576 (swizInvNat (subU64Nat a4 12288 % 2 ^ 32)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 12288) (c4 := 576) (by decide) (by decide) ht25 hs4_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt4_a4 : exactVal env M₀ t_672 = some (.int ((swizInvNat (subU64Nat a4 12288 % 2 ^ 32) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a4 12288 % 2 ^ 32); omega) (by decide) hs4_a4
  have hcd4_a4 := exactVal_branchCond ht25 hfw4_a4 hpt4_a4 htid
  have hp4_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a4 12288 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a4 12288 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs4_a4)
  have hs5_a4 : exactVal env M₀ t_678 = some (.int (swizInvNat (a4 ^^^ 12352) : ℤ)) := exactVal_swizInv hx5_a4 ((Nat.xor_lt_two_pow ha4_lt (by decide : 12352 < 2 ^ 20)).trans (by decide))
  have hfw5_a4 : exactVal env M₀ t_681 = some (.int (if swizBranchHit a4 (a4 ^^^ 12352) 12352 448 then 1 else 0)) := by
    have h : exactVal env M₀ t_681 = some (.int (if swizFwdNat 12352 448 (swizInvNat (a4 ^^^ 12352)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 12352) (c4 := 448) (by decide) (by decide) ht25 hs5_a4 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt5_a4 : exactVal env M₀ t_682 = some (.int ((swizInvNat (a4 ^^^ 12352) &&& 255 : Nat) : ℤ)) := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 ^^^ 12352); omega) (by decide) hs5_a4
  have hcd5_a4 := exactVal_branchCond ht25 hfw5_a4 hpt5_a4 htid
  have hp5_a4 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 ^^^ 12352)) 8; have := swizInvNat_lt_512 (a4 ^^^ 12352); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs5_a4)
  have hH_a4 := hhalf 4 (Or.inr rfl) t_625 t_634 t_643 t_653 t_663 t_673 t_683 t_633 t_642 t_652 t_662 t_672 t_682 t_631 t_640 t_650 t_660 t_670 t_680 d2 d3
    hcd0_a4 hcd1_a4 hcd2_a4 hcd3_a4 hcd4_a4 hcd5_a4 hpt0_a4 hpt1_a4 hpt2_a4 hpt3_a4 hpt4_a4 hpt5_a4 hp0_a4 hp1_a4 hp2_a4 hp3_a4 hp4_a4 hp5_a4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, add_zero]; omega) (by simp only [beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, add_zero]; omega)
  exact exactVal_pack_b64 hH_a0 hH_a4 (by intro x y h; cases h.1)


set_option maxHeartbeats 800000 in
/-- Decodes `w_j.guard` and `w_j.elem.indicesAt` at `cutIterEnv cuts L cid t none 0`. -/
private theorem decode_write_guard_and_idx {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t j : Nat}
    (cf : ConvFacts L M₀ sz i)
    (hgrid : InGrid L 256 cid t) (hj : j < 8)
    (hguard : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (summary.writes[j]'(by simp [summary]; omega)).guard)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env) :
    let b0 : Fin sz.B := ⟨cid.y, by rw [← cf.hgrid_y]; exact hgrid.2.1⟩
    exactVal env M₀ t_25 = some (.int 1) ∧
    64 * cid.x + writeRowOff j + t / 8 < sz.seqlen_q b0 ∧
    writeColOff j + (t % 8) * 8 + 3 < sz.D ∧
    (summary.writes[j]'(by simp [summary]; omega)).elem.indicesAt (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), ((64 * cid.x + writeRowOff j + t / 8 : Nat) : ℤ),
            (cid.z : ℤ), ((writeColOff j + (t % 8) * 8 : Nat) : ℤ)] := by
  set envW := cutIterEnv cuts L cid t none 0
  set b0 : Fin sz.B := ⟨cid.y, by rw [← cf.hgrid_y]; exact hgrid.2.1⟩
  have hcy_lt : cid.y < sz.B := by rw [← cf.hgrid_y]; exact hgrid.2.1
  have hcz_lt : cid.z < sz.H := by rw [← cf.hgrid_z]; exact hgrid.2.2.1
  have hB_lt := cf.hB_lt; have hH_lt := cf.hH_lt; have hD_bnds := cf.hD_bounds
  have ht_lt : t < 256 := hgrid.2.2.2
  have hcx_lt : 64 * cid.x < 2 ^ 31 := by
    have hgx : cid.x < (seqqOf L + 63) / 64 := by rw [← cf.hgrid_x]; exact hgrid.1
    have hsr := cf.hseqq_rnd; omega
  have htidW : envW .tid = some (.int t) := by simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcxW : envW (.sreg .ctaidX) = some (.int cid.x) := by simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcyW : envW (.sreg .ctaidY) = some (.int cid.y) := by simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hczW : envW (.sreg .ctaidZ) = some (.int cid.z) := by simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hpW : ∀ off w v, MemRead.load L.param off w = some v → envW (.param off w) = some v := fun off w v hl => by
    simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv, hl]
  -- Evaluate `t_12, t_24, t_25, t_26, t_27, t_28, t_30, t_31, t_114, t_194` in `envW`!
  have ht12W : exactVal envW M₀ t_12 = some (.int ((64 * cid.x : ℕ) : ℤ)) := by
    refine exactVal_app2_int rfl (by rw [exactVal_var, hcxW]) (exactVal_const _ _ _) ?_
    dsimp only [Fn2.eval, Width.bits]; norm_num
    rw [show (cid.x : ℤ) * 64 = ((64 * cid.x : ℕ) : ℤ) by push_cast; ring]
    exact Int.emod_eq_of_lt (by positivity) (by omega)
  have ht24W : exactVal envW M₀ t_24 = some (.int (sz.seqlen_q b0 : ℤ)) := by
    by_cases hcu : cuPtrOf L = 0
    · have hne : exactVal envW M₀ (.app2 (.setp .ne { basic := .s, width := .w64 }) (.var (.param 224 .w64)) (.const 0)) = some (.int 0) := by
        refine exactVal_app2_int rfl (by rw [exactVal_var, hpW _ _ _ cf.hload_224]) (exactVal_const _ _ _) ?_
        dsimp only [Fn2.eval, Cmp.eval, ITy.read]; simp [hcu, toSigned]
      rw [t_24, exactVal_selp_false hne (by decide), exactVal_var, hpW _ _ _ cf.hload_180, (cf.hcu_zero hcu) b0]
    · obtain ⟨_, hcu_mem, hcu_b⟩ := cf.hcu_nz hcu
      obtain ⟨c0, c1, hc0_l, hc1_l, hc01, hc1_31, _, hdiff, _⟩ := hcu_b b0
      have hne : exactVal envW M₀ (.app2 (.setp .ne { basic := .s, width := .w64 }) (.var (.param 224 .w64)) (.const 0)) = some (.int 1) := by
        refine exactVal_app2_int rfl (by rw [exactVal_var, hpW _ _ _ cf.hload_224]) (exactVal_const _ _ _) ?_
        dsimp only [Fn2.eval, Cmp.eval, ITy.read]; simp only [↓reduceIte]
        have hnz : toSigned .w64 (cuPtrOf L) ≠ toSigned .w64 0 := by
          have := cf.hcuPtr_rng; unfold toSigned; simp only [Width.bits, Int.reducePow]; split_ifs <;> omega
        simp [hnz]
      have ht2W : exactVal envW M₀ t_2 = some (.int 0) := by
        refine exactVal_app2_int rfl (by rw [exactVal_var, hpW _ _ _ cf.hload_224]) (exactVal_const _ _ _) ?_
        dsimp only [Fn2.eval, Cmp.eval, ITy.read]; simp only [↓reduceIte]
        have hnz : toSigned .w64 (cuPtrOf L) ≠ toSigned .w64 0 := by
          have := cf.hcuPtr_rng; unfold toSigned; simp only [Width.bits, Int.reducePow]; split_ifs <;> omega
        simp [hnz]
      have ht3W : exactVal envW M₀ t_3 = some (.int (cuPtrOf L + 4 * (cid.y : ℤ))) := by
        have hm : exactVal envW M₀ (.app2 (.mulWide { basic := .u, width := .w32 }) (.var (.sreg .ctaidY)) (.const 4)) =
            some (.int (4 * (cid.y : ℤ))) := by
          refine exactVal_app2_int rfl (by rw [exactVal_var, hcyW]) (exactVal_const _ _ _) ?_
          dsimp only [Fn2.eval, ITy.read]; simp only [reduceCtorEq, ↓reduceIte, Width.bits]
          congr 1; rw [show (cid.y : ℤ) * 4 = 4 * (cid.y : ℤ) by ring, Int.emod_eq_of_lt (by omega) (by omega)]
        have hadd := exactVal_add_s64_mod (by rw [exactVal_var, hpW _ _ _ cf.hload_224]) hm
        have hby : cid.y < sz.B := b0.isLt
        rwa [Int.emod_eq_of_lt (by have := cf.hcuPtr_rng; omega) (by omega)] at hadd
      have ht4W : exactVal envW M₀ t_4 = some (.int (c0 : ℤ)) := by
        rw [t_4, exactVal_initCell ht3W (by have := cf.hcuPtr_rng; omega)]
        simpa [b0, show cuPtrOf L + 4 * (cid.y : ℤ) = cuPtrOf L + 4 * (cid.y : ℕ) by rfl] using hc0_l
      have ht5W : exactVal envW M₀ t_5 = some (.int (c0 : ℤ)) := by rw [t_5, exactVal_selp_false ht2W (by decide), ht4W]
      have ht3p4 : exactVal envW M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) t_3 (.const 4)) =
          some (.int (cuPtrOf L + 4 * ((cid.y : ℕ) + 1 : ℕ))) := by
        have h := exactVal_add_b64_mod ht3W (exactVal_const envW M₀ 4)
        have hby : cid.y < sz.B := b0.isLt
        rw [show cuPtrOf L + 4 * (cid.y : ℤ) + 4 = cuPtrOf L + 4 * (((cid.y : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring,
            Int.emod_eq_of_lt (by have := cf.hcuPtr_rng; omega) (by omega)] at h
        exact h
      have hc1W : exactVal envW M₀ (.app1 (.initCell .w32) (.app2 (.ibin .add { basic := .b, width := .w64 }) t_3 (.const 4))) =
          some (.int (c1 : ℤ)) := by
        rw [exactVal_initCell ht3p4 (by have := cf.hcuPtr_rng; omega)]
        simpa [b0] using hc1_l
      rw [t_24, exactVal_selp_true hne]
      refine exactVal_app2_int rfl hc1W ht5W ?_
      dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [↓reduceIte]
      rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega),
          toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
      congr 1; simp only [Width.bits]
      rw [show (c1 : ℤ) - (c0 : ℤ) = ((c1 - c0 : ℕ) : ℤ) by omega, hdiff, Int.emod_eq_of_lt (by positivity) (by omega)]
  have hseq_lt31 : sz.seqlen_q b0 < 2 ^ 31 := by
    by_cases hcu : cuPtrOf L = 0
    · rw [(cf.hcu_zero hcu) b0]; exact cf.hseqq_lt
    · obtain ⟨_, _, hb⟩ := cf.hcu_nz hcu; obtain ⟨c0, c1, _, _, _, hc1_31, _, hdiff, _⟩ := hb b0; omega
  have ht25W : exactVal envW M₀ t_25 = some (.int (if (64 * cid.x < sz.seqlen_q b0) then 1 else 0)) := by
    have hle : exactVal envW M₀ (.app2 (.setp .le { basic := .s, width := .w32 }) t_24 t_12) =
        some (.int (if sz.seqlen_q b0 ≤ 64 * cid.x then 1 else 0)) := by
      refine exactVal_app2_int rfl ht24W ht12W ?_
      dsimp only [Fn2.eval, Cmp.eval, ITy.read]; simp only [↓reduceIte]
      rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega),
          toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
      simp only [Option.some.injEq, decide_eq_true_eq]; split_ifs <;> first | rfl | omega
    refine exactVal_app1_int rfl hle ?_
    by_cases h : 64 * cid.x < sz.seqlen_q b0 <;> simp [Fn1.eval, show (sz.seqlen_q b0 ≤ 64 * cid.x) ↔ ¬ (64 * cid.x < sz.seqlen_q b0) by omega, h]
  have ht26W : exactVal envW M₀ t_26 = some (.int ((t / 8 : ℕ) : ℤ)) := by
    have h := exactVal_shr_u32_c (env := envW) (M₀ := M₀) (x := .var .tid) (xv := t) (by rw [exactVal_var, htidW]) (k := 3) (by decide)
    rwa [Nat.shiftRight_eq_div_pow, show 2 ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)] at h
  have ht29W : exactVal envW M₀ t_29 = some (.int ((t * 8 : ℕ) : ℤ)) := by
    refine exactVal_app2_int rfl (by rw [exactVal_var, htidW]) (exactVal_const _ _ _) ?_
    dsimp only [Fn2.eval, Width.bits]; norm_num
    rw [show (t : ℤ) * 8 = ((t * 8 : ℕ) : ℤ) by push_cast; ring]; exact Int.emod_eq_of_lt (by positivity) (by omega)
  have ht30W : exactVal envW M₀ t_30 = some (.int (((t % 8) * 8 : ℕ) : ℤ)) := by
    refine exactVal_app2_int rfl ht29W (exactVal_const _ _ _) ?_
    dsimp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, Option.map]; simp only [reduceCtorEq, ↓reduceIte]
    congr 1
    have h1 : ((t * 8 : ℕ) : ℤ) % 2 ^ 32 = ((t * 8 : ℕ) : ℤ) := by omega
    have h2 : (56 : ℤ) % 2 ^ 32 = 56 := by decide
    have hbit : (t * 8) &&& 56 = (t % 8) * 8 := by
      have hall : ((List.range 256).all fun x => decide ((x * 8) &&& 56 = (x % 8) * 8)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall t (List.mem_range.mpr ht_lt))
    rw [h1, h2, Int.toNat_natCast, show (56 : ℤ).toNat = 56 from rfl, hbit]; omega
  have ht31W : exactVal envW M₀ t_31 = some (.int (if (t % 8) * 8 < sz.D then 1 else 0)) := by
    have hge : exactVal envW M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) t_30 (.var (.param 192 .w32))) =
        some (.int (if sz.D ≤ (t % 8) * 8 then 1 else 0)) := by
      refine exactVal_app2_int rfl ht30W (by rw [exactVal_var, hpW _ _ _ cf.hload_192]) ?_
      dsimp only [Fn2.eval, Cmp.eval, ITy.read]; simp only [↓reduceIte]
      rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega),
          toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
      simp only [Option.some.injEq, decide_eq_true_eq]; split_ifs <;> first | rfl | omega
    refine exactVal_app1_int rfl hge ?_
    by_cases h : (t % 8) * 8 < sz.D <;> simp [Fn1.eval, show (sz.D ≤ (t % 8) * 8) ↔ ¬ ((t % 8) * 8 < sz.D) by omega, h]
  have ht114W : exactVal envW M₀ t_114 = some (.int (if 64 + (t % 8) * 8 < sz.D then 1 else 0)) := by
    have hor : exactVal envW M₀ (.app2 (.ibin .or { basic := .b, width := .w32 }) t_30 (.const 64)) =
        some (.int ((64 + (t % 8) * 8 : ℕ) : ℤ)) := by
      refine exactVal_app2_int rfl ht30W (exactVal_const _ _ _) ?_
      dsimp only [Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, Option.map]; simp only [reduceCtorEq, ↓reduceIte]
      congr 1
      have h1 : (((t % 8) * 8 : ℕ) : ℤ) % 2 ^ 32 = (((t % 8) * 8 : ℕ) : ℤ) := by omega
      have h2 : (64 : ℤ) % 2 ^ 32 = 64 := by decide
      have hbit : ((t % 8) * 8) ||| 64 = 64 + (t % 8) * 8 := by
        have hall : ((List.range 8).all fun x => decide ((x * 8) ||| 64 = 64 + x * 8)) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp hall (t % 8) (List.mem_range.mpr (by omega)))
      rw [h1, h2, Int.toNat_natCast, show (64 : ℤ).toNat = 64 from rfl, hbit]; omega
    have hge : exactVal envW M₀ (.app2 (.setp .ge { basic := .s, width := .w32 })
        (.app2 (.ibin .or { basic := .b, width := .w32 }) t_30 (.const 64)) (.var (.param 192 .w32))) =
        some (.int (if sz.D ≤ 64 + (t % 8) * 8 then 1 else 0)) := by
      refine exactVal_app2_int rfl hor (by rw [exactVal_var, hpW _ _ _ cf.hload_192]) ?_
      dsimp only [Fn2.eval, Cmp.eval, ITy.read]; simp only [↓reduceIte]
      rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega),
          toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
      simp only [Option.some.injEq, decide_eq_true_eq]; split_ifs <;> first | rfl | omega
    refine exactVal_app1_int rfl hge ?_
    by_cases h : 64 + (t % 8) * 8 < sz.D <;> simp [Fn1.eval, show (sz.D ≤ 64 + (t % 8) * 8) ↔ ¬ (64 + (t % 8) * 8 < sz.D) by omega, h]
  -- Extract `64 * cid.x < sz.seqlen_q b0`, `64 * cid.x + writeRowOff j + t/8 < sz.seqlen_q b0`, and `writeColOff j + (t%8)*8 + 3 < sz.D` from `hguard`!
  have hguard_ex : exactVal envW M₀ (summary.writes[j]'(by simp [summary]; omega)).guard = some (.int 1) := by
    have hnm : noMathOps (summary.writes[j]'(by simp [summary]; omega)).guard = true := by
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | omega
    rw [exactVal, readExp_of_noMathOps hnm]; exact hguard
  have ht27W_val : ∃ d27 : ℤ, exactVal envW M₀ t_27 = some (.int d27) ∧
      (64 * cid.x < sz.seqlen_q b0 → d27 = ((sz.seqlen_q b0 - 64 * cid.x : ℕ) : ℤ)) := by
    refine ⟨((sz.seqlen_q b0 : ℤ) - (64 * cid.x : ℤ)) % 2 ^ 32, ?_, fun hlt => ?_⟩
    · refine exactVal_app2_int rfl ht24W ht12W ?_
      dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]; simp only [↓reduceIte, Width.bits]
      rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega),
          toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
      simp only [Option.some.injEq]; push_cast; rfl
    · rw [show (sz.seqlen_q b0 : ℤ) - (64 * cid.x : ℤ) = ((sz.seqlen_q b0 - 64 * cid.x : ℕ) : ℤ) by omega,
          Int.emod_eq_of_lt (by positivity) (by omega)]
  obtain ⟨d27, ht27W, hd27_pos⟩ := ht27W_val
  have ht34W : exactVal envW M₀ t_34 = some (.int ((t / 8 : ℕ) : ℤ)) :=
    exactVal_cvt_u32_to_u64 (by positivity) (by omega) ht26W
  have ht28W : ∃ b28 : Bool, exactVal envW M₀ t_28 = some (.int (if b28 then 1 else 0)) ∧
      (b28 = true → 64 * cid.x < sz.seqlen_q b0 ∧ 64 * cid.x + t / 8 < sz.seqlen_q b0) := by
    have hge : ∃ q : Bool, exactVal envW M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) t_26 t_27) = some (.int (if q then 1 else 0)) ∧
        (64 * cid.x < sz.seqlen_q b0 → q = decide (sz.seqlen_q b0 - 64 * cid.x ≤ t / 8)) := by
      refine ⟨decide (toSigned .w32 ((t / 8 : ℕ) : ℤ) ≥ toSigned .w32 d27),
        exactVal_app2_int rfl ht26W ht27W (by
          dsimp only [Fn2.eval, Cmp.eval, ITy.read]; simp only [↓reduceIte, decide_eq_true_eq]), fun hlt => ?_⟩
      rw [hd27_pos hlt, toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega),
          toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
      exact decide_eq_decide.mpr (by omega)
    obtain ⟨q, hq, hq_eq⟩ := hge
    have hnq : exactVal envW M₀ (.app1 .pnot (.app2 (.setp .ge { basic := .s, width := .w32 }) t_26 t_27)) = some (.int (if !q then 1 else 0)) :=
      exactVal_app1_int rfl hq (by cases q <;> rfl)
    refine ⟨decide (64 * cid.x < sz.seqlen_q b0) && !q, ?_, fun hb => ?_⟩
    · refine exactVal_app2_int rfl ht25W hnq ?_
      by_cases h : 64 * cid.x < sz.seqlen_q b0 <;> cases q <;> simp [h, Fn2.eval]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hb
      have h1 := hq_eq hb.1; rw [hb.2] at h1; simp at h1; omega
  obtain ⟨b28, ht28W_ev, hb28_imp⟩ := ht28W
  have ht194W : ∃ b194 : Bool, exactVal envW M₀ t_194 = some (.int (if b194 then 1 else 0)) ∧
      (b194 = true → 64 * cid.x < sz.seqlen_q b0 ∧ 64 * cid.x + 32 + t / 8 < sz.seqlen_q b0) := by
    have h34_32 := exactVal_cvt_u64_to_u32 (by positivity) (by omega) ht34W
    have hp32 := exactVal_add_s32_const (c := 32) (by omega) (by decide) h34_32
    have hge : ∃ q : Bool, exactVal envW M₀ (.app2 (.setp .ge { basic := .s, width := .w32 }) (.app2 (.ibin .add { basic := .s, width := .w32 }) (.app1 (.cvt false .w64 false .w32 .w32) t_34) (.const 32)) t_27) = some (.int (if q then 1 else 0)) ∧
        (64 * cid.x < sz.seqlen_q b0 → q = decide (sz.seqlen_q b0 - 64 * cid.x ≤ t / 8 + 32)) := by
      refine ⟨decide (toSigned .w32 ((t / 8 + 32 : ℕ) : ℤ) ≥ toSigned .w32 d27),
        exactVal_app2_int rfl hp32 ht27W (by
          dsimp only [Fn2.eval, Cmp.eval, ITy.read]; simp only [↓reduceIte, decide_eq_true_eq]), fun hlt => ?_⟩
      rw [hd27_pos hlt, toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega),
          toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
      exact decide_eq_decide.mpr (by omega)
    obtain ⟨q, hq, hq_eq⟩ := hge
    have hnq : exactVal envW M₀ (.app1 .pnot _) = some (.int (if !q then 1 else 0)) :=
      exactVal_app1_int rfl hq (by cases q <;> rfl)
    refine ⟨decide (64 * cid.x < sz.seqlen_q b0) && !q, ?_, fun hb => ?_⟩
    · refine exactVal_app2_int rfl ht25W hnq ?_
      by_cases h : 64 * cid.x < sz.seqlen_q b0 <;> cases q <;> simp [h, Fn2.eval]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hb
      have h1 := hq_eq hb.1; rw [hb.2] at h1; simp at h1; omega
  obtain ⟨b194, ht194W_ev, hb194_imp⟩ := ht194W
  have hguard_facts : 64 * cid.x < sz.seqlen_q b0 ∧
      64 * cid.x + writeRowOff j + t / 8 < sz.seqlen_q b0 ∧
      writeColOff j + (t % 8) * 8 + 3 < sz.D := by
    have hcomb : ∀ (a b : SymTerm) (ma mb : Bool),
        exactVal envW M₀ a = some (.int (if ma then 1 else 0)) →
        exactVal envW M₀ b = some (.int (if mb then 1 else 0)) →
        exactVal envW M₀ (.app2 (.pbin .and) a b) = some (.int 1) → ma = true ∧ mb = true := by
      intro a b ma mb ha hb h1
      have h2 := exactVal_app2_int (f := .pbin .and) rfl ha hb (z := if ma && mb then 1 else 0) (by cases ma <;> cases mb <;> rfl)
      rw [h2, Option.some.injEq, Val.int.injEq] at h1
      cases ma <;> cases mb <;> simp at h1 ⊢
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
    · obtain ⟨h1, h2⟩ := hcomb t_28 t_31 b28 (decide ((t % 8) * 8 < sz.D)) ht28W_ev (by simpa using ht31W) hguard_ex
      have ⟨ha, hb⟩ := hb28_imp h1; simp only [decide_eq_true_eq] at h2
      exact ⟨ha, by simpa [writeRowOff] using hb, by simp [writeColOff]; omega⟩
    · obtain ⟨h1, h2⟩ := hcomb t_28 t_31 b28 (decide ((t % 8) * 8 < sz.D)) ht28W_ev (by simpa using ht31W) hguard_ex
      have ⟨ha, hb⟩ := hb28_imp h1; simp only [decide_eq_true_eq] at h2
      exact ⟨ha, by simpa [writeRowOff] using hb, by simp [writeColOff]; omega⟩
    · obtain ⟨h1, h2⟩ := hcomb t_28 t_114 b28 (decide (64 + (t % 8) * 8 < sz.D)) ht28W_ev (by simpa using ht114W) hguard_ex
      have ⟨ha, hb⟩ := hb28_imp h1; simp only [decide_eq_true_eq] at h2
      exact ⟨ha, by simpa [writeRowOff] using hb, by simp [writeColOff]; omega⟩
    · obtain ⟨h1, h2⟩ := hcomb t_28 t_114 b28 (decide (64 + (t % 8) * 8 < sz.D)) ht28W_ev (by simpa using ht114W) hguard_ex
      have ⟨ha, hb⟩ := hb28_imp h1; simp only [decide_eq_true_eq] at h2
      exact ⟨ha, by simpa [writeRowOff] using hb, by simp [writeColOff]; omega⟩
    · obtain ⟨h1, h2⟩ := hcomb t_194 t_31 b194 (decide ((t % 8) * 8 < sz.D)) ht194W_ev (by simpa using ht31W) hguard_ex
      have ⟨ha, hb⟩ := hb194_imp h1; simp only [decide_eq_true_eq] at h2
      exact ⟨ha, by simpa [writeRowOff] using hb, by simp [writeColOff]; omega⟩
    · obtain ⟨h1, h2⟩ := hcomb t_194 t_31 b194 (decide ((t % 8) * 8 < sz.D)) ht194W_ev (by simpa using ht31W) hguard_ex
      have ⟨ha, hb⟩ := hb194_imp h1; simp only [decide_eq_true_eq] at h2
      exact ⟨ha, by simpa [writeRowOff] using hb, by simp [writeColOff]; omega⟩
    · obtain ⟨h1, h2⟩ := hcomb t_194 t_114 b194 (decide (64 + (t % 8) * 8 < sz.D)) ht194W_ev (by simpa using ht114W) hguard_ex
      have ⟨ha, hb⟩ := hb194_imp h1; simp only [decide_eq_true_eq] at h2
      exact ⟨ha, by simpa [writeRowOff] using hb, by simp [writeColOff]; omega⟩
    · obtain ⟨h1, h2⟩ := hcomb t_194 t_114 b194 (decide (64 + (t % 8) * 8 < sz.D)) ht194W_ev (by simpa using ht114W) hguard_ex
      have ⟨ha, hb⟩ := hb194_imp h1; simp only [decide_eq_true_eq] at h2
      exact ⟨ha, by simpa [writeRowOff] using hb, by simp [writeColOff]; omega⟩
    · omega
  -- Transfer `t_25 = 1` from `envW` to `env`
  have ht25_env : exactVal env M₀ t_25 = some (.int 1) := by
    have ht25W1 : exactVal envW M₀ t_25 = some (.int 1) := by simpa [hguard_facts.1] using ht25W
    have heq : t_25.evalVal env M₀ = t_25.evalVal envW M₀ := by
      rw [hbase.toCtaAgree.evalVal_eq rfl]
      exact evalVal_eq_of_noLocalVars ((EnvGlobalAgree.refl envW).envAt 0 t 0) rfl
    rw [exactVal, readExp_of_noMathOps rfl, heq]; rw [exactVal, readExp_of_noMathOps rfl] at ht25W1; exact ht25W1
  -- Evaluate write indices `t_35, t_196, t_39, t_77, t_116, t_155` in `envW`!
  have ht33W : exactVal envW M₀ t_33 = some (.int ((64 * cid.x : ℕ) : ℤ)) := by
    have h := exactVal_mulLo_s64_mod (by rw [exactVal_var, hcxW]) (exactVal_const envW M₀ 64)
    rwa [show (cid.x : ℤ) * 64 = ((64 * cid.x : ℕ) : ℤ) by push_cast; ring, Int.emod_eq_of_lt (by positivity) (by omega)] at h
  have ht35W : evalInt envW M₀ t_35 = some ((64 * cid.x + t / 8 : ℕ) : ℤ) := by
    have h := exactVal_add_s64_mod ht33W ht34W
    rw [show ((64 * cid.x : ℕ) : ℤ) + ((t / 8 : ℕ) : ℤ) = ((64 * cid.x + t / 8 : ℕ) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (by positivity) (by omega)] at h
    exact evalInt_of_exactVal_noMath rfl h
  have ht196W : evalInt envW M₀ t_196 = some ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) := by
    have h1 := exactVal_add_s64_mod (exactVal_const envW M₀ 32) ht33W
    have h2 := exactVal_add_s64_mod h1 ht34W
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod,
        show (32 : ℤ) + ((64 * cid.x : ℕ) : ℤ) + ((t / 8 : ℕ) : ℤ) = ((64 * cid.x + 32 + t / 8 : ℕ) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (by positivity) (by omega)] at h2
    exact evalInt_of_exactVal_noMath rfl h2
  have ht37W : exactVal envW M₀ t_37 = some (.int (((t % 8) * 8 : ℕ) : ℤ)) :=
    exactVal_cvt_u32_to_u64 (by positivity) (by omega) ht30W
  -- Key cancellation: `t_36 + t_38 ≡ 0 (mod 2^64)` unconditionally in both varlen and non-varlen!
  have ht36_t38 : ∃ X : ℤ, exactVal envW M₀ t_36 = some (.int ((-X) % 2 ^ 64)) ∧ exactVal envW M₀ t_38 = some (.int (X % 2 ^ 64)) := by
    by_cases hcu : cuPtrOf L = 0
    · have ht2W : exactVal envW M₀ t_2 = some (.int 1) := by
        refine exactVal_app2_int rfl (by rw [exactVal_var, hpW _ _ _ cf.hload_224]) (exactVal_const _ _ _) ?_
        dsimp only [Fn2.eval, Cmp.eval, ITy.read]; simp [hcu, toSigned]
      have hnt2 : exactVal envW M₀ (.app1 .pnot t_2) = some (.int 0) := exactVal_app1_int rfl ht2W rfl
      have ht5W : exactVal envW M₀ t_5 = some (.int 4294967295) := by rw [t_5, exactVal_selp_true ht2W]; exact exactVal_const _ _ _
      have ht6W : exactVal envW M₀ t_6 = some (.int 0) :=
        exactVal_app2_int rfl ht5W (exactVal_const _ _ _) (by decide)
      have ht9W : exactVal envW M₀ t_9 = some (.int (cid.y : ℤ)) := exactVal_cvt_u32_to_u64 (by omega) (by omega) (by rw [exactVal_var, hcyW])
      refine ⟨(cid.y : ℤ) * p552Of L, ?_, ?_⟩
      · have hs : exactVal envW M₀ (SymTerm.app3 .selp (.app1 .pnot t_2)
            (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param 576 .w64)) (.app1 (.cvt true .w32 false .w64 .w64) t_4))
            (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.sreg .ctaidY)) (.var (.param 552 .w64)))) = some (.int (((cid.y : ℤ) * p552Of L) % 2 ^ 64)) := by
          rw [exactVal_selp_false hnt2 (by decide)]
          exact exactVal_mulLo_s64_mod (by rw [exactVal_var, hcyW]) (by rw [exactVal_var, hpW _ _ _ cf.hload_552])
        have h := exactVal_mulLo_s64_mod hs (exactVal_const envW M₀ (-1))
        unfold t_36; rw [h]; congr 2
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; congr 1; ring
      · rw [t_38, exactVal_selp_false ht6W (by decide)]
        have h := exactVal_mulLo_s64_mod (by rw [exactVal_var, hpW _ _ _ cf.hload_552]) ht9W
        convert h using 2; congr 1; congr 1; ring
    · obtain ⟨_, hcu_mem, hcu_b⟩ := cf.hcu_nz hcu
      obtain ⟨c0, c1, hc0_l, _, hc01, hc1_31, _, _, _⟩ := hcu_b b0
      have ht2W : exactVal envW M₀ t_2 = some (.int 0) := by
        refine exactVal_app2_int rfl (by rw [exactVal_var, hpW _ _ _ cf.hload_224]) (exactVal_const _ _ _) ?_
        dsimp only [Fn2.eval, Cmp.eval, ITy.read]; simp only [↓reduceIte]
        have hnz : toSigned .w64 (cuPtrOf L) ≠ toSigned .w64 0 := by
          have := cf.hcuPtr_rng; unfold toSigned; simp only [Width.bits, Int.reducePow]; split_ifs <;> omega
        simp [hnz]
      have hnt2 : exactVal envW M₀ (.app1 .pnot t_2) = some (.int 1) := exactVal_app1_int rfl ht2W rfl
      have ht3W : exactVal envW M₀ t_3 = some (.int (cuPtrOf L + 4 * (cid.y : ℤ))) := by
        have hm : exactVal envW M₀ (.app2 (.mulWide { basic := .u, width := .w32 }) (.var (.sreg .ctaidY)) (.const 4)) =
            some (.int (4 * (cid.y : ℤ))) := by
          refine exactVal_app2_int rfl (by rw [exactVal_var, hcyW]) (exactVal_const _ _ _) ?_
          dsimp only [Fn2.eval, ITy.read]; simp only [reduceCtorEq, ↓reduceIte, Width.bits]
          congr 1; rw [show (cid.y : ℤ) * 4 = 4 * (cid.y : ℤ) by ring, Int.emod_eq_of_lt (by omega) (by omega)]
        have hadd := exactVal_add_s64_mod (by rw [exactVal_var, hpW _ _ _ cf.hload_224]) hm
        have hby : cid.y < sz.B := b0.isLt
        rwa [Int.emod_eq_of_lt (by have := cf.hcuPtr_rng; omega) (by omega)] at hadd
      have ht4W : exactVal envW M₀ t_4 = some (.int (c0 : ℤ)) := by
        rw [t_4, exactVal_initCell ht3W (by have := cf.hcuPtr_rng; omega)]
        simpa [b0, show cuPtrOf L + 4 * (cid.y : ℤ) = cuPtrOf L + 4 * (cid.y : ℕ) by rfl] using hc0_l
      have ht5W : exactVal envW M₀ t_5 = some (.int (c0 : ℤ)) := by rw [t_5, exactVal_selp_false ht2W (by decide), ht4W]
      have ht6W : exactVal envW M₀ t_6 = some (.int 1) := by
        refine exactVal_app2_int rfl ht5W (exactVal_const _ _ _) ?_
        dsimp only [Fn2.eval, Cmp.eval, ITy.read]; simp only [↓reduceIte]
        rw [toSigned_of_lt (w := .w32) (by simp [Width.bits]; omega)]
        have hne : (c0 : ℤ) ≠ toSigned .w32 4294967295 := by unfold toSigned; simp [Width.bits]
        simp [hne]
      have ht8W : exactVal envW M₀ t_8 = some (.int (c0 : ℤ)) := exactVal_cvt_u32_to_u64 (by omega) (by omega) ht5W
      have ht4c : exactVal envW M₀ (.app1 (.cvt true .w32 false .w64 .w64) t_4) = some (.int (c0 : ℤ)) :=
        exactVal_cvt_s32_to_u64 (by omega) (by omega) ht4W
      refine ⟨p576Of L * (c0 : ℤ), ?_, ?_⟩
      · have hs : exactVal envW M₀ (SymTerm.app3 .selp (.app1 .pnot t_2)
            (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param 576 .w64)) (.app1 (.cvt true .w32 false .w64 .w64) t_4))
            (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.sreg .ctaidY)) (.var (.param 552 .w64)))) = some (.int ((p576Of L * (c0 : ℤ)) % 2 ^ 64)) := by
          rw [exactVal_selp_true hnt2]
          exact exactVal_mulLo_s64_mod (by rw [exactVal_var, hpW _ _ _ cf.hload_576]) ht4c
        have h := exactVal_mulLo_s64_mod hs (exactVal_const envW M₀ (-1))
        unfold t_36; rw [h]; congr 2
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]; congr 1; ring
      · rw [t_38, exactVal_selp_true ht6W]
        exact exactVal_mulLo_s64_mod (by rw [exactVal_var, hpW _ _ _ cf.hload_576]) ht8W
  obtain ⟨X, ht36W, ht38W⟩ := ht36_t38
  have ht39W : evalInt envW M₀ t_39 = some (((t % 8) * 8 : ℕ) : ℤ) := by
    have h1 := exactVal_add_s64_mod ht36W ht37W
    have h2 := exactVal_add_s64_mod h1 ht38W
    have hmodL : ∀ a b : ℤ, (a % 2 ^ 64 + b) % 2 ^ 64 = (a + b) % 2 ^ 64 := fun a b => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have hmodR : ∀ a b : ℤ, (a + b % 2 ^ 64) % 2 ^ 64 = (a + b) % 2 ^ 64 := fun a b => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    simp only [hmodL, hmodR] at h2
    rw [show -X + (((t % 8) * 8 : ℕ) : ℤ) + X = (((t % 8) * 8 : ℕ) : ℤ) by ring,
        Int.emod_eq_of_lt (by positivity) (by omega)] at h2
    exact evalInt_of_exactVal_noMath rfl h2
  have hcolC : ∀ (c : ℕ), c < 128 →
      evalInt envW M₀ (.app2 (.ibin .add { basic := .s, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const (c : ℤ)) t_36) t_37) t_38) =
        some ((c + (t % 8) * 8 : ℕ) : ℤ) := by
    intro c hc
    have h1 := exactVal_add_s64_mod (exactVal_const envW M₀ (c : ℤ)) ht36W
    have h2 := exactVal_add_s64_mod h1 ht37W
    have h3 := exactVal_add_s64_mod h2 ht38W
    have hmodL : ∀ a b : ℤ, (a % 2 ^ 64 + b) % 2 ^ 64 = (a + b) % 2 ^ 64 := fun a b => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have hmodR : ∀ a b : ℤ, (a + b % 2 ^ 64) % 2 ^ 64 = (a + b) % 2 ^ 64 := fun a b => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    simp only [hmodL, hmodR] at h3
    rw [show (c : ℤ) + -X + (((t % 8) * 8 : ℕ) : ℤ) + X = ((c + (t % 8) * 8 : ℕ) : ℤ) by push_cast; ring,
        Int.emod_eq_of_lt (by positivity) (by omega)] at h3
    exact evalInt_of_exactVal_noMath rfl h3
  have ht77W : evalInt envW M₀ t_77 = some ((4 + (t % 8) * 8 : ℕ) : ℤ) := hcolC 4 (by decide)
  have ht116W : evalInt envW M₀ t_116 = some ((64 + (t % 8) * 8 : ℕ) : ℤ) := hcolC 64 (by decide)
  have ht155W : evalInt envW M₀ t_155 = some ((68 + (t % 8) * 8 : ℕ) : ℤ) := hcolC 68 (by decide)
  have hcy_ei : evalInt envW M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by simp [evalInt, SymTerm.evalVal, hcyW]
  have hcz_ei : evalInt envW M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by simp [evalInt, SymTerm.evalVal, hczW]
  refine ⟨ht25_env, hguard_facts.2.1, hguard_facts.2.2, ?_⟩
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
  · simp [summary, w_0, ViewElem.indicesAt, hcy_ei, hcz_ei, ht35W, ht39W, writeRowOff, writeColOff]
  · simp [summary, w_1, ViewElem.indicesAt, hcy_ei, hcz_ei, ht35W, ht77W, writeRowOff, writeColOff]
  · simp [summary, w_2, ViewElem.indicesAt, hcy_ei, hcz_ei, ht35W, ht116W, writeRowOff, writeColOff]
  · simp [summary, w_3, ViewElem.indicesAt, hcy_ei, hcz_ei, ht35W, ht155W, writeRowOff, writeColOff]
  · simp [summary, w_4, ViewElem.indicesAt, hcy_ei, hcz_ei, ht196W, ht39W, writeRowOff, writeColOff]
  · simp [summary, w_5, ViewElem.indicesAt, hcy_ei, hcz_ei, ht196W, ht77W, writeRowOff, writeColOff]
  · simp [summary, w_6, ViewElem.indicesAt, hcy_ei, hcz_ei, ht196W, ht116W, writeRowOff, writeColOff]
  · simp [summary, w_7, ViewElem.indicesAt, hcy_ei, hcz_ei, ht196W, ht155W, writeRowOff, writeColOff]
  · omega

/-- Main decoupled, release-clean functional correctness theorem for `flash_bwd_convert_dq_kernel` (`sm100_92dafa3090`). -/
theorem final_values :
    summary.AllFinalValues (memSpec (𝕜 := 𝕜)) := by
  intro j hj L M₀ sz s i cuts env _ hL hM _hdisj _hpre_mem hpre _hcuts cid t iter hgrid hiter hguard hbase hruns
    layout hlay view hview idx hidx
  have hj8 : j < 8 := by simpa [summary] using hj
  have cf := extract_convFacts hL hM (Nat.zero_lt_of_lt hgrid.1) (by have := hgrid.2.1; omega : 0 < L.nctaid.y) hpre
  have hw_meta : (summary.writes[j]'hj).loop = none ∧
      (summary.writes[j]'hj).elem.view = 0 ∧
      (summary.writes[j]'hj).span = 4 := by
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | exact ⟨rfl, rfl, rfl⟩ | omega
  have hiter0 : iter = 0 := by rw [hw_meta.1] at hiter; exact hiter
  subst hiter0
  rw [hw_meta.1] at hguard hbase hidx
  obtain ⟨ht25, hrow_in, hcol3_in, hidx_eq⟩ := decode_write_guard_and_idx cf hgrid hj8 hguard hbase
  rw [hidx_eq] at hidx; cases hidx
  dsimp only [MemSpec.of, memSpec, flash_bwd_convert_dq_kernel_spec, Spec.TensorLayout.withAllocation] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  rw [hw_meta.2.1] at hview
  dsimp only [List.getElem?_cons_zero] at hview
  injection hview with hview_eq; subst hview_eq
  let b0 : Fin sz.B := ⟨cid.y, by rw [← cf.hgrid_y]; exact hgrid.2.1⟩
  let i0 : Fin (sz.seqlen_q b0) := ⟨64 * cid.x + writeRowOff j + t / 8, hrow_in⟩
  let h0 : Fin sz.H := ⟨cid.z, by rw [← cf.hgrid_z]; exact hgrid.2.2.1⟩
  let d0 : Fin sz.D := ⟨writeColOff j + (t % 8) * 8 + 0, by omega⟩
  let d1 : Fin sz.D := ⟨writeColOff j + (t % 8) * 8 + 1, by omega⟩
  let d2 : Fin sz.D := ⟨writeColOff j + (t % 8) * 8 + 2, by omega⟩
  let d3 : Fin sz.D := ⟨writeColOff j + (t % 8) * 8 + 3, by omega⟩
  let val (d : Fin sz.D) : Val 𝕜 :=
    .num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b0 i0 h0 d : 𝕜) : ExtReal 𝕜)
  have hpv : exactVal env M₀ (summary.writes[j]'hj).value =
      some (.pair (.pair (val d0) (val d1)) (.pair (val d2) (val d3))) := by
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
    · exact eval_w0_val (s := s) cf hL hgrid hbase hruns ht25 rfl (by simp [i0, writeRowOff]) rfl (by simp [d0, writeColOff]; try omega) (by simp [d1, writeColOff]; try omega) (by simp [d2, writeColOff]; try omega) (by simp [d3, writeColOff]; try omega)
    · exact eval_w1_val (s := s) cf hL hgrid hbase hruns ht25 rfl (by simp [i0, writeRowOff]) rfl (by simp [d0, writeColOff]; try omega) (by simp [d1, writeColOff]; try omega) (by simp [d2, writeColOff]; try omega) (by simp [d3, writeColOff]; try omega)
    · exact eval_w2_val (s := s) cf hL hgrid hbase hruns ht25 rfl (by simp [i0, writeRowOff]) rfl (by simp [d0, writeColOff]; try omega) (by simp [d1, writeColOff]; try omega) (by simp [d2, writeColOff]; try omega) (by simp [d3, writeColOff]; try omega)
    · exact eval_w3_val (s := s) cf hL hgrid hbase hruns ht25 rfl (by simp [i0, writeRowOff]) rfl (by simp [d0, writeColOff]; try omega) (by simp [d1, writeColOff]; try omega) (by simp [d2, writeColOff]; try omega) (by simp [d3, writeColOff]; try omega)
    · exact eval_w4_val (s := s) cf hL hgrid hbase hruns ht25 rfl (by simp [i0, writeRowOff]) rfl (by simp [d0, writeColOff]; try omega) (by simp [d1, writeColOff]; try omega) (by simp [d2, writeColOff]; try omega) (by simp [d3, writeColOff]; try omega)
    · exact eval_w5_val (s := s) cf hL hgrid hbase hruns ht25 rfl (by simp [i0, writeRowOff]) rfl (by simp [d0, writeColOff]; try omega) (by simp [d1, writeColOff]; try omega) (by simp [d2, writeColOff]; try omega) (by simp [d3, writeColOff]; try omega)
    · exact eval_w6_val (s := s) cf hL hgrid hbase hruns ht25 rfl (by simp [i0, writeRowOff]) rfl (by simp [d0, writeColOff]; try omega) (by simp [d1, writeColOff]; try omega) (by simp [d2, writeColOff]; try omega) (by simp [d3, writeColOff]; try omega)
    · exact eval_w7_val (s := s) cf hL hgrid hbase hruns ht25 rfl (by simp [i0, writeRowOff]) rfl (by simp [d0, writeColOff]; try omega) (by simp [d1, writeColOff]; try omega) (by simp [d2, writeColOff]; try omega) (by simp [d3, writeColOff]; try omega)
    · omega
  refine ⟨_, hpv, ?_⟩
  intro k hk e he
  rw [hw_meta.2.2] at hk ⊢
  have htarget_bf16 : ∀ (offExpr : Layout.Expr) (p : ℤ) (target : SrcType),
      eval binding params L M₀ (Layout.Expr.var "params.dq_ptr" + offExpr) = some (.pointer p target) →
      target = .float .bf16 := by
    intro offExpr p target hev
    dsimp only [Spec.Lowering.eval] at hev
    cases h1 : srcVar binding params L "params.dq_ptr" with
    | none => simp [h1] at hev
    | some v1 =>
      rw [h1] at hev
      cases h2 : eval binding params L M₀ offExpr with
      | none => simp [h2] at hev
      | some v2 =>
        rw [h2] at hev
        have hv1 : ∃ p0, v1 = .pointer p0 (.float .bf16) := by
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at h1
          cases hm : MemRead.intAt? L.param 480 .w64 with
          | none => simp [hm] at h1
          | some z => simp [hm] at h1; exact ⟨z, h1.symm⟩
        obtain ⟨p0, rfl⟩ := hv1
        cases v2 with
        | int off => simp [SrcValue.add, SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.fp32, Spec.Numerics.FloatFormat.bf16] at hev; exact hev.2.symm
        | _ => simp [SrcValue.add] at hev
  rcases e with ⟨be, ie, he', de, ⟨⟩⟩
  dsimp only [bumpLast, Shape.Index.toInts] at he
  injection he with hbe_eq he
  injection he with hie_eq he
  injection he with hhe_eq he
  injection he with hde_eq _
  have hbe : be = b0 := Fin.ext (by simp [b0]; omega)
  subst hbe
  have hie : ie = i0 := Fin.ext (by simp [i0]; omega)
  subst hie
  have hhe : he' = h0 := Fin.ext (by simp [h0]; omega)
  subst hhe
  rcases k with _ | _ | _ | _ | k
  · have hde : de = d0 := Fin.ext (by simp [d0]; omega); subst hde
    refine ⟨val d0, by simp [valElementOf_span4], fun f_l _ p target hev => ?_⟩
    dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_bwd_convert_dq_kernel_spec,
      Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
      Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, val] at hev ⊢
    rw [htarget_bf16 _ p target hev, Spec.Lowering.srcValue_real]; exact srcValue_same_float_num rfl
  · have hde : de = d1 := Fin.ext (by simp [d1]; omega); subst hde
    refine ⟨val d1, by simp [valElementOf_span4], fun f_l _ p target hev => ?_⟩
    dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_bwd_convert_dq_kernel_spec,
      Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
      Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, val] at hev ⊢
    rw [htarget_bf16 _ p target hev, Spec.Lowering.srcValue_real]; exact srcValue_same_float_num rfl
  · have hde : de = d2 := Fin.ext (by simp [d2]; omega); subst hde
    refine ⟨val d2, by simp [valElementOf_span4], fun f_l _ p target hev => ?_⟩
    dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_bwd_convert_dq_kernel_spec,
      Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
      Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, val] at hev ⊢
    rw [htarget_bf16 _ p target hev, Spec.Lowering.srcValue_real]; exact srcValue_same_float_num rfl
  · have hde : de = d3 := Fin.ext (by simp [d3]; omega); subst hde
    refine ⟨val d3, by simp [valElementOf_span4], fun f_l _ p target hev => ?_⟩
    dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_bwd_convert_dq_kernel_spec,
      Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
      Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, val] at hev ⊢
    rw [htarget_bf16 _ p target hev, Spec.Lowering.srcValue_real]; exact srcValue_same_float_num rfl
  · omega

end Helpers

#print axioms final_values

end FA_2.flash_bwd_convert_dq_kernel.sm100_92dafa3090.Functional
