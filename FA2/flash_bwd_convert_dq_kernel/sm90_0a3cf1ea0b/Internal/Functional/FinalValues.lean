import FA2.flash_bwd_convert_dq_kernel.sm90_0a3cf1ea0b.Internal.Structural.Structural
import FA2.flash_bwd_convert_dq_kernel.sm90_0a3cf1ea0b.Internal.Numerics.Summary
import Reconstruct.FinalValue

/-!
# Standalone, Release-Clean Functional Proof (`FinalValues`) for `flash_bwd_convert_dq_kernel` (`0a3cf1ea0b`)

Pure `ProofCore`-only (zero `Check`, zero `ErrorBound`, zero SMT, zero `sorryAx`, zero `native_decide`)
functional correctness proof establishing that all 8 global stores of `flash_bwd_convert_dq_kernel`
(`0a3cf1ea0b`) evaluate in exact PTX semantics (`exactVal`) to `(flash_bwd_convert_dq_kernel_spec).f_math`:

`dq[b, i, h, d] = scale_softmax_rp_dropout * ∑ s : Fin Nsplit, dq_accum[s, b, i, h, d]`.

Reuses `Structural.all_structural` (`view_forms`, `writes_land`, `read_events_land`) directly to
extract exact `M₀.load` tensor entries without duplicating address arithmetic.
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
  (flash_bwd_convert_dq_kernel_spec)

namespace FA_2.flash_bwd_convert_dq_kernel.«0a3cf1ea0b».Functional

open FA_2.flash_bwd_convert_dq_kernel.«0a3cf1ea0b»

/-! ## 1. Pure Finite Swizzle & `dq_accum` Read/Write Bijection (Kernel-Checked `by decide`) -/

private def u32Mask (x : ℤ) : ℤ := x % 2 ^ 32
private def u64Mask (x : ℤ) : ℤ := x % 2 ^ 64

private def t49Val (tid : Nat) : Nat :=
  let t47 := ((tid / 8) <<< 6) &&& 448
  let t48 := (tid &&& 7) <<< 3
  ((((t47 ||| (t48 &&& 56)) ^^^ (t47 >>> 3)) ||| ((tid >>> 6) <<< 9))) <<< 1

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

/-- Producer `(site, p')` maps to the pair of `Structural.summary.reads` indices `((q_lo, g_lo), (q_hi, g_hi))`
packed by `cvt.rn.bf16x2.f32` (`lo` in lane 0, `hi` in lane 1). -/
private def prodQG (site p' : Nat) : (Nat × Nat) × (Nat × Nat) :=
  match site, p' with
  | 319, 0 => ((0, 0), (1, 0))
  | 319, _ => ((2, 0), (3, 0))
  | 323, 0 => ((0, 1), (1, 1))
  | 323, _ => ((2, 1), (3, 1))
  | 325, 0 => ((4, 0), (5, 0))
  | 325, _ => ((6, 0), (7, 0))
  | 327, 0 => ((4, 1), (5, 1))
  | 327, _ => ((6, 1), (7, 1))
  | 329, 0 => ((0, 2), (1, 2))
  | 329, _ => ((2, 2), (3, 2))
  | 331, 0 => ((0, 3), (1, 3))
  | 331, _ => ((2, 3), (3, 3))
  | 333, 0 => ((4, 2), (5, 2))
  | 333, _ => ((6, 2), (7, 2))
  | _,   0 => ((4, 3), (5, 3))
  | _,   _ => ((6, 3), (7, 3))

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

private def checkFd8Half (p add4 tid : Nat) : Bool :=
  let a := t49Val tid + p * 8 + add4
  let m0 := swizBranchHit a a 0 576
  let m1 := swizBranchHit a (a ^^^ 64) 64 448
  let wRow := tid / 8
  let wCol := (tid % 8) * 8 + p * 4 + (if add4 == 0 then 0 else 2)
  let s0 := swizInvNat a
  let s1 := swizInvNat (a ^^^ 64)
  (m0 != m1) &&
  if m0 then
    let ((ql, gl), (qh, gh)) := prodQG 319 ((s0 >>> 8) &&& 1)
    let pt := s0 &&& 255
    decide (pt < 256 ∧ readRowBase ql pt = wRow ∧ readColVal ql gl pt = wCol ∧
            readRowBase qh pt = wRow ∧ readColVal qh gh pt = wCol + 1)
  else
    let ((ql, gl), (qh, gh)) := prodQG 323 ((s1 >>> 8) &&& 1)
    let pt := s1 &&& 255
    decide (pt < 256 ∧ readRowBase ql pt = wRow ∧ readColVal ql gl pt = wCol ∧
            readRowBase qh pt = wRow ∧ readColVal qh gh pt = wCol + 1)

private def checkFd11Half (p add4 tid : Nat) : Bool :=
  let a := t49Val tid + 8192 + p * 8 + add4
  let m0 := swizBranchHit a (a - 8192) 8192 576
  let m1 := swizBranchHit a (a ^^^ 8256) 8256 448
  let wRow := tid / 8
  let wCol := 64 + (tid % 8) * 8 + p * 4 + (if add4 == 0 then 0 else 2)
  let s0 := swizInvNat (a - 8192)
  let s1 := swizInvNat (a ^^^ 8256)
  decide (8192 ≤ a) && (m0 != m1) &&
  if m0 then
    let ((ql, gl), (qh, gh)) := prodQG 329 ((s0 >>> 8) &&& 1)
    let pt := s0 &&& 255
    decide (pt < 256 ∧ readRowBase ql pt = wRow ∧ readColVal ql gl pt = wCol ∧
            readRowBase qh pt = wRow ∧ readColVal qh gh pt = wCol + 1)
  else
    let ((ql, gl), (qh, gh)) := prodQG 331 ((s1 >>> 8) &&& 1)
    let pt := s1 &&& 255
    decide (pt < 256 ∧ readRowBase ql pt = wRow ∧ readColVal ql gl pt = wCol ∧
            readRowBase qh pt = wRow ∧ readColVal qh gh pt = wCol + 1)

private def subU64Nat (a c : Nat) : Nat :=
  if c ≤ a then a - c else (2 ^ 64 + a - c) % 2 ^ 64

private def checkFd14Half (p0 p1 add4 tid : Nat) : Bool :=
  let a := t49Val tid + p0 * 8 + 4096 + p1 * 8192 + add4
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
  (m0 && !m1 && !m2 && !m3 && !m4 && !m5 && checkHit 325 (swizInvNat (x0 % 2 ^ 32))) ||
  (!m0 && m1 && !m2 && !m3 && !m4 && !m5 && checkHit 327 (swizInvNat x1)) ||
  (!m0 && !m1 && m2 && !m3 && !m4 && !m5 && checkHit 329 (swizInvNat (x2 % 2 ^ 32))) ||
  (!m0 && !m1 && !m2 && m3 && !m4 && !m5 && checkHit 331 (swizInvNat x3)) ||
  (!m0 && !m1 && !m2 && !m3 && m4 && !m5 && checkHit 333 (swizInvNat (x4 % 2 ^ 32))) ||
  (!m0 && !m1 && !m2 && !m3 && !m4 && m5 && checkHit 335 (swizInvNat x5))

private theorem fd8_check_all :
    ((List.range 2).all fun p =>
      ([0, 4].all fun add4 =>
        (List.range 256).all fun tid => checkFd8Half p add4 tid)) = true := by decide

private theorem fd11_check_all :
    ((List.range 2).all fun p =>
      ([0, 4].all fun add4 =>
        (List.range 256).all fun tid => checkFd11Half p add4 tid)) = true := by decide

private theorem fd14_check_all :
    ((List.range 2).all fun p0 =>
      (List.range 2).all fun p1 =>
        ([0, 4].all fun add4 =>
          (List.range 256).all fun tid => checkFd14Half p0 p1 add4 tid)) = true := by decide

private theorem t49_lt : ((List.range 256).all fun tid => decide (t49Val tid < 4096)) = true := by decide

/-! ## 2. General Exact-Value Integer & Bitwise Combinators -/

section Helpers
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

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

private theorem toSigned_of_lt {w : Width} {x : ℤ} (hx : x < 2 ^ (w.bits - 1)) :
    toSigned w x = x := by
  unfold toSigned
  split_ifs with h
  · omega
  · rfl

private theorem evalInt_add_s64_part128 {env1 env2 : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {base : SymTerm} {pv : Var} {p : Nat} {a0 : ℤ}
    (hnm : noMathOps base = true)
    (heq : base.evalVal env1 M₀ = base.evalVal env2 M₀)
    (hbase : evalInt env2 M₀ base = some a0)
    (hpv : env1 pv = some (.int (p : ℤ)))
    (hp_lt : p < 4) :
    exactVal env1 M₀ (.app2 (.ibin .add { basic := .s, width := .w64 }) base
      (.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (.var pv) (.const 128))) =
      some (.int ((a0 + 128 * (p : ℤ)) % 2 ^ 64)) := by
  have hb1 : exactVal env1 M₀ base = some (.int a0) := by
    rw [exactVal, readExp_of_noMathOps hnm, heq]
    exact evalVal_of_evalInt hbase
  have hmul : exactVal env1 M₀ (.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (.var pv) (.const 128)) =
      some (.int (128 * (p : ℤ))) := by
    refine exactVal_app2_int rfl (by rw [exactVal_var, hpv]) (exactVal_const _ _ _) ?_
    dsimp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map]
    simp only [reduceCtorEq, ↓reduceIte]
    congr 1; omega
  refine exactVal_app2_int rfl hb1 hmul ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]
  simp only [↓reduceIte, Width.bits]
  have hts_mod : ∀ x : ℤ, toSigned .w64 x % 2 ^ 64 = x % 2 ^ 64 := by
    intro x; unfold toSigned; split_ifs
    · rw [show x - 2 ^ Width.w64.bits = x + (-1) * 2 ^ 64 by simp [Width.bits]; ring,
          Int.add_mul_emod_self_right]
    · rfl
  congr 1
  rw [Int.add_emod, hts_mod, hts_mod, ← Int.add_emod]

private theorem evalInt_add_b64_const {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {base : SymTerm} {a0 c : ℤ}
    (hbase : evalInt env M₀ base = some a0) (hc0 : 0 ≤ c) (hclt : c < 2 ^ 64) :
    evalInt env M₀ (.app2 (.ibin .add { basic := .b, width := .w64 }) base (.const c)) =
      some ((a0 + c) % 2 ^ 64) := by
  rw [evalInt_add64 (bas := .b) hbase (evalInt_const env M₀ c)]

private def noPartIndex : SymTerm → Bool
  | .var (.partIndex _ _) => false
  | .app1 _ a => noPartIndex a
  | .app2 _ a b => noPartIndex a && noPartIndex b
  | .app3 _ a b c => noPartIndex a && noPartIndex b && noPartIndex c
  | _ => true

private theorem envAtIndices_eq_envAt_of_not_partIndex (env : Var → Option (Val 𝕜))
    (d : ℕ) (t k : ℤ) (s0 p0 : ℕ) (z : ℤ) (v : Var)
    (hv : match v with | .partIndex _ _ => False | _ => True) :
    envAtIndices env d t k [.partIndex s0 p0] [z] v = envAt env d t k v := by
  simp only [envAtIndices, List.zip_cons_cons, List.zip_nil_right, List.lookup]
  have hne : (v == .partIndex s0 p0) = false := by
    cases v with
    | partIndex _ _ => exact False.elim hv
    | _ => rfl
  rw [hne]

private theorem fn2_evalVal_eq_of_env_eq {M₀ : Mem 𝕜} {env1 env2 : Var → Option (Val 𝕜)}
    (h : ∀ v, (match v with | .partIndex _ _ => False | _ => True) → env1 v = env2 v)
    (f : Fn2) (hf : isCallFn2 f = false) (u v : Val 𝕜) :
    f.evalVal env1 M₀ u v = f.evalVal env2 M₀ u v := by
  match f with
  | .readOf .. | .readIn .. | .carried .. => simp [isCallFn2] at hf
  | .initElem t w =>
    cases u <;> cases v <;> simp only [Fn2.evalVal]
    cases t with
    | tmap a' =>
      dsimp only [TensorRef.cell]
      rw [h (.tmapBase a') trivial, h (.tmapStride a' 1) trivial]
    | ptr p ss =>
      match ss with
      | [] =>
        dsimp only [TensorRef.cell]
        rw [h (.param p .w64) trivial]
      | [s₁, s₂] =>
        dsimp only [TensorRef.cell]
        rw [h (.param p .w64) trivial, h (.param s₁ .w32) trivial, h (.param s₂ .w32) trivial]
      | [_] | _ :: _ :: _ :: _ => rfl
  | .cutValue s w =>
    cases u <;> cases v <;> simp only [Fn2.evalVal]
    exact h (.cutAt s _ _) trivial
  | .ibin .. | .shl .. | .shr .. | .mulWide .. | .setp .. | .pbin .. | .pack ..
  | .addx2 .. | .fbin .. | .fsetp .. | .cvtPack .. | .cvtToF8x2 .. | .mmaAcc | .mmaSum
  | .real .. | .realCmp .. | .idxCons | .zbin .. | .zcmp .. | .tripsOf .. =>
    cases u <;> cases v <;> simp only [Fn2.evalVal]

private theorem evalVal_eq_of_noPartIndex {M₀ : Mem 𝕜} :
    ∀ {x : SymTerm} {env1 env2 : Var → Option (Val 𝕜)},
      (∀ v, (match v with | .partIndex _ _ => False | _ => True) → env1 v = env2 v) →
      noPartIndex x = true → hasCallTerm x = false →
      x.evalVal env1 M₀ = x.evalVal env2 M₀
  | .const _, _, _, _, _, _ => rfl
  | .unknown, _, _, _, _, _ => rfl
  | .var v, _, _, h, hn, _ => by
    cases v with
    | partIndex _ _ => simp [noPartIndex] at hn
    | _ => exact h _ trivial
  | .app1 f a, _, _, h, hn, hc => by
    simp only [noPartIndex, hasCallTerm] at hn hc
    simp only [SymTerm.evalVal, evalVal_eq_of_noPartIndex h hn hc]
  | .app2 f a b, env1, env2, h, hn, hc => by
    simp only [noPartIndex, hasCallTerm, Bool.and_eq_true, Bool.or_eq_false_iff] at hn hc
    simp only [SymTerm.evalVal, evalVal_eq_of_noPartIndex h hn.1 hc.1.2, evalVal_eq_of_noPartIndex h hn.2 hc.2]
    cases a.evalVal env2 M₀ <;> simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some]
    cases b.evalVal env2 M₀ <;> simp only [Option.bind_none, Option.bind_some]
    exact fn2_evalVal_eq_of_env_eq h f hc.1.1 _ _
  | .app3 f a b c, env1, env2, h, hn, hc => by
    match f with
    | .familyReadOf .. | .wgElemOf .. => simp [hasCallTerm] at hc
    | .reduce .msum k | .reduce .radd k =>
      simp only [noPartIndex, hasCallTerm, Bool.and_eq_true, Bool.or_eq_false_iff] at hn hc
      have ha := evalVal_eq_of_noPartIndex (M₀ := M₀) h hn.1.1 hc.1.1
      have hb := evalVal_eq_of_noPartIndex (M₀ := M₀) h hn.1.2 hc.1.2
      have hbody : ∀ z : ℤ,
          c.evalVal (fun v => if v == Var.bound k then some (.int z) else env1 v) M₀ =
          c.evalVal (fun v => if v == Var.bound k then some (.int z) else env2 v) M₀ := by
        intro z
        refine evalVal_eq_of_noPartIndex (M₀ := M₀) (fun v hv => ?_) hn.2 hc.2
        split_ifs
        · rfl
        · exact h v hv
      have hms : (fun u v => Fn2.mmaSum.evalVal env1 M₀ u v) = (fun u v => Fn2.mmaSum.evalVal env2 M₀ u v) := by
        funext u v; exact fn2_evalVal_eq_of_env_eq h .mmaSum rfl u v
      simp only [SymTerm.evalVal, ha, hb, hbody, hms]
    | .reduce .iadd _ | .reduce .imul _ | .reduce .imax _ | .reduce .imin _
    | .reduce .and _ | .reduce .or _ | .reduce .rmul _
    | .reduce .rmax _ | .reduce .rmin _
    | .selp | .bfe _ | .madLo _ | .madWide _ | .prmt | .ffma _ _ | .ffmaMix _ _ _ | .substHoles _ _ =>
      simp only [noPartIndex, hasCallTerm, Bool.and_eq_true, Bool.or_eq_false_iff] at hn hc
      simp only [SymTerm.evalVal, evalVal_eq_of_noPartIndex h hn.1.1 hc.1.1,
        evalVal_eq_of_noPartIndex h hn.1.2 hc.1.2, evalVal_eq_of_noPartIndex h hn.2 hc.2]

/-! ## 3. Generic O(1) Bitwise & Swizzle Evaluators (Zero AST Tree Blowup) -/

private theorem eval_t49_exact {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {tid : Nat}
    (htid : env .tid = some (.int tid)) (hlt : tid < 256) :
    exactVal env M₀ Numerics.t_49 = some (.int (t49Val tid : ℤ)) := by
  have hok : ((List.range 256).all fun t =>
      evalPureIntOver (fun v => if v == .tid then some (t : ℤ) else none) (fun _ => none) Numerics.t_49
        == some (t49Val t : ℤ)) = true := by decide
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
  congr 1
  rw [Nat.shiftRight_eq_div_pow]; push_cast; rfl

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
  cases bas <;>
    simp only [reduceCtorEq, ↓reduceIte, hv_s, hm_s, h1, h2, Int.toNat_natCast, h4]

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

private theorem shr_mod32_and1 (xv k : Nat) (hk : k < 32) :
    ((xv >>> k) % 2 ^ 32) &&& 1 = ((xv % 2 ^ 32) >>> k) &&& 1 := by
  simp only [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  have hmod2 : ((xv / 2 ^ k) % 2 ^ 32) % 2 = (xv / 2 ^ k) % 2 :=
    Nat.mod_mod_of_dvd _ (by decide)
  rw [hmod2]
  have hpow : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  have hsplit : xv = xv % 2 ^ 32 + 2 ^ k * (2 ^ (32 - k) * (xv / 2 ^ 32)) := by
    have h1 := Nat.mod_add_div xv (2 ^ 32)
    rw [← mul_assoc, ← hpow, h1]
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
    (ht44 : exactVal env M₀ Numerics.t_44 = some (.int 1))
    (hs : exactVal env M₀ sTerm = some (.int sv)) (hslt : sv < 512)
    (ha : exactVal env M₀ aTerm = some (.int av)) (halt : av < 2 ^ 32) :
    let s2 := SymTerm.app2 (.shr { basic := .u, width := .w64 }) sTerm (.const 2)
    let s8 := SymTerm.app2 (.shr { basic := .u, width := .w64 }) sTerm (.const 8)
    let fwdTerm :=
      SymTerm.app2 (.pbin .and)
        (SymTerm.app2 (.pbin .and) Numerics.t_44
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
    dsimp only [Fn2.eval, Cmp.eval]
    simp only [reduceCtorEq, ↓reduceIte]
    simp [(by omega : (sv : ℤ) < 512)]
  have hand1 : exactVal env M₀ (SymTerm.app2 (.pbin .and) Numerics.t_44 (SymTerm.app2 (.setp .lt { basic := .u, width := .w64 }) sTerm (.const 512))) = some (.int 1) :=
    exactVal_app2_int rfl ht44 hlt512 rfl
  have hf_eq : ((sv &&& 3) * 4 + ((sv >>> 2) &&& 3) * 128 + ((sv >>> 4) &&& 1) * 576 +
      ((sv >>> 5) &&& 1) * 2048 + ((sv >>> 8) &&& 1) * 1024 +
      (((sv >>> 2) + (sv >>> 6)) &&& 1) * 16 + (((sv >>> 3) + (sv >>> 7)) &&& 1) * 32) =
      swizFwdNat 0 576 sv := by
    simp [swizFwdNat]
  rw [hf_eq] at ha6
  have hfw_lt : swizFwdNat 0 576 sv < 2 ^ 20 := by simp only [swizFwdNat]; omega
  have heq := exactVal_app2_int (f := .setp .eq { basic := .s, width := .w64 }) rfl ha6 ha
    (z := if swizFwdNat 0 576 sv == av then 1 else 0) (by
      dsimp only [Fn2.eval, Cmp.eval]
      simp only [↓reduceIte]
      rw [toSigned_of_lt (w := .w64) (by simp [Width.bits]; omega),
        toSigned_of_lt (w := .w64) (by simp [Width.bits]; omega)]
      congr 1
      by_cases h : swizFwdNat 0 576 sv = av <;> simp [h])
  refine exactVal_app2_int rfl hand1 heq ?_
  cases swizFwdNat 0 576 sv == av <;> rfl

private theorem exactVal_swizFwdC {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {sTerm aTerm : SymTerm} {c0 c4 sv av : Nat}
    (hc0 : c0 < 2 ^ 16) (hc4 : c4 < 2 ^ 16)
    (ht44 : exactVal env M₀ Numerics.t_44 = some (.int 1))
    (hs : exactVal env M₀ sTerm = some (.int sv)) (hslt : sv < 512)
    (ha : exactVal env M₀ aTerm = some (.int av)) (halt : av < 2 ^ 32) :
    let s2 := SymTerm.app2 (.shr { basic := .u, width := .w64 }) sTerm (.const 2)
    let s8 := SymTerm.app2 (.shr { basic := .u, width := .w64 }) sTerm (.const 8)
    let fwdTerm :=
      SymTerm.app2 (.pbin .and)
        (SymTerm.app2 (.pbin .and) Numerics.t_44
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
    dsimp only [Fn2.eval, Cmp.eval]
    simp only [reduceCtorEq, ↓reduceIte]
    simp [(by omega : (sv : ℤ) < 512)]
  have hand1 : exactVal env M₀ (SymTerm.app2 (.pbin .and) Numerics.t_44 (SymTerm.app2 (.setp .lt { basic := .u, width := .w64 }) sTerm (.const 512))) = some (.int 1) :=
    exactVal_app2_int rfl ht44 hlt512 rfl
  have hf_eq : (c0 + (sv &&& 3) * 4 + ((sv >>> 2) &&& 3) * 128 + ((sv >>> 4) &&& 1) * c4 +
      ((sv >>> 5) &&& 1) * 2048 + ((sv >>> 8) &&& 1) * 1024 +
      (((sv >>> 2) + (sv >>> 6)) &&& 1) * 16 + (((sv >>> 3) + (sv >>> 7)) &&& 1) * 32) =
      swizFwdNat c0 c4 sv := rfl
  rw [hf_eq] at ha6
  have hfw_lt : swizFwdNat c0 c4 sv < 2 ^ 20 := by simp only [swizFwdNat]; omega
  have heq := exactVal_app2_int (f := .setp .eq { basic := .s, width := .w64 }) rfl ha6 ha
    (z := if swizFwdNat c0 c4 sv == av then 1 else 0) (by
      dsimp only [Fn2.eval, Cmp.eval]
      simp only [↓reduceIte]
      rw [toSigned_of_lt (w := .w64) (by simp [Width.bits]; omega),
        toSigned_of_lt (w := .w64) (by simp [Width.bits]; omega)]
      congr 1
      by_cases h : swizFwdNat c0 c4 sv = av <;> simp [h])
  refine exactVal_app2_int rfl hand1 heq ?_
  cases swizFwdNat c0 c4 sv == av <;> rfl

/-- Evaluates `((t_44 && fwd) || ((pt == tid) && fwd))` to `if m then 1 else 0` when `t_44 = 1`. -/
private theorem exactVal_branchCond {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {fwd ptTerm : SymTerm} {m : Bool} {pt tid : Nat}
    (ht44 : exactVal env M₀ Numerics.t_44 = some (.int 1))
    (hfwd : exactVal env M₀ fwd = some (.int (if m then 1 else 0)))
    (hpt : exactVal env M₀ ptTerm = some (.int pt))
    (htid : env .tid = some (.int tid)) :
    exactVal env M₀
      (SymTerm.app2 (.pbin .or)
        (SymTerm.app2 (.pbin .and) Numerics.t_44 fwd)
        (SymTerm.app2 (.pbin .and)
          (SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) ptTerm (.var .tid)) fwd)) =
      some (.int (if m then 1 else 0)) := by
  have ha1 : exactVal env M₀ (SymTerm.app2 (.pbin .and) Numerics.t_44 fwd) =
      some (.int (if m then 1 else 0)) := by
    refine exactVal_app2_int rfl ht44 hfwd ?_
    cases m <;> rfl
  have heq : ∃ q : Bool, exactVal env M₀ (SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) ptTerm (.var .tid)) =
      some (.int (if q then 1 else 0)) := by
    refine ⟨decide (toSigned .w64 (pt : ℤ) = toSigned .w64 (tid : ℤ)), exactVal_app2_int rfl hpt (by rw [exactVal_var, htid]) ?_⟩
    simp only [Fn2.eval, Cmp.eval, ITy.read]
    by_cases h : toSigned .w64 (pt : ℤ) = toSigned .w64 (tid : ℤ) <;> simp [h]
  obtain ⟨q, hq⟩ := heq
  have ha2 : exactVal env M₀ (SymTerm.app2 (.pbin .and) (SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) ptTerm (.var .tid)) fwd) =
      some (.int (if q && m then 1 else 0)) := by
    refine exactVal_app2_int rfl hq hfwd ?_
    cases q <;> cases m <;> rfl
  refine exactVal_app2_int rfl ha1 ha2 ?_
  cases q <;> cases m <;> rfl

/-- Evaluates a 2-branch `selp` tree (`t_72`, `t_95`, `t_152`, `t_176`) when `m0 != m1`. -/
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

/-- Evaluates a 6-branch `selp` tree (`t_281`, `t_355`) when exactly one of `m0..m5` is `true`. -/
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

/-! ## 4. Minimal Launch Precondition Extraction & Global-Read / Fold Evaluation -/

private structure ConvFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) (i : (memSpec (𝕜 := 𝕜)).In sz) : Prop where
  hNsplit   : 1 ≤ sz.Nsplit ∧ sz.Nsplit ≤ 132
  hload_648 : MemRead.load L.param 648 .w32 = some (.int (sz.Nsplit : ℤ))
  hscale    : ∃ vs, MemRead.load L.param 384 .w32 = some vs ∧
                FP.ofVal .fp32 vs = some (i.scale_softmax_rp_dropout : ExtReal 𝕜)
  hcx_lim   : L.nctaid.x < 2 ^ 31
  hcy_lim   : L.nctaid.y < 65536
  hcz_lim   : L.nctaid.z < 65536

private theorem extract_convFacts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConvFacts L M₀ sz i := by
  have p648 := hL.intParam_facts (off := 648) (w := .w32) (by decide) (by decide)
  rcases hL with ⟨_, _, hcx_lim, hcy_lim, hcz_lim, _⟩
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_bwd_convert_dq_kernel_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨⟨_, _, hN1, hN2⟩, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, h_scale, h_nsplit, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p648.2.1] at h_nsplit
  have p648_b := p648.2.2
  simp only [Width.bits, Int.reducePow] at p648_b
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at h_nsplit
  have h648_eq : paramInt L 648 .w32 = (sz.Nsplit : ℤ) := by omega
  have hload648 : MemRead.load L.param 648 .w32 = some (.int (sz.Nsplit : ℤ)) := by
    rw [← h648_eq]; exact p648.1
  have hsc_raw := h_scale ()
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    Spec.Lowering.read, SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?,
    Spec.Numerics.FloatFormat.fp32, Shape.at, HasSpecEntryType.specEntryType] at hsc_raw
  cases hl384 : MemRead.load L.param 384 .w32 with
  | none =>
    simp [hl384, SrcValue.Same] at hsc_raw
  | some vs =>
    simp only [hl384, Option.bind_some, SrcType.decode] at hsc_raw
    injection hsc_raw with hvs_eq
    subst hvs_eq
    exact ⟨⟨hN1, hN2⟩, hload648, ⟨_, hl384, rfl⟩, hcx_lim, hcy_lim, hcz_lim⟩

private theorem exactVal_t98_of_param {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {N : Nat}
    (hp648 : env (.param 648 .w32) = some (.int (N : ℤ))) (hN1 : 1 ≤ N) (hN2 : N ≤ 132) :
    exactVal env M₀ Numerics.t_98 = some (.int (N : ℤ)) := by
  have h1 : exactVal env M₀ (.app1 (.cvt true .w32 true .w64 .w64) (.var (.param 648 .w32))) = some (.int (N : ℤ)) := by
    refine exactVal_app1_int rfl (by rw [exactVal_var, hp648]) ?_
    dsimp only [Fn1.eval]
    have h32 : (N : ℤ) % 2 ^ Width.w32.bits = (N : ℤ) := by simp [Width.bits]; omega
    have h64 : (N : ℤ) % 2 ^ Width.w64.bits = (N : ℤ) := by simp [Width.bits]; omega
    have hts : toSigned .w32 (N : ℤ) = (N : ℤ) := toSigned_of_lt (by simp [Width.bits]; omega)
    simp only [↓reduceIte, h32, hts, h64, ne_eq, not_true_eq_false, and_false]
  have h2 := exactVal_app2_int (f := .ibin .sub { basic := .s, width := .w64 }) rfl h1 (exactVal_const _ _ 1)
    (z := (N : ℤ) - 1) (by
      dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]
      simp only [↓reduceIte]
      rw [toSigned_of_lt (w := .w64) (by simp [Width.bits]; omega),
        toSigned_of_lt (w := .w64) (by decide)]
      congr 1; simp [Width.bits]; omega)
  have h3 := exactVal_app2_int (f := .ibin .max { basic := .s, width := .w64 }) rfl (exactVal_const _ _ 0) h2
    (z := (N : ℤ) - 1) (by
      dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]
      simp only [↓reduceIte]
      rw [toSigned_of_lt (w := .w64) (by decide),
        toSigned_of_lt (w := .w64) (by simp [Width.bits]; omega), max_eq_right (by omega)]
      congr 1; simp [Width.bits]; omega)
  refine exactVal_app2_int rfl h3 (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]
  simp only [↓reduceIte]
  rw [toSigned_of_lt (w := .w64) (by simp [Width.bits]; omega),
    toSigned_of_lt (w := .w64) (by decide), show (N : ℤ) - 1 + 1 = (N : ℤ) by omega]
  congr 1; simp [Width.bits]; omega

private theorem exactVal_t97_of_param {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {N : Nat}
    (hp648 : env (.param 648 .w32) = some (.int (N : ℤ))) (hN1 : 1 ≤ N) (hN2 : N ≤ 132) :
    exactVal env M₀ Numerics.t_97 = some (.int 0) := by
  refine exactVal_app2_int rfl (by rw [exactVal_var, hp648]) (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, Cmp.eval, ITy.read]
  have htsN : toSigned .w32 (N : ℤ) = (N : ℤ) := toSigned_of_lt (by simp [Width.bits]; omega)
  have hts1 : toSigned .w32 1 = 1 := toSigned_of_lt (by decide)
  have hnot : ¬ ((N : ℤ) < 1) := by omega
  simp only [↓reduceIte, htsN, hts1, hnot, decide_false, Bool.false_eq_true]

private def checkReadColGroup (g' : Nat) : Bool :=
  (List.range 8).all fun q' =>
    match Structural.summary.reads[2 + 8 * g' + q']? with
    | some r0 => match r0.lift with
      | .elems el0 1 => match (el0.indices[4]? : Option SymTerm) with
        | some colTerm =>
          (List.range 256).all fun t0 =>
            let vv (v : Var) := if v == .tid then some (t0 : ℤ) else none
            evalPureIntOver vv (fun _ => none) colTerm == some (readColVal q' g' t0 : ℤ)
        | none => false
      | _ => false
    | none => false

private theorem read_row_check_all :
    ((List.range 8).all fun q' =>
      match Structural.summary.reads[2 + q']? with
      | some r0 => match r0.lift with
        | .elems el0 1 => match (el0.indices[2]? : Option SymTerm) with
          | some (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) rowPart
              (SymTerm.app2 (Fn2.ibin IBin.mulLo { basic := Basic.u, width := Width.w64 })
                (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.u, width := Width.w64 }) _ divPart) (SymTerm.const 64))) =>
            (List.range 256).all fun t0 =>
              let vv (v : Var) := if v == .tid then some (t0 : ℤ) else none
              (evalPureIntOver vv (fun _ => none) rowPart == some (readRowBase q' t0 : ℤ)) &&
              (evalPureIntOver vv (fun _ => none) divPart == some 0)
          | _ => false
        | _ => false
      | none => false) = true := by decide

private theorem read_col_check_0 : checkReadColGroup 0 = true := by decide
private theorem read_col_check_1 : checkReadColGroup 1 = true := by decide
private theorem read_col_check_2 : checkReadColGroup 2 = true := by decide
private theorem read_col_check_3 : checkReadColGroup 3 = true := by decide

private theorem read_nm_check_all :
    ((List.range 4).all fun g' => (List.range 8).all fun q' =>
      match Structural.summary.reads[2 + 8 * g' + q']? with
      | some r' => match r'.lift with
        | .elems el' 1 => el'.indices.all noMathOps
        | _ => false
      | none => false) = true := by decide

/-- All 32 global `dq_accum` reads in `Structural.summary.reads` (indices `2 + 8*g + q`) have identical
`guard`, `loop`, and `elem.indices` shapes. This helper extracts `(row, col)` at any `(cid, t', k)`. -/
private theorem read_indices_at {cuts : CutVal} {L : Launch 𝕜} {M₀ : Mem 𝕜} {cid : Dim3} {t' k : Nat}
    {r : ReadEventSummary} {elem : ViewElem} {q g : Nat}
    (hcx : cid.x < 2 ^ 31) (hcy : cid.y < 65536) (hcz : cid.z < 65536) (ht' : t' < 256)
    (hq : q < 8) (hg : g < 4)
    (hr : r = Structural.summary.reads[2 + 8 * g + q]'(by simp [Structural.summary]; omega))
    (hlift : r.lift = .elems elem 1) :
    elem.indicesAt (cutIterEnv cuts L cid t' r.loop k) M₀ =
      some [(k : ℤ), (cid.y : ℤ), (64 * cid.x + readRowBase q t' : Nat), (cid.z : ℤ), (readColVal q g t' : Nat)] := by
  have hcheck_col : checkReadColGroup g = true := by
    rcases g with _ | _ | _ | _ | g
    · exact read_col_check_0
    · exact read_col_check_1
    · exact read_col_check_2
    · exact read_col_check_3
    · omega
  -- Pure definitional extraction of `elem.indices`, `r.loop`, and `noMathOps` for all 32 `(g, q)` (no `SymTerm.decEq`!).
  have hshape : ∃ (lp : LoopSummary) (rowPart divPart colTerm : SymTerm),
      r.loop = some lp ∧ lp.depth = 0 ∧
      elem.indices = [
        .var (.iter 0),
        .app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidY)),
        .app2 (.ibin .add { basic := .u, width := .w64 }) rowPart
          (.app2 (.ibin .mulLo { basic := .u, width := .w64 })
            (.app2 (.ibin .add { basic := .u, width := .w64 })
              (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) divPart) (.const 64)),
        .app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidZ)),
        colTerm] ∧
      (match Structural.summary.reads[2 + q]? with
        | some r0 => match r0.lift with
          | .elems el0 1 => el0.indices[2]? = some (.app2 (.ibin .add { basic := .u, width := .w64 }) rowPart
              (.app2 (.ibin .mulLo { basic := .u, width := .w64 })
                (.app2 (.ibin .add { basic := .u, width := .w64 })
                  (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) divPart) (.const 64)))
          | _ => False
        | none => False) ∧
      (match Structural.summary.reads[2 + 8 * g + q]? with
        | some r0 => match r0.lift with
          | .elems el0 1 => el0.indices[4]? = some colTerm
          | _ => False
        | none => False) := by
    subst hr
    rcases g with _ | _ | _ | _ | g
    · rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q <;>
        first | (cases hlift; exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩) | omega
    · rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q <;>
        first | (cases hlift; exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩) | omega
    · rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q <;>
        first | (cases hlift; exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩) | omega
    · rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q <;>
        first | (cases hlift; exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩) | omega
    · omega
  obtain ⟨lp, rowPart, divPart, colTerm, hloop, hdep0, hidx_list, hrow_match, hcol_match⟩ := hshape
  have hrow_ok := List.all_eq_true.mp read_row_check_all q (List.mem_range.mpr hq)
  have hcol_ok := List.all_eq_true.mp hcheck_col q (List.mem_range.mpr hq)
  have hr0_get : ∃ r0 el0, Structural.summary.reads[2 + q]? = some r0 ∧ r0.lift = .elems el0 1 := by
    cases h1 : Structural.summary.reads[2 + q]? with
    | none => simp [h1] at hrow_match
    | some r0 =>
      rw [h1] at hrow_match
      cases h2 : r0.lift with
      | memory => simp [h2] at hrow_match
      | unlifted _ => simp [h2] at hrow_match
      | elems el0 sp0 =>
        cases sp0 with
        | zero => simp [h2] at hrow_match
        | succ sp0' => cases sp0' with | zero => exact ⟨r0, el0, rfl, h2⟩ | succ _ => simp [h2] at hrow_match
  obtain ⟨r0, el0, hr0, hrl0⟩ := hr0_get
  simp only [hr0, hrl0] at hrow_match hrow_ok
  rw [hrow_match] at hrow_ok
  have hrow_t := List.all_eq_true.mp hrow_ok t' (List.mem_range.mpr ht')
  have hrow_ev := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hrow_t).1
  have hdiv_ev := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hrow_t).2
  have hrg_get : Structural.summary.reads[2 + 8 * g + q]? = some r := by
    rw [List.getElem?_eq_getElem (by simp [Structural.summary]; omega), hr]
  simp only [hrg_get, hlift] at hcol_match hcol_ok
  rw [hcol_match] at hcol_ok
  have hcol_ev := beq_iff_eq.mp (List.all_eq_true.mp hcol_ok t' (List.mem_range.mpr ht'))
  rw [hloop]
  set envR := cutIterEnv cuts L cid t' (some lp) k
  have htid_env : envR .tid = some (.int t') := by
    simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hiter_env : envR (.iter 0) = some (.int k) := by
    simp [envR, cutIterEnv, LoopSummary.envAt, hdep0]
  have hcy_env : envR (.sreg .ctaidY) = some (.int cid.y) := by
    simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcz_env : envR (.sreg .ctaidZ) = some (.int cid.z) := by
    simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcx_env : envR (.sreg .ctaidX) = some (.int cid.x) := by
    simp [envR, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hv_pure : ∀ v z, (if v == .tid then some (t' : ℤ) else none) = some z → envR v = some (.int z) := by
    intro v z h; split_ifs at h with hv <;> cases h; rw [beq_iff_eq.mp hv]; exact htid_env
  have hrow_ex := exactVal_of_evalPureIntOver (M₀ := M₀) hv_pure (fun _ _ h => by cases h) hrow_ev
  have hdiv_ex := exactVal_of_evalPureIntOver (M₀ := M₀) hv_pure (fun _ _ h => by cases h) hdiv_ev
  have hcol_ex := exactVal_of_evalPureIntOver (M₀ := M₀) hv_pure (fun _ _ h => by cases h) hcol_ev
  have hcvt : ∀ (r' : SReg) (v' : Nat), envR (.sreg r') = some (.int v') → v' < 2 ^ 31 →
      exactVal envR M₀ (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg r'))) = some (.int v') := by
    intro r' v' hr' hv'
    refine exactVal_app1_int rfl (by rw [exactVal_var, hr']) ?_
    dsimp only [Fn1.eval]
    have h32 : (v' : ℤ) % 2 ^ Width.w32.bits = (v' : ℤ) := by simp [Width.bits]; omega
    have h64 : (v' : ℤ) % 2 ^ Width.w64.bits = (v' : ℤ) := by simp [Width.bits]; omega
    have hts : toSigned .w32 (v' : ℤ) = (v' : ℤ) := toSigned_of_lt (by simp [Width.bits]; omega)
    simp only [↓reduceIte, h32, hts, h64, ne_eq, not_true_eq_false, and_false, Bool.false_eq_true, false_and]
  have hx1_ex := hcvt .ctaidY cid.y hcy_env (by omega)
  have hx3_ex := hcvt .ctaidZ cid.z hcz_env (by omega)
  have hcx_ex := hcvt .ctaidX cid.x hcx_env hcx
  have hsum_ex : exactVal envR M₀ (.app2 (.ibin .add { basic := .u, width := .w64 })
      (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) divPart) = some (.int cid.x) := by
    simpa using exactVal_add_u64_n (v1 := cid.x) (v2 := 0) (by omega) (by decide) hcx_ex hdiv_ex
  have hmul_ex : exactVal envR M₀ (.app2 (.ibin .mulLo { basic := .u, width := .w64 })
      (.app2 (.ibin .add { basic := .u, width := .w64 })
        (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) divPart) (.const 64)) =
      some (.int ((cid.x * 64 : Nat) : ℤ)) :=
    exactVal_mulLo_u64_c (c := 64) hcx (by decide) hsum_ex
  have hrb_lt : readRowBase q t' < 64 := by
    have hall_rb : ((List.range 8).all fun q' => (List.range 256).all fun t0 => decide (readRowBase q' t0 < 64)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall_rb q (List.mem_range.mpr hq)) t' (List.mem_range.mpr ht'))
  have hx2_ex : exactVal envR M₀ (.app2 (.ibin .add { basic := .u, width := .w64 }) rowPart
      (.app2 (.ibin .mulLo { basic := .u, width := .w64 })
        (.app2 (.ibin .add { basic := .u, width := .w64 })
          (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) divPart) (.const 64))) =
      some (.int ((64 * cid.x + readRowBase q t' : Nat) : ℤ)) := by
    have hadd := exactVal_add_u64_n (by omega) (by omega) hrow_ex hmul_ex
    rw [show readRowBase q t' + cid.x * 64 = 64 * cid.x + readRowBase q t' by omega] at hadd
    exact hadd
  have hnm := List.all_eq_true.mp (List.all_eq_true.mp read_nm_check_all g (List.mem_range.mpr hg)) q (List.mem_range.mpr hq)
  simp only [hrg_get, hlift, hidx_list, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hnm
  have e0 : evalInt envR M₀ (.var (.iter 0)) = some (k : ℤ) := by simp [evalInt, SymTerm.evalVal, hiter_env]
  have e1 := evalInt_of_exactVal_noMath hnm.2.1 hx1_ex
  have e2 := evalInt_of_exactVal_noMath hnm.2.2.1 hx2_ex
  have e3 := evalInt_of_exactVal_noMath hnm.2.2.2.1 hx3_ex
  have e4 := evalInt_of_exactVal_noMath hnm.2.2.2.2 hcol_ex
  simp [ViewElem.indicesAt, hidx_list, e0, e1, e2, e3, e4]

/-- Evaluates `Structural.summary.writes[j].elem.indicesAt` to `[cid.y, 64*cid.x + rowOff + t/8, cid.z, colOff + 8*(t%8)]`. -/
private theorem write_indices_at {cuts : CutVal} {L : Launch 𝕜} {M₀ : Mem 𝕜} {cid : Dim3} {t j : Nat}
    (hcx : cid.x < 2 ^ 31) (hcy : cid.y < 65536) (hcz : cid.z < 65536) (ht : t < 256) (hj : j < 8) :
    (Structural.summary.writes[j]'(by simp [Structural.summary]; omega)).elem.indicesAt
      (cutIterEnv cuts L cid t none 0) M₀ =
      some [(cid.y : ℤ), (64 * cid.x + writeRowOff j + t / 8 : Nat), (cid.z : ℤ), (writeColOff j + (t % 8) * 8 : Nat)] := by
  set envW := cutIterEnv cuts L cid t none 0
  have htid_env : envW .tid = some (.int t) := by simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcy_env : envW (.sreg .ctaidY) = some (.int cid.y) := by simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcz_env : envW (.sreg .ctaidZ) = some (.int cid.z) := by simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcx_env : envW (.sreg .ctaidX) = some (.int cid.x) := by simp [envW, cutIterEnv, LoopSummary.envAt, cutThreadEnv, withCutVal, threadEnv]
  have hcvt : ∀ (r' : SReg) (v' : Nat), envW (.sreg r') = some (.int v') → v' < 2 ^ 31 →
      evalInt envW M₀ (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg r'))) = some (v' : ℤ) := by
    intro r' v' hr' hv'
    refine evalInt_of_exactVal_noMath rfl (exactVal_app1_int rfl (by rw [exactVal_var, hr']) ?_)
    dsimp only [Fn1.eval]
    have h32 : (v' : ℤ) % 2 ^ Width.w32.bits = (v' : ℤ) := by simp [Width.bits]; omega
    have h64 : (v' : ℤ) % 2 ^ Width.w64.bits = (v' : ℤ) := by simp [Width.bits]; omega
    have hts : toSigned .w32 (v' : ℤ) = (v' : ℤ) := toSigned_of_lt (by simp [Width.bits]; omega)
    simp only [↓reduceIte, h32, hts, h64, ne_eq, not_true_eq_false, and_false, Bool.false_eq_true, false_and]
  have ht22 := hcvt .ctaidY cid.y hcy_env (by omega)
  have ht27 := hcvt .ctaidZ cid.z hcz_env (by omega)
  have ht23 := hcvt .ctaidX cid.x hcx_env hcx
  have ht24 : evalInt envW M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidX))) (.const 64)) = some (64 * (cid.x : ℤ)) := by
    refine evalInt_of_exactVal_noMath rfl (exactVal_app2_int rfl (exactVal_of_evalInt_noMath rfl ht23) (exactVal_const _ _ _) ?_)
    dsimp only [Fn2.eval, IBin.eval, ITy.read, Option.map]
    simp only [↓reduceIte]
    rw [toSigned_of_lt (w := .w64) (by simp [Width.bits]; omega),
      toSigned_of_lt (w := .w64) (by decide)]
    congr 1; simp [Width.bits]; omega
  have ht25_pure : ((List.range 256).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none)
        (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 3))) == some (t0 / 8 : ℤ)) = true := by decide
  have ht28_pure : ((List.range 256).all fun t0 =>
      evalPureIntOver (fun v => if v == .tid then some (t0 : ℤ) else none) (fun _ => none)
        (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .and { basic := .b, width := .w32 }) (.var .tid) (.const 7))) (.const 8)) == some (((t0 % 8) * 8 : Nat) : ℤ)) = true := by decide
  have hv_pure : ∀ v z, (if v == .tid then some (t : ℤ) else none) = some z → envW v = some (.int z) := by
    intro v z h; split_ifs at h with hv; cases h; rw [beq_iff_eq.mp hv]; exact htid_env
  have ht25 : evalInt envW M₀ (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.shr { basic := .u, width := .w32 }) (.var .tid) (.const 3))) = some ((t / 8 : Nat) : ℤ) :=
    evalInt_of_exactVal_noMath rfl (exactVal_of_evalPureIntOver hv_pure (fun _ _ h => by cases h) (beq_iff_eq.mp (List.all_eq_true.mp ht25_pure t (List.mem_range.mpr ht))))
  have ht28 : evalInt envW M₀ (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .and { basic := .b, width := .w32 }) (.var .tid) (.const 7))) (.const 8)) = some (((t % 8) * 8 : Nat) : ℤ) :=
    evalInt_of_exactVal_noMath rfl (exactVal_of_evalPureIntOver hv_pure (fun _ _ h => by cases h) (beq_iff_eq.mp (List.all_eq_true.mp ht28_pure t (List.mem_range.mpr ht))))
  have ht26 := evalInt_add64 (bas := .s) ht24 ht25
  rw [show 64 * (cid.x : ℤ) + ((t / 8 : Nat) : ℤ) = ((64 * cid.x + t / 8 : Nat) : ℤ) by push_cast; ring,
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at ht26
  have ha32 := evalInt_add64 (bas := .s) (evalInt_const envW M₀ 32) ht24
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at ha32
  have ht63 := evalInt_add64 (bas := .s) ha32 ht25
  rw [show 32 + 64 * (cid.x : ℤ) + ((t / 8 : Nat) : ℤ) = ((64 * cid.x + 32 + t / 8 : Nat) : ℤ) by push_cast; ring,
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)] at ht63
  have hcol_add : ∀ c : Nat, c < 128 →
      evalInt envW M₀ (.app2 (.ibin .add { basic := .s, width := .w64 }) (.const (c : ℤ))
        (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .and { basic := .b, width := .w32 }) (.var .tid) (.const 7))) (.const 8))) =
        some ((c + (t % 8) * 8 : Nat) : ℤ) := by
    intro c hc
    rw [evalInt_add64 (bas := .s) (evalInt_const envW M₀ c) ht28,
      show (c : ℤ) + (((t % 8) * 8 : Nat) : ℤ) = ((c + (t % 8) * 8 : Nat) : ℤ) by push_cast; ring,
      Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
  have hc4 := hcol_add 4 (by decide)
  have hc64 := hcol_add 64 (by decide)
  have hc68 := hcol_add 68 (by decide)
  dsimp only [Nat.cast_ofNat] at hc4 hc64 hc68
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
  · simp [Structural.summary, ViewElem.indicesAt, ht22, ht26, ht27, ht28, writeRowOff, writeColOff]
  · simp [Structural.summary, ViewElem.indicesAt, ht22, ht26, ht27, hc4, writeRowOff, writeColOff]
  · simp [Structural.summary, ViewElem.indicesAt, ht22, ht26, ht27, hc64, writeRowOff, writeColOff]
  · simp [Structural.summary, ViewElem.indicesAt, ht22, ht26, ht27, hc68, writeRowOff, writeColOff]
  · simp [Structural.summary, ViewElem.indicesAt, ht22, ht63, ht27, ht28, writeRowOff, writeColOff]
  · simp [Structural.summary, ViewElem.indicesAt, ht22, ht63, ht27, hc4, writeRowOff, writeColOff]
  · simp [Structural.summary, ViewElem.indicesAt, ht22, ht63, ht27, hc64, writeRowOff, writeColOff]
  · simp [Structural.summary, ViewElem.indicesAt, ht22, ht63, ht27, hc68, writeRowOff, writeColOff]
  · omega

private theorem evalVal_pbin_and_eq_one {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {va vb : Val 𝕜}
    (h : Fn2.evalVal env M₀ (.pbin .and) va vb = some (.int 1)) : va = .int 1 := by
  cases va with
  | int za =>
    cases vb with
    | int zb =>
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some,
        Option.some.injEq, Val.int.injEq] at h
      split_ifs at h with h1
      · simp only [Bool.and_eq_true, beq_iff_eq] at h1; rw [h1.1]
      · omega
    | num _ _ | pair _ _ =>
      change Scratch.run (.pbin .and ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) .pred 0 [.int za, _] = _ at h
      simp [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set,
        Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd] at h
  | num _ _ | pair _ _ =>
    change Scratch.run (.pbin .and ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) .pred 0 [_, vb] = _ at h
    simp [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set,
      Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd] at h

/-- Extracts `exactVal env M₀ Numerics.t_44 = some (.int 1)` directly from any of the 8 write guards
`Structural.summary.writes[j].guard` (`= ((t_44 && ...) && ...)`). -/
private theorem t44_of_write_guard {cuts : CutVal} {L : Launch 𝕜} {M₀ : Mem 𝕜} {cid : Dim3} {t j : Nat}
    {env : Var → Option (Val 𝕜)} (hj : j < 8)
    (hguard : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (Structural.summary.writes[j]'(by simp [Structural.summary]; omega)).guard)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env) :
    exactVal env M₀ Numerics.t_44 = some (.int 1) := by
  have ht44_base : HoldsIn (cutIterEnv cuts L cid t none 0) M₀ Numerics.t_44 := by
    have hsplit : ∀ {a b : SymTerm}, HoldsIn (cutIterEnv cuts L cid t none 0) M₀ (.app2 (.pbin .and) a b) →
        HoldsIn (cutIterEnv cuts L cid t none 0) M₀ a := by
      intro a b h
      simp only [HoldsIn, SymTerm.evalVal, Option.bind_eq_bind] at h ⊢
      cases ha : a.evalVal (cutIterEnv cuts L cid t none 0) M₀ with
      | none => rw [ha] at h; cases h
      | some va =>
        rw [ha] at h
        cases hb : b.evalVal (cutIterEnv cuts L cid t none 0) M₀ with
        | none => rw [hb] at h; cases h
        | some vb =>
          rw [hb] at h
          simp only [Option.bind_some] at h
          rw [evalVal_pbin_and_eq_one h]
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
    · exact hsplit (hsplit hguard)
    · exact hsplit (hsplit hguard)
    · exact hsplit (hsplit hguard)
    · exact hsplit (hsplit hguard)
    · exact hsplit (hsplit hguard)
    · exact hsplit (hsplit hguard)
    · exact hsplit (hsplit hguard)
    · exact hsplit (hsplit hguard)
    · omega
  have heq_t44 : Numerics.t_44.evalVal env M₀ = Numerics.t_44.evalVal (cutIterEnv cuts L cid t none 0) M₀ := by
    rw [hbase.toCtaAgree.evalVal_eq rfl]
    exact evalVal_eq_of_noLocalVars ((EnvGlobalAgree.refl (cutIterEnv cuts L cid t none 0)).envAt 0 t 0) rfl
  rw [exactVal, readExp_of_noMathOps rfl, heq_t44]
  exact ht44_base

/-! ## 5. Unified 32-Read, 32-Fold, & 8-Producer Evaluation -/

private theorem read_addr_props_all :
    ((List.range 4).all fun g0 => (List.range 8).all fun q0 =>
      match Structural.summary.reads[2 + 8 * g0 + q0]? with
      | some r0 => noMathOps r0.addr && !hasCallTerm r0.addr && noPartIndex r0.addr
      | none => false) = true := by decide

set_option maxHeartbeats 800000 in
/-- Exact value of `rd_0..rd_5` / `fd_0..fd_7` at thread `t'`, iteration `k`, matching `Structural.summary.reads[8*g + q]`. -/
private theorem fold_term_val {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t t' k : Nat}
    (cf : ConvFacts L M₀ sz i)
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hM : MemIntFits M₀)
    (hspec : (memSpec (𝕜 := 𝕜)).Specialized L)
    (hmem : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    (hpre_mem : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hcuts : Structural.summary.CutValSatisfies L M₀ cuts)
    (hgrid_t : InGrid L 256 cid t) (ht' : t' < 256) (hk : k < sz.Nsplit)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀)
    (ht44 : exactVal env M₀ Numerics.t_44 = some (.int 1))
    {q g : Nat} (hq : q < 8) (hg : g < 4)
    {b_f : Fin sz.B} {i_f : Fin (sz.seqlen_q b_f)} {h_f : Fin sz.H} {d_f : Fin sz.D}
    (hb_eq : (b_f : ℤ) = (cid.y : ℤ))
    (hi_eq : (i_f : ℤ) = ((64 * cid.x + readRowBase q t' : Nat) : ℤ))
    (hh_eq : (h_f : ℤ) = (cid.z : ℤ))
    (hd_eq : (d_f : ℤ) = (readColVal q g t' : ℤ)) :
    let m := 8 * g + q
    let readTerm : SymTerm := match g, q with
      | 0, 0 => .app3 (.familyReadOf 0 162 0) (.var .tid) (.var (.iter 0)) Numerics.t_429
      | 0, 1 => .app3 (.familyReadOf 0 164 0) (.var .tid) (.var (.iter 0)) Numerics.t_429
      | 0, 2 => .app2 (.readOf 0 166 0) (.var .tid) (.var (.iter 0))
      | 0, 3 => .app2 (.readOf 0 168 0) (.var .tid) (.var (.iter 0))
      | 0, 4 => .app2 (.readOf 0 170 0) (.var .tid) (.var (.iter 0))
      | 0, 5 => .app2 (.readOf 0 172 0) (.var .tid) (.var (.iter 0))
      | 0, 6 => .app2 (.readOf 0 174 0) (.var .tid) (.var (.iter 0))
      | 0, _ => .app2 (.readOf 0 176 0) (.var .tid) (.var (.iter 0))
      | 1, 0 => .app3 (.familyReadOf 0 162 0) (.var .tid) (.var (.iter 0)) Numerics.t_420
      | 1, 1 => .app3 (.familyReadOf 0 164 0) (.var .tid) (.var (.iter 0)) Numerics.t_420
      | 1, 2 => .app3 (.familyReadOf 0 182 0) (.var .tid) (.var (.iter 0)) Numerics.t_429
      | 1, 3 => .app3 (.familyReadOf 0 184 0) (.var .tid) (.var (.iter 0)) Numerics.t_429
      | 1, 4 => .app3 (.familyReadOf 0 186 0) (.var .tid) (.var (.iter 0)) Numerics.t_429
      | 1, 5 => .app3 (.familyReadOf 0 188 0) (.var .tid) (.var (.iter 0)) Numerics.t_429
      | 1, 6 => .app3 (.familyReadOf 0 190 0) (.var .tid) (.var (.iter 0)) Numerics.t_429
      | 1, _ => .app3 (.familyReadOf 0 192 0) (.var .tid) (.var (.iter 0)) Numerics.t_429
      | 2, 0 => .app3 (.familyReadOf 0 162 0) (.var .tid) (.var (.iter 0)) Numerics.t_417
      | 2, 1 => .app3 (.familyReadOf 0 164 0) (.var .tid) (.var (.iter 0)) Numerics.t_417
      | 2, 2 => .app3 (.familyReadOf 0 182 0) (.var .tid) (.var (.iter 0)) Numerics.t_420
      | 2, 3 => .app3 (.familyReadOf 0 184 0) (.var .tid) (.var (.iter 0)) Numerics.t_420
      | 2, 4 => .app3 (.familyReadOf 0 186 0) (.var .tid) (.var (.iter 0)) Numerics.t_420
      | 2, 5 => .app3 (.familyReadOf 0 188 0) (.var .tid) (.var (.iter 0)) Numerics.t_420
      | 2, 6 => .app3 (.familyReadOf 0 190 0) (.var .tid) (.var (.iter 0)) Numerics.t_420
      | 2, _ => .app3 (.familyReadOf 0 192 0) (.var .tid) (.var (.iter 0)) Numerics.t_420
      | _, 0 => .app3 (.familyReadOf 0 162 0) (.var .tid) (.var (.iter 0)) Numerics.t_440
      | _, 1 => .app3 (.familyReadOf 0 164 0) (.var .tid) (.var (.iter 0)) Numerics.t_440
      | _, 2 => .app3 (.familyReadOf 0 182 0) (.var .tid) (.var (.iter 0)) Numerics.t_417
      | _, 3 => .app3 (.familyReadOf 0 184 0) (.var .tid) (.var (.iter 0)) Numerics.t_417
      | _, 4 => .app3 (.familyReadOf 0 186 0) (.var .tid) (.var (.iter 0)) Numerics.t_417
      | _, 5 => .app3 (.familyReadOf 0 188 0) (.var .tid) (.var (.iter 0)) Numerics.t_417
      | _, 6 => .app3 (.familyReadOf 0 190 0) (.var .tid) (.var (.iter 0)) Numerics.t_417
      | _, _ => .app3 (.familyReadOf 0 192 0) (.var .tid) (.var (.iter 0)) Numerics.t_417
    exactVal (envAt env 0 t' k) M₀ readTerm =
      some (.num .fp32 (i.dq_accum ⟨k, hk⟩ b_f i_f h_f d_f : ExtReal 𝕜)) := by
  have hgrid_t' : InGrid L Structural.summary.ntid cid t' := ⟨hgrid_t.1, hgrid_t.2.1, hgrid_t.2.2.1, ht'⟩
  have hcx_lt : cid.x < 2 ^ 31 := lt_trans hgrid_t.1 cf.hcx_lim
  have hcy_lt : cid.y < 65536 := lt_trans hgrid_t.2.1 cf.hcy_lim
  have hcz_lt : cid.z < 65536 := lt_trans hgrid_t.2.2.1 cf.hcz_lim
  have hload_r : ∀ (q' g' : Nat) (hq' : q' < 8) (hg' : g' < 4),
      let r := Structural.summary.reads[2 + 8 * g' + q']'(by simp [Structural.summary]; omega)
      ∃ a : ℤ,
        evalInt (cutIterEnv cuts L cid t' r.loop k) M₀ r.addr = some a ∧
        0 ≤ a ∧ a < 2 ^ 64 ∧
        (q' = q → g' = g → MemRead.load M₀ a.toNat .w32 = some (.num .fp32 (i.dq_accum ⟨k, hk⟩ b_f i_f h_f d_f : ExtReal 𝕜))) := by
    intro q' g' hq' hg'
    set r := Structural.summary.reads[2 + 8 * g' + q']'(by simp [Structural.summary]; omega)
    have hr_mem : r ∈ Structural.summary.reads := List.getElem_mem _
    have hread_lands := Structural.read_events_land L M₀ sz s i cuts hL hM hspec hpre hcuts r hr_mem
    have hr_shape : ∃ elem lp, r.lift = .elems elem 1 ∧ elem.view = 0 ∧ r.bytes = 4 ∧ r.loop = some lp ∧
        lp.depth = 0 ∧ lp.trips = Numerics.t_98 ∧
        r.guard = .app2 (.pbin .and) Numerics.t_44 (.app1 .pnot Numerics.t_97) := by
      rcases g' with _ | _ | _ | _ | g'
      · rcases q' with _ | _ | _ | _ | _ | _ | _ | _ | q' <;>
          first | exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | omega
      · rcases q' with _ | _ | _ | _ | _ | _ | _ | _ | q' <;>
          first | exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | omega
      · rcases q' with _ | _ | _ | _ | _ | _ | _ | _ | q' <;>
          first | exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | omega
      · rcases q' with _ | _ | _ | _ | _ | _ | _ | _ | q' <;>
          first | exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | omega
      · omega
    obtain ⟨elem, lp, hlift, hview0, hbytes, hloop, hdep0, htrips_eq, hguard_eq⟩ := hr_shape
    have hp648_th : cutThreadEnv cuts L cid t' (.param 648 .w32) = some (.int (sz.Nsplit : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, cf.hload_648]
    have hp648_it : cutIterEnv cuts L cid t' (some lp) k (.param 648 .w32) = some (.int (sz.Nsplit : ℤ)) := by
      simp [cutIterEnv, LoopSummary.envAt, hp648_th]
    have hiter_r : LoopSummary.InIteration r.loop (cutThreadEnv cuts L cid t') M₀ k := by
      rw [hloop]
      refine ⟨sz.Nsplit, ?_, by exact_mod_cast hk⟩
      rw [htrips_eq]
      exact evalInt_of_exactVal_noMath rfl (exactVal_t98_of_param hp648_th cf.hNsplit.1 cf.hNsplit.2)
    have ht44_it : exactVal (cutIterEnv cuts L cid t' (some lp) k) M₀ Numerics.t_44 = some (.int 1) := by
      have hcta := envCtaAgree_envAt_cutIterEnv (t' := t') (k' := k) hdep0 hbase
      rw [exactVal, readExp_of_noMathOps rfl, ← hcta.evalVal_eq rfl]
      have h1 : Numerics.t_44.evalVal (envAt env lp.depth t' k) M₀ = Numerics.t_44.evalVal env M₀ :=
        evalVal_eq_of_noLocalVars ((EnvGlobalAgree.refl env).envAt lp.depth t' k) rfl
      rw [h1]
      rw [exactVal, readExp_of_noMathOps rfl] at ht44
      exact ht44
    have hguard_r : HoldsIn (cutIterEnv cuts L cid t' r.loop k) M₀ r.guard := by
      rw [hloop, hguard_eq]
      have h97 := exactVal_t97_of_param (M₀ := M₀) hp648_it cf.hNsplit.1 cf.hNsplit.2
      have hnot97 : exactVal (cutIterEnv cuts L cid t' (some lp) k) M₀ (.app1 .pnot Numerics.t_97) = some (.int 1) :=
        exactVal_app1_int rfl h97 rfl
      have hand : exactVal (cutIterEnv cuts L cid t' (some lp) k) M₀
          (.app2 (.pbin .and) Numerics.t_44 (.app1 .pnot Numerics.t_97)) = some (.int 1) :=
        exactVal_app2_int rfl ht44_it hnot97 rfl
      rw [exactVal, readExp_of_noMathOps rfl] at hand
      exact hand
    obtain ⟨view, hview, f_layout, hf, idx, hidx, a, ha, ha0, halt, hat⟩ :=
      load_span1_of_readEventLands hlift Structural.view_forms hmem hpre hread_lands hgrid_t' hiter_r hguard_r
        (show ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some _ from rfl)
    refine ⟨a, ha, ha0, halt, ?_⟩
    intro hqq hgg; subst hqq hgg
    rw [hview0] at hview
    dsimp only [List.getElem?_cons_zero] at hview
    injection hview with hv_eq; subst hv_eq
    have hidx_eq := read_indices_at (cuts := cuts) (L := L) (M₀ := M₀) (k := k) hcx_lt hcy_lt hcz_lt ht' hq' hg' rfl hlift
    rw [hidx_eq] at hidx; cases hidx
    let e_in : (Shape.dim sz.Nsplit fun _ => Shape.dim sz.B fun b => Shape.dim (sz.seqlen_q b) fun _ => Shape.dim sz.H fun _ => Shape.dim sz.D fun _ => Shape.scalar).Index :=
      ⟨⟨k, hk⟩, b_f, i_f, h_f, d_f, ()⟩
    have he_ints : e_in.toInts = [(k : ℤ), (cid.y : ℤ), (64 * cid.x + readRowBase q' t' : Nat), (cid.z : ℤ), (readColVal q' g' t' : Nat)] := by
      simp [e_in, Shape.Index.toInts, hb_eq, hi_eq, hh_eq, hd_eq]
    obtain ⟨target, w_t, hev, hwt, hwb, hload⟩ := hat e_in he_ints
    have hwt_eq : w_t = .w32 := width_eq_of_bytes (by rw [hwb, hbytes]; rfl)
    have htarget : target = .float .fp32 := by
      dsimp (config := { instances := true }) only [MemSpec.of, memSpec, Spec.TensorLayout.withAllocation,
        Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar,
        Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil,
        Spec.Lowering.eval, e_in] at hev
      simp only [cast_eq] at hev
      cases h1 : eval binding params L M₀ (Layout.Expr.var "params.dq_accum_ptr") with
      | none => simp [h1] at hev
      | some v1 =>
        rw [h1] at hev
        cases h2 : eval binding params L M₀ (f_layout ⟨k, hk⟩ b_f i_f h_f d_f) with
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
          | int off => simp [SrcValue.add, SrcType.ptxWidth, Spec.Numerics.FloatFormat.regWidth?, Spec.Numerics.FloatFormat.fp32, Spec.Numerics.FloatFormat.bf16] at hev; exact hev.2.symm
          | _ => simp [SrcValue.add] at hev
    rw [hwt_eq] at hload
    exact hload .fp32 (i.dq_accum ⟨k, hk⟩ b_f i_f h_f d_f : ExtReal 𝕜) htarget (by
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withAllocation, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, e_in]
      exact Spec.Lowering.srcValue_real _)
  -- Now connect `readTerm` (in `envAt env 0 t' k`) to `hload_r` via `exactVal_readOf` / `exactVal_familyReadOf`!
  have hagree0 : EnvGlobalAgree env (envAt env 0 t' k) := (EnvGlobalAgree.refl env).envAt 0 t' k
  have htid_at : exactVal (envAt env 0 t' k) M₀ (.var .tid) = some (.int t') := by
    rw [exactVal_var]; simp [envAt]
  have hiter_at : exactVal (envAt env 0 t' k) M₀ (.var (.iter 0)) = some (.int k) := by
    rw [exactVal_var]; simp [envAt]
  -- Helper for `rd_idx`: `d.body = .app1 (.initCell .w32) r.addr` definitionally (`rfl`)!
  have h_rd : ∀ (d : ReadDefSummary) (hd : d ∈ Numerics.summary.readDefs) (hdep : d.depth = 0)
      (q' : Nat) (hq' : q' < 8) (hq_eq : q' = q) (hg_eq : 0 = g)
      (hbody : d.body = .app1 (.initCell .w32) (Structural.summary.reads[2 + q']'(by simp [Structural.summary]; omega)).addr),
      exactVal (envAt env 0 t' k) M₀ (.app2 (.readOf d.group d.site d.part) (.var .tid) (.var (.iter 0))) =
        some (.num .fp32 (i.dq_accum ⟨k, hk⟩ b_f i_f h_f d_f : ExtReal 𝕜)) := by
    intro d hd hdep q' hq' hq_eq hg_eq hbody
    rw [exactVal_readOf hruns hagree0 hd htid_at hiter_at, hdep, hbody]
    obtain ⟨a, ha, ha0, _, hml⟩ := hload_r q' 0 hq' (by decide)
    have hloop_d0 : ∃ lp, (Structural.summary.reads[2 + q']'(by simp [Structural.summary]; omega)).loop = some lp ∧ lp.depth = 0 := by
      rcases q' with _ | _ | _ | _ | _ | _ | _ | _ | q' <;> first | exact ⟨_, rfl, rfl⟩ | omega
    obtain ⟨lp, hlp, hdep0⟩ := hloop_d0
    rw [hlp] at ha
    have hcta := envCtaAgree_envAt_cutIterEnv (t' := t') (k' := k) hdep0 hbase
    have haddr_props :
        noMathOps (Structural.summary.reads[2 + q']'(by simp [Structural.summary]; omega)).addr = true ∧
        hasCallTerm (Structural.summary.reads[2 + q']'(by simp [Structural.summary]; omega)).addr = false := by
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp read_addr_props_all 0 (by decide)) q' (List.mem_range.mpr hq')
      rw [Nat.mul_zero, Nat.add_zero, List.getElem?_eq_getElem (by simp [Structural.summary]; omega)] at h1
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact ⟨h1.1.1, h1.1.2⟩
    have ha' : exactVal (envAt env 0 t' k) M₀ (Structural.summary.reads[2 + q']'(by simp [Structural.summary]; omega)).addr = some (.int a) := by
      set addrQ := (Structural.summary.reads[2 + q']'(by simp [Structural.summary]; omega)).addr
      have hcta0 : EnvCtaAgree (cutIterEnv cuts L cid t' (some lp) k) (envAt env 0 t' k) := hdep0 ▸ hcta
      rw [exactVal, readExp_of_noMathOps haddr_props.1, hcta0.evalVal_eq haddr_props.2]
      exact evalVal_of_evalInt ha
    rw [exactVal_initCell ha' ha0]
    exact hml hq_eq hg_eq
  -- Helper for `fd_0..fd_7`: `d.body = .app1 (.initCell .w32) (add.s.w64 base (mulLo.u.w64 pv 128))` where `base = r[2 + 8*baseG + q'].addr`!
  have h_fd : ∀ (d : ReadDefSummary) (hd : d ∈ Numerics.summary.familyDefs) (hdep : d.depth = 0)
      (s0 : Nat) (hidxs : d.indices = [.partIndex s0 0]) (p q' g' baseG : Nat)
      (hp : p < 4) (hq' : q' < 8) (hg' : g' < 4) (hbg : baseG < 2)
      (hq_eq : q' = q) (hg_eq : g' = g)
      (hbody : d.body = .app1 (.initCell .w32)
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (Structural.summary.reads[2 + 8 * baseG + q']'(by simp [Structural.summary]; omega)).addr
          (.app2 (.ibin .mulLo { basic := .u, width := .w64 }) (.var (.partIndex s0 0)) (.const 128))))
      (hrel : if p = 0 then (8 * g' + q' = 8 * baseG + q')
              else (Structural.summary.reads[2 + 8 * g' + q']'(by simp [Structural.summary]; omega)).addr =
                .app2 (.ibin .add { basic := .b, width := .w64 })
                  (Structural.summary.reads[2 + 8 * baseG + q']'(by simp [Structural.summary]; omega)).addr
                  (.const (128 * (p : ℤ)))),
      exactVal (envAt env 0 t' k) M₀
        (.app3 (.familyReadOf d.group d.site d.part) (.var .tid) (.var (.iter 0)) (.app2 .idxCons (.const p) (.const 0))) =
        some (.num .fp32 (i.dq_accum ⟨k, hk⟩ b_f i_f h_f d_f : ExtReal 𝕜)) := by
    intro d hd hdep s0 hidxs p q' g' baseG hp hq' hg' hbg hq_eq hg_eq hbody hrel
    rw [exactVal_familyReadOf hruns hagree0 hd htid_at hiter_at (indexInts_singleton_const _ _) (by simp [hidxs]),
      hdep, hidxs, hbody]
    obtain ⟨a_base, ha_base, ha_base0, ha_baselt, hml_base⟩ := hload_r q' baseG hq' (by omega)
    obtain ⟨a_tgt, ha_tgt, ha_tgt0, _, hml_tgt⟩ := hload_r q' g' hq' hg'
    have hbase_props :
        let rB := Structural.summary.reads[2 + 8 * baseG + q']'(by simp [Structural.summary]; omega)
        let rT := Structural.summary.reads[2 + 8 * g' + q']'(by simp [Structural.summary]; omega)
        noMathOps rB.addr = true ∧ hasCallTerm rB.addr = false ∧ noPartIndex rB.addr = true ∧
        ∃ lpB, rB.loop = some lpB ∧ lpB.depth = 0 ∧ rT.loop = some lpB := by
      have hB := List.all_eq_true.mp (List.all_eq_true.mp read_addr_props_all baseG (List.mem_range.mpr (by omega))) q' (List.mem_range.mpr hq')
      rw [List.getElem?_eq_getElem (by simp [Structural.summary]; omega)] at hB
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hB
      have hlp_same : ∃ lpB, (Structural.summary.reads[2 + 8 * baseG + q']'(by simp [Structural.summary]; omega)).loop = some lpB ∧
          lpB.depth = 0 ∧ (Structural.summary.reads[2 + 8 * g' + q']'(by simp [Structural.summary]; omega)).loop = some lpB := by
        have h1 : ∀ (g0 q0 : Nat) (hg0 : g0 < 4) (hq0 : q0 < 8),
            (Structural.summary.reads[2 + 8 * g0 + q0]'(by simp [Structural.summary]; omega)).loop =
            (Structural.summary.reads[2]'(by simp [Structural.summary])).loop := by
          intro g0 q0 hg0 hq0
          rcases g0 with _ | _ | _ | _ | g0 <;>
            first | (rcases q0 with _ | _ | _ | _ | _ | _ | _ | _ | q0 <;> first | rfl | omega) | omega
        rw [h1 baseG q' (by omega) hq', h1 g' q' hg' hq']
        exact ⟨_, rfl, rfl, rfl⟩
      exact ⟨hB.1.1, hB.1.2, hB.2, hlp_same⟩
    obtain ⟨hnmB, hncB, hnpB, lpB, hlpB, hdepB, hloopEq⟩ := hbase_props
    rw [hlpB] at ha_base
    have hcta0 : EnvCtaAgree (cutIterEnv cuts L cid t' (some lpB) k) (envAt env 0 t' k) :=
      hdepB ▸ envCtaAgree_envAt_cutIterEnv (t' := t') (k' := k) hdepB hbase
    have heq_base :
        (Structural.summary.reads[2 + 8 * baseG + q']'(by simp [Structural.summary]; omega)).addr.evalVal
          (envAtIndices env 0 t' k [.partIndex s0 0] [(p : ℤ)]) M₀ =
        (Structural.summary.reads[2 + 8 * baseG + q']'(by simp [Structural.summary]; omega)).addr.evalVal
          (cutIterEnv cuts L cid t' (some lpB) k) M₀ := by
      rw [evalVal_eq_of_noPartIndex (envAtIndices_eq_envAt_of_not_partIndex env 0 t' k s0 0 (p : ℤ)) hnpB hncB,
        hcta0.evalVal_eq hncB]
    have hpv : envAtIndices env 0 t' k [.partIndex s0 0] [(p : ℤ)] (.partIndex s0 0) = some (.int (p : ℤ)) := by
      simp [envAtIndices]
    have haddr_ex := evalInt_add_s64_part128 hnmB heq_base ha_base hpv hp
    have ha_eq : (a_base + 128 * (p : ℤ)) % 2 ^ 64 = a_tgt := by
      by_cases hp0 : p = 0
      · simp only [hp0, ↓reduceIte] at hrel
        have hidx_eq : 2 + 8 * g' + q' = 2 + 8 * baseG + q' := by omega
        rw [hloopEq] at ha_tgt
        have hr_eq : Structural.summary.reads[2 + 8 * g' + q']'(by simp [Structural.summary]; omega) =
            Structural.summary.reads[2 + 8 * baseG + q']'(by simp [Structural.summary]; omega) := by
          congr 1
        rw [hr_eq, ha_base] at ha_tgt
        cases ha_tgt
        simp only [hp0, Nat.cast_zero, mul_zero, add_zero]
        exact Int.emod_eq_of_lt ha_base0 ha_baselt
      · simp only [hp0, ↓reduceIte] at hrel
        rw [hloopEq, hrel] at ha_tgt
        have hcalc := evalInt_add_b64_const ha_base (by omega : (0 : ℤ) ≤ 128 * (p : ℤ)) (by omega)
        rw [hcalc] at ha_tgt
        cases ha_tgt
        rfl
    rw [ha_eq] at haddr_ex
    rw [exactVal_initCell haddr_ex ha_tgt0]
    exact hml_tgt hq_eq hg_eq
  -- Dispatch all 32 `(g, q)` cases in one uniform case split!
  rcases g with _ | _ | _ | _ | g
  · rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q
    · exact h_fd Numerics.fd_1 (by simp [Numerics.summary]) rfl 162 rfl 0 0 0 0 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_0 (by simp [Numerics.summary]) rfl 164 rfl 0 1 0 0 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_rd Numerics.rd_5 (by simp [Numerics.summary]) rfl 2 (by decide) rfl rfl rfl
    · exact h_rd Numerics.rd_4 (by simp [Numerics.summary]) rfl 3 (by decide) rfl rfl rfl
    · exact h_rd Numerics.rd_1 (by simp [Numerics.summary]) rfl 4 (by decide) rfl rfl rfl
    · exact h_rd Numerics.rd_0 (by simp [Numerics.summary]) rfl 5 (by decide) rfl rfl rfl
    · exact h_rd Numerics.rd_3 (by simp [Numerics.summary]) rfl 6 (by decide) rfl rfl rfl
    · exact h_rd Numerics.rd_2 (by simp [Numerics.summary]) rfl 7 (by decide) rfl rfl rfl
    · omega
  · rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q
    · exact h_fd Numerics.fd_1 (by simp [Numerics.summary]) rfl 162 rfl 1 0 1 0 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_0 (by simp [Numerics.summary]) rfl 164 rfl 1 1 1 0 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_3 (by simp [Numerics.summary]) rfl 182 rfl 0 2 1 1 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_2 (by simp [Numerics.summary]) rfl 184 rfl 0 3 1 1 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_5 (by simp [Numerics.summary]) rfl 186 rfl 0 4 1 1 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_4 (by simp [Numerics.summary]) rfl 188 rfl 0 5 1 1 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_7 (by simp [Numerics.summary]) rfl 190 rfl 0 6 1 1 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_6 (by simp [Numerics.summary]) rfl 192 rfl 0 7 1 1 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · omega
  · rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q
    · exact h_fd Numerics.fd_1 (by simp [Numerics.summary]) rfl 162 rfl 2 0 2 0 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_0 (by simp [Numerics.summary]) rfl 164 rfl 2 1 2 0 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_3 (by simp [Numerics.summary]) rfl 182 rfl 1 2 2 1 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_2 (by simp [Numerics.summary]) rfl 184 rfl 1 3 2 1 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_5 (by simp [Numerics.summary]) rfl 186 rfl 1 4 2 1 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_4 (by simp [Numerics.summary]) rfl 188 rfl 1 5 2 1 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_7 (by simp [Numerics.summary]) rfl 190 rfl 1 6 2 1 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_6 (by simp [Numerics.summary]) rfl 192 rfl 1 7 2 1 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · omega
  · rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q
    · exact h_fd Numerics.fd_1 (by simp [Numerics.summary]) rfl 162 rfl 3 0 3 0 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_0 (by simp [Numerics.summary]) rfl 164 rfl 3 1 3 0 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_3 (by simp [Numerics.summary]) rfl 182 rfl 2 2 3 1 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_2 (by simp [Numerics.summary]) rfl 184 rfl 2 3 3 1 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_5 (by simp [Numerics.summary]) rfl 186 rfl 2 4 3 1 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_4 (by simp [Numerics.summary]) rfl 188 rfl 2 5 3 1 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_7 (by simp [Numerics.summary]) rfl 190 rfl 2 6 3 1 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · exact h_fd Numerics.fd_6 (by simp [Numerics.summary]) rfl 192 rfl 2 7 3 1 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    · omega
  · omega

/-- Exact evaluation of all 32 accumulation folds (`reg = 289 - (8*g + q)`) to `∑ s : Fin sz.Nsplit, dq_accum[s, b, i, h, d]`. -/
private theorem fold_val {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env env' : Var → Option (Val 𝕜)} {cid : Dim3} {t t' : Nat}
    (cf : ConvFacts L M₀ sz i)
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hM : MemIntFits M₀)
    (hspec : (memSpec (𝕜 := 𝕜)).Specialized L)
    (hmem : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    (hpre_mem : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hcuts : Structural.summary.CutValSatisfies L M₀ cuts)
    (hgrid_t : InGrid L 256 cid t) (ht' : t' < 256)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀)
    (hagree : EnvGlobalAgree env env')
    (htid' : env' .tid = some (.int t'))
    (ht44 : exactVal env M₀ Numerics.t_44 = some (.int 1))
    {q g : Nat} (hq : q < 8) (hg : g < 4)
    {b_f : Fin sz.B} {i_f : Fin (sz.seqlen_q b_f)} {h_f : Fin sz.H} {d_f : Fin sz.D}
    (hb_eq : (b_f : ℤ) = (cid.y : ℤ))
    (hi_eq : (i_f : ℤ) = ((64 * cid.x + readRowBase q t' : Nat) : ℤ))
    (hh_eq : (h_f : ℤ) = (cid.z : ℤ))
    (hd_eq : (d_f : ℤ) = (readColVal q g t' : ℤ)) :
    exactVal env' M₀ (.app2 (.carried 148 3 (289 - (8 * g + q))) (.var .tid) Numerics.t_98) =
      some (.num .fp32 ((∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d_f : 𝕜) : ExtReal 𝕜)) := by
  have hp648_env : env (.param 648 .w32) = some (.int (sz.Nsplit : ℤ)) := by
    rw [hbase (.param 648 .w32) rfl]
    simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv, cf.hload_648]
  have hp648_env' : env' (.param 648 .w32) = some (.int (sz.Nsplit : ℤ)) := by
    rw [hagree (.param 648 .w32) rfl, hp648_env]
  have ht98_env' : exactVal env' M₀ Numerics.t_98 = some (.int (sz.Nsplit : ℤ)) :=
    exactVal_t98_of_param hp648_env' cf.hNsplit.1 cf.hNsplit.2
  have ht98_loop : ∀ k : ℕ, k < sz.Nsplit →
      Numerics.t_98.evalVal (envAt env 0 (t' : ℤ) (k : ℤ)) M₀ = some (.int (sz.Nsplit : ℤ)) := by
    intro k _
    have hp648_at : envAt env 0 (t' : ℤ) (k : ℤ) (.param 648 .w32) = some (.int (sz.Nsplit : ℤ)) := by
      simp [envAt, hp648_env]
    have h := exactVal_t98_of_param (M₀ := M₀) hp648_at cf.hNsplit.1 cf.hNsplit.2
    rw [exactVal, readExp_of_noMathOps rfl] at h
    exact h
  let aFn : ℕ → 𝕜 := fun k => if hk : k < sz.Nsplit then i.dq_accum ⟨k, hk⟩ b_f i_f h_f d_f else 0
  have hsum_eq : ∑ k ∈ Finset.range sz.Nsplit, aFn k = ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d_f := by
    simpa [aFn] using (Finset.sum_fin_eq_sum_range (fun sp : Fin sz.Nsplit => i.dq_accum sp b_f i_f h_f d_f)).symm
  have hrun_f : ∀ (f : FoldSummary) (hf : f ∈ Numerics.summary.folds)
      (hsite : f.site = 148) (hreg : f.reg = (3, 289 - (8 * g + q))) (hdep : f.depth = 0)
      (hth : f.thread = .var .tid) (hinit : f.init = .const 0) (htrips : f.trips = some Numerics.t_98)
      (term : SymTerm)
      (hupd : f.update = .app2 (.fbin .add { rnd := none, ftz := true, sat := false, approx := false, full := false } .f32)
        term (.app2 (.carried 148 3 (289 - (8 * g + q))) (.var .tid) (.var (.iter 0))))
      (hterm : ∀ k : ℕ, (hk : k < sz.Nsplit) →
        exactVal (envAt env 0 (t' : ℤ) (k : ℤ)) M₀ term =
          some (.num .fp32 (i.dq_accum ⟨k, hk⟩ b_f i_f h_f d_f : ExtReal 𝕜))),
      exactVal env' M₀ (.app2 (.carried 148 3 (289 - (8 * g + q))) (.var .tid) Numerics.t_98) =
        some (.num .fp32 ((∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d_f : 𝕜) : ExtReal 𝕜)) := by
    intro f hf hsite hreg hdep hth hinit htrips term hupd hterm
    have h1 := exactVal_sumFold_fp32 (N_sum := Numerics.summary) (f := f) (a := aFn)
      hruns hagree hf hth hinit (by rw [hsite, hreg, hdep]; exact hupd) rfl htrips cf.hNsplit.1
      (by rw [exactVal_var, htid']) ht98_env'
      (by rw [hdep]; exact ht98_loop)
      (fun k hk => by
        rw [hdep]
        refine ⟨_, hterm k hk, ?_⟩
        simp [aFn, hk, FP.ofVal])
    rw [hsite, hreg, hsum_eq] at h1
    exact h1
  have hft : ∀ k : ℕ, (hk : k < sz.Nsplit) → _ := fun k hk =>
    fold_term_val cf hL hM hspec hmem hpre_mem hpre hcuts hgrid_t ht' hk hbase hruns ht44 hq hg hb_eq hi_eq hh_eq hd_eq
  rcases g with _ | _ | _ | _ | g
  · rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q
    · exact hrun_f Numerics.fold_17 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_16 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_19 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_18 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_5  (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_4  (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_7  (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_6  (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · omega
  · rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q
    · exact hrun_f Numerics.fold_9  (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_8  (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_11 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_10 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_25 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_24 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_27 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_26 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · omega
  · rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q
    · exact hrun_f Numerics.fold_1  (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_0  (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_3  (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_2  (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_13 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_12 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_15 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_14 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · omega
  · rcases q with _ | _ | _ | _ | _ | _ | _ | _ | q
    · exact hrun_f Numerics.fold_21 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_20 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_23 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_22 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_29 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_28 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_31 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · exact hrun_f Numerics.fold_30 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl rfl _ rfl hft
    · omega
  · omega

/-- Evaluates a single `cvtPack .bf16x2 (mul p384 (selp t_97 0 (carried rHi t_98))) (mul p384 (selp t_97 0 (carried rLo t_98)))`. -/
private theorem exactVal_scaled_cvtPack {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {rHi rLo : Nat} {vs : Val 𝕜} {sc yHi yLo : 𝕜} {N : Nat}
    (hp648 : env (.param 648 .w32) = some (.int (N : ℤ))) (hN1 : 1 ≤ N) (hN2 : N ≤ 132)
    (hp384 : env (.param 384 .w32) = some vs) (hsc : FP.ofVal .fp32 vs = some (sc : ExtReal 𝕜))
    (hHi : exactVal env M₀ (.app2 (.carried 148 3 rHi) (.var .tid) Numerics.t_98) = some (.num .fp32 (yHi : ExtReal 𝕜)))
    (hLo : exactVal env M₀ (.app2 (.carried 148 3 rLo) (.var .tid) Numerics.t_98) = some (.num .fp32 (yLo : ExtReal 𝕜))) :
    let m : FMods := { rnd := none, ftz := true, sat := false, approx := false, full := false }
    let mk (r : Nat) := SymTerm.app2 (.fbin .mul m .f32) (.var (.param 384 .w32))
      (.app3 .selp Numerics.t_97 (.const 0) (.app2 (.carried 148 3 r) (.var .tid) Numerics.t_98))
    exactVal env M₀ (.app2 (.cvtPack .bf16x2) (mk rHi) (mk rLo)) =
      some (.pair (.num .bf16 ((sc * yLo : 𝕜) : ExtReal 𝕜)) (.num .bf16 ((sc * yHi : 𝕜) : ExtReal 𝕜))) := by
  have ht97 := exactVal_t97_of_param (M₀ := M₀) hp648 hN1 hN2
  have hsHi : exactVal env M₀ (.app3 .selp Numerics.t_97 (.const 0) (.app2 (.carried 148 3 rHi) (.var .tid) Numerics.t_98)) =
      some (.num .fp32 (yHi : ExtReal 𝕜)) := by
    rw [exactVal_selp_false ht97 (by decide), hHi]
  have hsLo : exactVal env M₀ (.app3 .selp Numerics.t_97 (.const 0) (.app2 (.carried 148 3 rLo) (.var .tid) Numerics.t_98)) =
      some (.num .fp32 (yLo : ExtReal 𝕜)) := by
    rw [exactVal_selp_false ht97 (by decide), hLo]
  let m : FMods := { rnd := none, ftz := true, sat := false, approx := false, full := false }
  have hmHi := exactVal_fbin_mul_f32 (m := m) rfl rfl (by rw [exactVal_var, hp384]) hsHi hsc rfl
  have hmLo := exactVal_fbin_mul_f32 (m := m) rfl rfl (by rw [exactVal_var, hp384]) hsLo hsc rfl
  exact exactVal_cvtPack_bf16x2 hmHi hmLo rfl rfl

private def isPureIntExpr (allowed : List Var) : SymTerm → Bool
  | .const _ => true
  | .var v => allowed.contains v
  | .app2 (.ibin _ _) a b | .app2 (.shl _) a b | .app2 (.shr _) a b =>
    isPureIntExpr allowed a && isPureIntExpr allowed b
  | _ => false

private theorem noMathOps_of_isPureIntExpr {allowed : List Var} :
    ∀ {t : SymTerm}, isPureIntExpr allowed t = true → noMathOps t = true := by
  intro t
  induction t with
  | const _ => intro _; rfl
  | var _ => intro _; rfl
  | unknown => intro h; simp [isPureIntExpr] at h
  | app1 _ _ _ => intro h; simp [isPureIntExpr] at h
  | app3 _ _ _ _ _ _ _ => intro h; simp [isPureIntExpr] at h
  | app2 f a b iha ihb =>
    intro h
    cases f with
    | ibin _ _ | shl _ | shr _ =>
      simp only [isPureIntExpr, Bool.and_eq_true] at h
      simp [noMathOps, iha h.1, ihb h.2]
    | _ => simp [isPureIntExpr] at h

private theorem pureInt_evalVal_eq_eval {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {allowed : List Var}
    (hvars : ∀ v ∈ allowed, ∃ z, env v = some (.int z)) :
    ∀ {t : SymTerm}, isPureIntExpr allowed t = true →
      t.evalVal env M₀ =
        (t.eval (fun v => match env v with | some (.int k) => some k | _ => none)).map .int := by
  intro t
  induction t with
  | const _ => intro _; rfl
  | var v =>
    intro h
    simp only [isPureIntExpr, List.contains_eq_mem, decide_eq_true_eq] at h
    obtain ⟨z, hz⟩ := hvars v h
    simp [SymTerm.evalVal, SymTerm.eval, hz]
  | unknown => intro h; simp [isPureIntExpr] at h
  | app1 _ _ _ => intro h; simp [isPureIntExpr] at h
  | app3 _ _ _ _ _ _ _ => intro h; simp [isPureIntExpr] at h
  | app2 f a b iha ihb =>
    intro h
    cases f with
    | ibin _ _ | shl _ | shr _ =>
      simp only [isPureIntExpr, Bool.and_eq_true] at h
      have ha := iha h.1
      have hb := ihb h.2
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

/-- Evaluates any of the 8 shared-memory producer calls (`site ∈ {319, 323, 325, 327, 329, 331, 333, 335}`)
to the packed `bf16x2` pair `(.num .bf16 (scale * ∑ dqa_lo), .num .bf16 (scale * ∑ dqa_hi))`. -/
private theorem prod_call_val {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env env' : Var → Option (Val 𝕜)} {cid : Dim3} {t pt p' site : Nat}
    {ptTerm pTerm : SymTerm} {allowed : List Var}
    (cf : ConvFacts L M₀ sz i)
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hM : MemIntFits M₀)
    (hspec : (memSpec (𝕜 := 𝕜)).Specialized L)
    (hmem : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    (hpre_mem : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hcuts : Structural.summary.CutValSatisfies L M₀ cuts)
    (hgrid_t : InGrid L 256 cid t) (hpt_lt : pt < 256) (hp'_lt : p' < 2)
    (hsite : site = 319 ∨ site = 323 ∨ site = 325 ∨ site = 327 ∨ site = 329 ∨ site = 331 ∨ site = 333 ∨ site = 335)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀)
    (hagree : EnvGlobalAgree env env')
    (ht44 : exactVal env M₀ Numerics.t_44 = some (.int 1))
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
  have hdispatch : ∀ (d : ReadDefSummary) (hd : d ∈ Numerics.summary.familyDefs)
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
          (.app3 .selp Numerics.t_97 (.const 0) (.app2 (.carried 148 3 r) (.var .tid) Numerics.t_98))
        .app3 .selp (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.partIndex site 0)) (.const 0))
          (.app2 (.cvtPack .bf16x2) (mk (289 - (8 * g1 + q1))) (mk (289 - (8 * g0 + q0))))
          (.app2 (.cvtPack .bf16x2) (mk (289 - (8 * g3 + q3))) (mk (289 - (8 * g2 + q2))))),
      exactVal env' M₀ (.app3 (.familyReadOf 0 site 0) ptTerm (.var (.iter 0)) (.app2 .idxCons pTerm (.const 0))) =
        some (.pair
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d_lo : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d_hi : 𝕜) : ExtReal 𝕜))) := by
    intro d hd hg0 hs hp0 hdep hidxs q0 g0 q1 g1 q2 g2 q3 g3 hq0 hg0' hq1 hg1' hq2 hg2' hq3 hg3' hprod0 hprod1 hbody
    have hfn_eq : Fn3.familyReadOf 0 site 0 = Fn3.familyReadOf d.group d.site d.part := by rw [hg0, hs, hp0]
    rw [hfn_eq, exactVal_familyReadOf hruns hagree hd hpt hiter his (by simp [hidxs]),
      hdep, hidxs, hbody]
    set envP := envAtIndices env 0 (pt : ℤ) 0 [.partIndex site 0] [(p' : ℤ)]
    have hagreeP : EnvGlobalAgree env envP := (EnvGlobalAgree.refl env).envAtIndices 0 (pt : ℤ) 0 rfl [(p' : ℤ)]
    have htidP : envP .tid = some (.int pt) := rfl
    have hp648P : envP (.param 648 .w32) = some (.int (sz.Nsplit : ℤ)) := hp648_env
    have hp384P : envP (.param 384 .w32) = some vs := hp384_env
    have hpiP : envP (.partIndex site 0) = some (.int (p' : ℤ)) := by
      simp [envP, envAtIndices, List.lookup]
    rcases p' with _ | _ | p'
    · have hcond : exactVal envP M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.partIndex site 0)) (.const 0)) = some (.int 1) :=
        exactVal_app2_int rfl (by rw [exactVal_var, hpiP]) (exactVal_const _ _ _) rfl
      rw [exactVal_selp_true hcond]
      rw [hprod0] at hi_lo hi_hi hd_lo hd_hi
      have hLo := fold_val cf hL hM hspec hmem hpre_mem hpre hcuts hgrid_t hpt_lt hbase hruns hagreeP htidP ht44 hq0 hg0' hb_eq hi_lo hh_eq hd_lo
      have hHi := fold_val cf hL hM hspec hmem hpre_mem hpre hcuts hgrid_t hpt_lt hbase hruns hagreeP htidP ht44 hq1 hg1' hb_eq hi_hi hh_eq hd_hi
      exact exactVal_scaled_cvtPack hp648P cf.hNsplit.1 cf.hNsplit.2 hp384P hsc hHi hLo
    · have hcond : exactVal envP M₀ (.app2 (.setp .eq { basic := .s, width := .w64 }) (.var (.partIndex site 0)) (.const 0)) = some (.int 0) :=
        exactVal_app2_int rfl (by rw [exactVal_var, hpiP]) (exactVal_const _ _ _) rfl
      rw [exactVal_selp_false hcond (by decide)]
      rw [hprod1] at hi_lo hi_hi hd_lo hd_hi
      have hLo := fold_val cf hL hM hspec hmem hpre_mem hpre hcuts hgrid_t hpt_lt hbase hruns hagreeP htidP ht44 hq2 hg2' hb_eq hi_lo hh_eq hd_lo
      have hHi := fold_val cf hL hM hspec hmem hpre_mem hpre hcuts hgrid_t hpt_lt hbase hruns hagreeP htidP ht44 hq3 hg3' hb_eq hi_hi hh_eq hd_hi
      exact exactVal_scaled_cvtPack hp648P cf.hNsplit.1 cf.hNsplit.2 hp384P hsc hHi hLo
    · omega
  rcases hsite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hdispatch Numerics.fd_9  (by simp [Numerics.summary]) rfl rfl rfl rfl rfl 0 0 1 0 2 0 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  · exact hdispatch Numerics.fd_10 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl 0 1 1 1 2 1 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  · exact hdispatch Numerics.fd_15 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl 4 0 5 0 6 0 7 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  · exact hdispatch Numerics.fd_16 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl 4 1 5 1 6 1 7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  · exact hdispatch Numerics.fd_12 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl 0 2 1 2 2 2 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  · exact hdispatch Numerics.fd_13 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl 0 3 1 3 2 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  · exact hdispatch Numerics.fd_17 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl 4 2 5 2 6 2 7 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
  · exact hdispatch Numerics.fd_18 (by simp [Numerics.summary]) rfl rfl rfl rfl rfl 4 3 5 3 6 3 7 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl

/-! ## 6. Shared-Memory Consumer Evaluation (`fd_8`, `fd_11`, `fd_14`) & Main `final_values` Theorem -/

private theorem exactVal_and_u64_const {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {xv m : Nat} (hxv : xv < 2 ^ 32) (hm : m < 2 ^ 32)
    (hx : exactVal env M₀ x = some (.int xv)) :
    exactVal env M₀ (.app2 (.ibin .and { basic := .u, width := .w64 }) x (.const m)) =
      some (.int ((xv &&& m : Nat) : ℤ)) :=
  exactVal_and_w64_c hxv hm hx

private theorem exactVal_shr_u64_8 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {xv : Nat} (hxv : xv < 512)
    (hx : exactVal env M₀ x = some (.int xv)) :
    exactVal env M₀ (.app2 (.shr { basic := .u, width := .w64 }) x (.const 8)) =
      some (.int ((xv >>> 8 : Nat) : ℤ)) :=
  exactVal_shr_u64_c hx (by omega) 8 (by decide)

private theorem exactVal_xor_u32_const {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {xv c : Nat} (hxv : xv < 2 ^ 20) (hc : c < 2 ^ 20)
    (hx : exactVal env M₀ x = some (.int xv)) :
    exactVal env M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) x (.const c)) =
      some (.int ((xv ^^^ c : Nat) : ℤ)) :=
  exactVal_xor_u32_n hxv hc hx (exactVal_const _ _ _)

private theorem exactVal_add_u32_4 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {xv : Nat} (hxv : xv < 2 ^ 20)
    (hx : exactVal env M₀ x = some (.int xv)) :
    exactVal env M₀ (.app2 (.ibin .add { basic := .u, width := .w32 }) x (.const 4)) =
      some (.int ((xv + 4 : Nat) : ℤ)) := by
  refine exactVal_app2_int rfl hx (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map]
  simp only [reduceCtorEq, ↓reduceIte]
  congr 1
  rw [show (xv : ℤ) + 4 = ((xv + 4 : Nat) : ℤ) by push_cast; ring]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)

private theorem exactVal_sub_u64_const {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {xv c : Nat} (hxv : xv < 2 ^ 20) (hc : c < 2 ^ 20)
    (hx : exactVal env M₀ x = some (.int xv)) :
    exactVal env M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) x (.const c)) =
      some (.int (subU64Nat xv c : ℤ)) := by
  refine exactVal_app2_int rfl hx (exactVal_const _ _ _) ?_
  dsimp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map, subU64Nat]
  simp only [reduceCtorEq, ↓reduceIte]
  congr 1
  split_ifs with hle
  · have : (xv : ℤ) - (c : ℤ) = ((xv - c : Nat) : ℤ) := by omega
    rw [this]; exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
  · have h1 : (2 ^ 64 + xv - c : Nat) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : (xv : ℤ) - (c : ℤ) + 1 * 2 ^ 64 = ((2 ^ 64 + xv - c : Nat) : ℤ) := by omega
    rw [← Int.add_mul_emod_self_right (a := (xv : ℤ) - (c : ℤ)) (b := 1) (c := 2 ^ 64), h2]
    exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast h1)

private theorem swizInvNat_lt_512 (x : Nat) : swizInvNat x < 512 := by
  simp only [swizInvNat]
  have hb : ∀ k, ((x >>> k) &&& 1) < 2 := fun k => Nat.lt_succ_of_le Nat.and_le_right
  have hx1 : ∀ a b : Nat, a < 2 → b < 2 → a ^^^ b < 2 := fun a b ha hb => Nat.xor_lt_two_pow (n := 1) ha hb
  have hsh : ∀ a k : Nat, a < 2 → k ≤ 8 → a <<< k < 512 := by
    intro a k ha hk; rw [Nat.shiftLeft_eq]
    have h1 : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hk
    have h2 : a * 2 ^ k ≤ 1 * 2 ^ 8 := Nat.mul_le_mul (by omega) h1
    omega
  have hx9 : ∀ a b : Nat, a < 512 → b < 512 → a ^^^ b < 512 :=
    fun a b ha hb => Nat.xor_lt_two_pow (n := 9) ha hb
  exact hx9 _ _ (hx9 _ _ (hx9 _ _ (hx9 _ _ (hx9 _ _ (hx9 _ _ (hx9 _ _ (hx9 _ _
    (by have := hb 2; omega)
    (hsh _ 1 (hb 3) (by decide)))
    (hsh _ 2 (hb 7) (by decide)))
    (hsh _ 3 (hb 8) (by decide)))
    (hsh _ 4 (hb 6) (by decide)))
    (hsh _ 5 (hb 11) (by decide)))
    (hsh _ 6 (hx1 _ _ (hb 4) (hb 7)) (by decide)))
    (hsh _ 7 (hx1 _ _ (hb 5) (hb 8)) (by decide)))
    (hsh _ 8 (hb 10) (by decide))

private theorem subU64Nat_lt (a c : Nat) (ha : a < 2 ^ 20) (hc : c < 2 ^ 20) : subU64Nat a c < 2 ^ 64 := by
  simp only [subU64Nat]; split_ifs
  · omega
  · exact Nat.mod_lt _ (by decide)

private theorem eval_fd8_write {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t p : Nat}
    (cf : ConvFacts L M₀ sz i)
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hM : MemIntFits M₀)
    (hspec : (memSpec (𝕜 := 𝕜)).Specialized L)
    (hmem : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    (hpre_mem : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hcuts : Structural.summary.CutValSatisfies L M₀ cuts)
    (hgrid_t : InGrid L 256 cid t) (hp : p < 2)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀)
    (ht44 : exactVal env M₀ Numerics.t_44 = some (.int 1))
    {b_f : Fin sz.B} {i_f : Fin (sz.seqlen_q b_f)} {h_f : Fin sz.H} {d0 d1 d2 d3 : Fin sz.D}
    (hb_eq : (b_f : ℤ) = (cid.y : ℤ))
    (hi_eq : (i_f : ℤ) = ((64 * cid.x + t / 8 : Nat) : ℤ))
    (hh_eq : (h_f : ℤ) = (cid.z : ℤ))
    (hd0 : (d0 : ℤ) = (((t % 8) * 8 + p * 4 : Nat) : ℤ))
    (hd1 : (d1 : ℤ) = (((t % 8) * 8 + p * 4 + 1 : Nat) : ℤ))
    (hd2 : (d2 : ℤ) = (((t % 8) * 8 + p * 4 + 2 : Nat) : ℤ))
    (hd3 : (d3 : ℤ) = (((t % 8) * 8 + p * 4 + 3 : Nat) : ℤ)) :
    let val (d : Fin sz.D) : Val 𝕜 :=
      .num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d : 𝕜) : ExtReal 𝕜)
    exactVal env M₀ (.app3 (.familyReadOf 0 367 0) (.var .tid) (.var (.iter 0)) (.app2 .idxCons (.const p) (.const 0))) =
      some (.pair (.pair (val d0) (val d1)) (.pair (val d2) (val d3))) := by
  have ht_lt : t < 256 := hgrid_t.2.2.2
  have htid_env : env .tid = some (.int t) := by
    rw [hbase .tid rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
  have hiter_env : env (.iter 0) = some (.int 0) := by
    rw [hbase (.iter 0) rfl]; simp [writeBaseEnv, envAt]
  rw [show Fn3.familyReadOf 0 367 0 = Fn3.familyReadOf Numerics.fd_8.group Numerics.fd_8.site Numerics.fd_8.part from rfl,
    exactVal_familyReadOf hruns (EnvGlobalAgree.refl env) (d := Numerics.fd_8) (by simp [Numerics.summary])
    (by rw [exactVal_var, htid_env]) (by rw [exactVal_var, hiter_env]) (indexInts_singleton_const _ _) rfl]
  dsimp only [Numerics.fd_8, Numerics.t_96]
  set envF := envAtIndices env 0 (t : ℤ) 0 [.partIndex 367 0] [(p : ℤ)]
  have hagreeF : EnvGlobalAgree env envF := (EnvGlobalAgree.refl env).envAtIndices 0 (t : ℤ) 0 rfl [(p : ℤ)]
  have htidF : envF .tid = some (.int t) := rfl
  have hiterF : exactVal envF M₀ (.var (.iter 0)) = some (.int 0) := by
    rw [exactVal_var]; rfl
  have hpiF : envF (.partIndex 367 0) = some (.int (p : ℤ)) := rfl
  have ht44F : exactVal envF M₀ Numerics.t_44 = some (.int 1) := by
    rw [exactVal, readExp_of_noMathOps rfl] at ht44 ⊢
    rw [evalVal_eq_of_noLocalVars hagreeF rfl]; exact ht44
  have ht49_val := eval_t49_exact (M₀ := M₀) htidF ht_lt
  have ht49_b : t49Val t < 4096 := of_decide_eq_true (List.all_eq_true.mp t49_lt t (List.mem_range.mpr ht_lt))
  have ht50 : exactVal envF M₀ Numerics.t_50 = some (.int ((t49Val t + p * 8 : Nat) : ℤ)) :=
    exactVal_add_b32_n (by omega) (by omega) ht49_val
      (exactVal_mulLo_u64_c (c := 8) (by omega) (by decide) (by rw [exactVal_var, hpiF]))
  have hhalf : ∀ (add4 : Nat) (hadd4 : add4 = 0 ∨ add4 = 4)
      (aTerm s0Term s1Term b0Term b1Term pt0Term pt1Term p0Term p1Term selpTerm : SymTerm)
      (dL dH : Fin sz.D),
      let a := t49Val t + p * 8 + add4
      exactVal envF M₀ aTerm = some (.int (a : ℤ)) →
      exactVal envF M₀ s0Term = some (.int (swizInvNat a : ℤ)) →
      exactVal envF M₀ s1Term = some (.int (swizInvNat (a ^^^ 64) : ℤ)) →
      exactVal envF M₀ b0Term = some (.int (if swizBranchHit a a 0 576 then 1 else 0)) →
      exactVal envF M₀ b1Term = some (.int (if swizBranchHit a (a ^^^ 64) 64 448 then 1 else 0)) →
      exactVal envF M₀ pt0Term = some (.int ((swizInvNat a &&& 255 : Nat) : ℤ)) →
      exactVal envF M₀ pt1Term = some (.int ((swizInvNat (a ^^^ 64) &&& 255 : Nat) : ℤ)) →
      exactVal envF M₀ p0Term = some (.int (((swizInvNat a >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal envF M₀ p1Term = some (.int (((swizInvNat (a ^^^ 64) >>> 8) &&& 1 : Nat) : ℤ)) →
      isPureIntExpr [.tid, .partIndex 367 0] p0Term = true → isPureIntExpr [.tid, .partIndex 367 0] p1Term = true →
      selpTerm = SymTerm.app3 .selp (SymTerm.app2 (.pbin .and) b0Term (SymTerm.app1 .pnot b1Term))
        (.app3 (.familyReadOf 0 319 0) pt0Term (.var (.iter 0)) (.app2 .idxCons p0Term (.const 0)))
        (SymTerm.app3 .selp
          (SymTerm.app2 (.pbin .and) b1Term
            (SymTerm.app2 (.pbin .or) (SymTerm.app1 .pnot b0Term)
              (SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) pt0Term pt1Term)))
          (.app3 (.familyReadOf 0 323 0) pt1Term (.var (.iter 0)) (.app2 .idxCons p1Term (.const 0)))
          (.app1 (.initShared .w32) aTerm)) →
      (dL : ℤ) = (((t % 8) * 8 + p * 4 + (if add4 == 0 then 0 else 2) : Nat) : ℤ) →
      (dH : ℤ) = (((t % 8) * 8 + p * 4 + (if add4 == 0 then 0 else 2) + 1 : Nat) : ℤ) →
      exactVal envF M₀ selpTerm =
        some (.pair
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dL : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dH : 𝕜) : ExtReal 𝕜))) := by
    intro add4 hadd4 aTerm s0Term s1Term b0Term b1Term pt0Term pt1Term p0Term p1Term selpTerm dL dH
    dsimp only
    intro haT hs0 hs1 hb0 hb1 hpt0 hpt1 hp0 hp1 hnp0 hnp1 hselp hdL hdH
    have hchk : checkFd8Half p add4 t = true := by
      have h1 := List.all_eq_true.mp fd8_check_all p (List.mem_range.mpr hp)
      have h2 := List.all_eq_true.mp h1 add4 (by rcases hadd4 with rfl | rfl <;> simp)
      exact List.all_eq_true.mp h2 t (List.mem_range.mpr ht_lt)
    dsimp only [checkFd8Half] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hxor, hbr⟩ := hchk
    rw [hselp, exactVal_selp2 hb0 hb1 hpt0 hpt1 hxor]
    have hvarsF : ∀ v ∈ ([.tid, .partIndex 367 0] : List Var), ∃ w, envF v = some (.int w) := by
      intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨t, htidF⟩
      · exact ⟨p, hpiF⟩
    cases hm0 : swizBranchHit (t49Val t + p * 8 + add4) (t49Val t + p * 8 + add4) 0 576
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbr ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hbr
      refine prod_call_val cf hL hM hspec hmem hpre_mem hpre hcuts hgrid_t hpt_lt
        (Nat.lt_succ_of_le Nat.and_le_right) (by omega) hbase hruns hagreeF ht44 hpt1 hiterF hp1 hvarsF hnp1
        hb_eq ?_ ?_ hh_eq ?_ ?_
      · rw [hi_eq, hrL]
      · rw [hi_eq, hrH]
      · rw [hdL, hcL]
      · rw [hdH, hcH]
    · simp only [hm0, ↓reduceIte, decide_eq_true_eq] at hbr ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hbr
      refine prod_call_val cf hL hM hspec hmem hpre_mem hpre hcuts hgrid_t hpt_lt
        (Nat.lt_succ_of_le Nat.and_le_right) (by omega) hbase hruns hagreeF ht44 hpt0 hiterF hp0 hvarsF hnp0
        hb_eq ?_ ?_ hh_eq ?_ ?_
      · rw [hi_eq, hrL]
      · rw [hi_eq, hrH]
      · rw [hdL, hcL]
      · rw [hdH, hcH]
  -- Evaluate `t_72` (`add4 = 0`) and `t_95` (`add4 = 4`), then `exactVal_pack_b64`:
  have ha0 : exactVal envF M₀ Numerics.t_50 = some (.int ((t49Val t + p * 8 + 0 : Nat) : ℤ)) := ht50
  have hs53 : exactVal envF M₀ Numerics.t_53 = some (.int (swizInvNat (t49Val t + p * 8 + 0) : ℤ)) :=
    exactVal_swizInv ha0 (by omega)
  have hf56 : exactVal envF M₀ Numerics.t_56 = some (.int (if swizBranchHit (t49Val t + p * 8 + 0) (t49Val t + p * 8 + 0) 0 576 then 1 else 0)) := by
    have h : exactVal envF M₀ Numerics.t_56 = some (.int (if swizFwdNat 0 576 (swizInvNat (t49Val t + p * 8 + 0)) == t49Val t + p * 8 + 0 then 1 else 0)) :=
      exactVal_swizFwd0 ht44F hs53 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt57 := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (t49Val t + p * 8 + 0); omega) (by decide) hs53
  have hb58 := exactVal_branchCond ht44F hf56 hpt57 htidF
  have hx59 : exactVal envF M₀ Numerics.t_59 = some (.int (((t49Val t + p * 8 + 0) ^^^ 64 : Nat) : ℤ)) :=
    exactVal_xor_u32_const (by omega) (by decide) ha0
  have hx59_lt : (t49Val t + p * 8 + 0) ^^^ 64 < 2 ^ 20 := Nat.xor_lt_two_pow (by omega) (by decide)
  have hs62 : exactVal envF M₀ Numerics.t_62 = some (.int (swizInvNat ((t49Val t + p * 8 + 0) ^^^ 64) : ℤ)) :=
    exactVal_swizInv hx59 (by omega)
  have hf65 : exactVal envF M₀ Numerics.t_65 = some (.int (if swizBranchHit (t49Val t + p * 8 + 0) ((t49Val t + p * 8 + 0) ^^^ 64) 64 448 then 1 else 0)) := by
    have h : exactVal envF M₀ Numerics.t_65 = some (.int (if swizFwdNat 64 448 (swizInvNat ((t49Val t + p * 8 + 0) ^^^ 64)) == t49Val t + p * 8 + 0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 64) (c4 := 448) (by decide) (by decide) ht44F hs62 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt66 := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 ((t49Val t + p * 8 + 0) ^^^ 64); omega) (by decide) hs62
  have hb67 := exactVal_branchCond ht44F hf65 hpt66 htidF
  have hp55 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (t49Val t + p * 8 + 0)) 8; have := swizInvNat_lt_512 (t49Val t + p * 8 + 0); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs53)
  have hp64 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat ((t49Val t + p * 8 + 0) ^^^ 64)) 8; have := swizInvNat_lt_512 ((t49Val t + p * 8 + 0) ^^^ 64); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs62)
  have ht72 := hhalf 0 (Or.inl rfl) Numerics.t_50 Numerics.t_53 Numerics.t_62 Numerics.t_58 Numerics.t_67 Numerics.t_57 Numerics.t_66 _ _ Numerics.t_72 d0 d1
    ha0 hs53 hs62 hb58 hb67 hpt57 hpt66 hp55 hp64 (by decide) (by decide) rfl (by simpa using hd0) (by simpa using hd1)
  -- Second half (`add4 = 4`):
  have ha4 : exactVal envF M₀ Numerics.t_73 = some (.int ((t49Val t + p * 8 + 4 : Nat) : ℤ)) :=
    exactVal_add_u32_4 (by omega) ht50
  have hs76 : exactVal envF M₀ Numerics.t_76 = some (.int (swizInvNat (t49Val t + p * 8 + 4) : ℤ)) :=
    exactVal_swizInv ha4 (by omega)
  have hf79 : exactVal envF M₀ Numerics.t_79 = some (.int (if swizBranchHit (t49Val t + p * 8 + 4) (t49Val t + p * 8 + 4) 0 576 then 1 else 0)) := by
    have h : exactVal envF M₀ Numerics.t_79 = some (.int (if swizFwdNat 0 576 (swizInvNat (t49Val t + p * 8 + 4)) == t49Val t + p * 8 + 4 then 1 else 0)) :=
      exactVal_swizFwd0 ht44F hs76 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt80 := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (t49Val t + p * 8 + 4); omega) (by decide) hs76
  have hb81 := exactVal_branchCond ht44F hf79 hpt80 htidF
  have hx82 : exactVal envF M₀ Numerics.t_82 = some (.int (((t49Val t + p * 8 + 4) ^^^ 64 : Nat) : ℤ)) :=
    exactVal_xor_u32_const (by omega) (by decide) ha4
  have hx82_lt : (t49Val t + p * 8 + 4) ^^^ 64 < 2 ^ 20 := Nat.xor_lt_two_pow (by omega) (by decide)
  have hs85 : exactVal envF M₀ Numerics.t_85 = some (.int (swizInvNat ((t49Val t + p * 8 + 4) ^^^ 64) : ℤ)) :=
    exactVal_swizInv hx82 (by omega)
  have hf88 : exactVal envF M₀ Numerics.t_88 = some (.int (if swizBranchHit (t49Val t + p * 8 + 4) ((t49Val t + p * 8 + 4) ^^^ 64) 64 448 then 1 else 0)) := by
    have h : exactVal envF M₀ Numerics.t_88 = some (.int (if swizFwdNat 64 448 (swizInvNat ((t49Val t + p * 8 + 4) ^^^ 64)) == t49Val t + p * 8 + 4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 64) (c4 := 448) (by decide) (by decide) ht44F hs85 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt89 := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 ((t49Val t + p * 8 + 4) ^^^ 64); omega) (by decide) hs85
  have hb90 := exactVal_branchCond ht44F hf88 hpt89 htidF
  have hp78 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (t49Val t + p * 8 + 4)) 8; have := swizInvNat_lt_512 (t49Val t + p * 8 + 4); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs76)
  have hp87 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat ((t49Val t + p * 8 + 4) ^^^ 64)) 8; have := swizInvNat_lt_512 ((t49Val t + p * 8 + 4) ^^^ 64); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs85)
  have ht95 := hhalf 4 (Or.inr rfl) Numerics.t_73 Numerics.t_76 Numerics.t_85 Numerics.t_81 Numerics.t_90 Numerics.t_80 Numerics.t_89 _ _ Numerics.t_95 d2 d3
    ha4 hs76 hs85 hb81 hb90 hpt80 hpt89 hp78 hp87 (by decide) (by decide) rfl (by simpa using hd2) (by rw [hd3]; push_cast; ring)
  exact exactVal_pack_b64 ht72 ht95 (by intro x y h; cases h.1)

private theorem eval_fd11_write {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t p : Nat}
    (cf : ConvFacts L M₀ sz i)
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hM : MemIntFits M₀)
    (hspec : (memSpec (𝕜 := 𝕜)).Specialized L)
    (hmem : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    (hpre_mem : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hcuts : Structural.summary.CutValSatisfies L M₀ cuts)
    (hgrid_t : InGrid L 256 cid t) (hp : p < 2)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀)
    (ht44 : exactVal env M₀ Numerics.t_44 = some (.int 1))
    {b_f : Fin sz.B} {i_f : Fin (sz.seqlen_q b_f)} {h_f : Fin sz.H} {d0 d1 d2 d3 : Fin sz.D}
    (hb_eq : (b_f : ℤ) = (cid.y : ℤ))
    (hi_eq : (i_f : ℤ) = ((64 * cid.x + t / 8 : Nat) : ℤ))
    (hh_eq : (h_f : ℤ) = (cid.z : ℤ))
    (hd0 : (d0 : ℤ) = ((64 + (t % 8) * 8 + p * 4 : Nat) : ℤ))
    (hd1 : (d1 : ℤ) = ((64 + (t % 8) * 8 + p * 4 + 1 : Nat) : ℤ))
    (hd2 : (d2 : ℤ) = ((64 + (t % 8) * 8 + p * 4 + 2 : Nat) : ℤ))
    (hd3 : (d3 : ℤ) = ((64 + (t % 8) * 8 + p * 4 + 3 : Nat) : ℤ)) :
    let val (d : Fin sz.D) : Val 𝕜 :=
      .num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d : 𝕜) : ExtReal 𝕜)
    exactVal env M₀ (.app3 (.familyReadOf 0 360 0) (.var .tid) (.var (.iter 0)) (.app2 .idxCons (.const p) (.const 0))) =
      some (.pair (.pair (val d0) (val d1)) (.pair (val d2) (val d3))) := by
  have ht_lt : t < 256 := hgrid_t.2.2.2
  have htid_env : env .tid = some (.int t) := by
    rw [hbase .tid rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
  have hiter_env : env (.iter 0) = some (.int 0) := by
    rw [hbase (.iter 0) rfl]; simp [writeBaseEnv, envAt]
  rw [show Fn3.familyReadOf 0 360 0 = Fn3.familyReadOf Numerics.fd_11.group Numerics.fd_11.site Numerics.fd_11.part from rfl,
    exactVal_familyReadOf hruns (EnvGlobalAgree.refl env) (d := Numerics.fd_11) (by simp [Numerics.summary])
    (by rw [exactVal_var, htid_env]) (by rw [exactVal_var, hiter_env]) (indexInts_singleton_const _ _) rfl]
  dsimp only [Numerics.fd_11, Numerics.t_177]
  set envF := envAtIndices env 0 (t : ℤ) 0 [.partIndex 360 0] [(p : ℤ)]
  have hagreeF : EnvGlobalAgree env envF := (EnvGlobalAgree.refl env).envAtIndices 0 (t : ℤ) 0 rfl [(p : ℤ)]
  have htidF : envF .tid = some (.int t) := rfl
  have hiterF : exactVal envF M₀ (.var (.iter 0)) = some (.int 0) := by
    rw [exactVal_var]; rfl
  have hpiF : envF (.partIndex 360 0) = some (.int (p : ℤ)) := rfl
  have ht44F : exactVal envF M₀ Numerics.t_44 = some (.int 1) := by
    rw [exactVal, readExp_of_noMathOps rfl] at ht44 ⊢
    rw [evalVal_eq_of_noLocalVars hagreeF rfl]; exact ht44
  have ht49_val := eval_t49_exact (M₀ := M₀) htidF ht_lt
  have ht49_b : t49Val t < 4096 := of_decide_eq_true (List.all_eq_true.mp t49_lt t (List.mem_range.mpr ht_lt))
  have ht129 : exactVal envF M₀ Numerics.t_129 = some (.int ((t49Val t + 8192 + p * 8 : Nat) : ℤ)) := by
    have hpv : exactVal envF M₀ (.var (.partIndex 360 0)) = some (.int (p : ℤ)) := by rw [exactVal_var, hpiF]
    have hmul := exactVal_mulLo_u64_c (v := p) (c := 8) (by omega) (by decide) hpv
    have hadd1 := exactVal_add_u64_n (v1 := 8192) (v2 := p * 8) (by decide) (by omega) (exactVal_const envF M₀ 8192) hmul
    have hadd2 := exactVal_add_b32_n (by omega) (by omega) ht49_val hadd1
    rw [show t49Val t + (8192 + p * 8) = t49Val t + 8192 + p * 8 by omega] at hadd2
    exact hadd2
  have hhalf : ∀ (add4 : Nat) (hadd4 : add4 = 0 ∨ add4 = 4)
      (aTerm s0Term s1Term b0Term b1Term pt0Term pt1Term p0Term p1Term selpTerm : SymTerm)
      (dL dH : Fin sz.D),
      let a := t49Val t + 8192 + p * 8 + add4
      exactVal envF M₀ aTerm = some (.int (a : ℤ)) →
      exactVal envF M₀ s0Term = some (.int (swizInvNat (a - 8192) : ℤ)) →
      exactVal envF M₀ s1Term = some (.int (swizInvNat (a ^^^ 8256) : ℤ)) →
      exactVal envF M₀ b0Term = some (.int (if swizBranchHit a (a - 8192) 8192 576 then 1 else 0)) →
      exactVal envF M₀ b1Term = some (.int (if swizBranchHit a (a ^^^ 8256) 8256 448 then 1 else 0)) →
      exactVal envF M₀ pt0Term = some (.int ((swizInvNat (a - 8192) &&& 255 : Nat) : ℤ)) →
      exactVal envF M₀ pt1Term = some (.int ((swizInvNat (a ^^^ 8256) &&& 255 : Nat) : ℤ)) →
      exactVal envF M₀ p0Term = some (.int (((swizInvNat (a - 8192) >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal envF M₀ p1Term = some (.int (((swizInvNat (a ^^^ 8256) >>> 8) &&& 1 : Nat) : ℤ)) →
      isPureIntExpr [.tid, .partIndex 360 0] p0Term = true → isPureIntExpr [.tid, .partIndex 360 0] p1Term = true →
      selpTerm = SymTerm.app3 .selp (SymTerm.app2 (.pbin .and) b0Term (SymTerm.app1 .pnot b1Term))
        (.app3 (.familyReadOf 0 329 0) pt0Term (.var (.iter 0)) (.app2 .idxCons p0Term (.const 0)))
        (SymTerm.app3 .selp
          (SymTerm.app2 (.pbin .and) b1Term
            (SymTerm.app2 (.pbin .or) (SymTerm.app1 .pnot b0Term)
              (SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) pt0Term pt1Term)))
          (.app3 (.familyReadOf 0 331 0) pt1Term (.var (.iter 0)) (.app2 .idxCons p1Term (.const 0)))
          (.app1 (.initShared .w32) aTerm)) →
      (dL : ℤ) = ((64 + (t % 8) * 8 + p * 4 + (if add4 == 0 then 0 else 2) : Nat) : ℤ) →
      (dH : ℤ) = ((64 + (t % 8) * 8 + p * 4 + (if add4 == 0 then 0 else 2) + 1 : Nat) : ℤ) →
      exactVal envF M₀ selpTerm =
        some (.pair
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dL : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dH : 𝕜) : ExtReal 𝕜))) := by
    intro add4 hadd4 aTerm s0Term s1Term b0Term b1Term pt0Term pt1Term p0Term p1Term selpTerm dL dH
    dsimp only
    intro haT hs0 hs1 hb0 hb1 hpt0 hpt1 hp0 hp1 hnp0 hnp1 hselp hdL hdH
    have hchk : checkFd11Half p add4 t = true := by
      have h1 := List.all_eq_true.mp fd11_check_all p (List.mem_range.mpr hp)
      have h2 := List.all_eq_true.mp h1 add4 (by rcases hadd4 with rfl | rfl <;> simp)
      exact List.all_eq_true.mp h2 t (List.mem_range.mpr ht_lt)
    dsimp only [checkFd11Half] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨_, hxor⟩, hbr⟩ := hchk
    rw [hselp, exactVal_selp2 hb0 hb1 hpt0 hpt1 hxor]
    have hvarsF : ∀ v ∈ ([.tid, .partIndex 360 0] : List Var), ∃ w, envF v = some (.int w) := by
      intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨t, htidF⟩
      · exact ⟨p, hpiF⟩
    cases hm0 : swizBranchHit (t49Val t + 8192 + p * 8 + add4) (t49Val t + 8192 + p * 8 + add4 - 8192) 8192 576
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbr ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hbr
      refine prod_call_val cf hL hM hspec hmem hpre_mem hpre hcuts hgrid_t hpt_lt
        (Nat.lt_succ_of_le Nat.and_le_right) (by omega) hbase hruns hagreeF ht44 hpt1 hiterF hp1 hvarsF hnp1
        hb_eq ?_ ?_ hh_eq ?_ ?_
      · rw [hi_eq, hrL]
      · rw [hi_eq, hrH]
      · rw [hdL, hcL]
      · rw [hdH, hcH]
    · simp only [hm0, ↓reduceIte, decide_eq_true_eq] at hbr ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hbr
      refine prod_call_val cf hL hM hspec hmem hpre_mem hpre hcuts hgrid_t hpt_lt
        (Nat.lt_succ_of_le Nat.and_le_right) (by omega) hbase hruns hagreeF ht44 hpt0 hiterF hp0 hvarsF hnp0
        hb_eq ?_ ?_ hh_eq ?_ ?_
      · rw [hi_eq, hrL]
      · rw [hi_eq, hrH]
      · rw [hdL, hcL]
      · rw [hdH, hcH]
  -- First half (`add4 = 0`):
  have ha0 : exactVal envF M₀ Numerics.t_129 = some (.int ((t49Val t + 8192 + p * 8 + 0 : Nat) : ℤ)) := ht129
  have hsub0 : exactVal envF M₀ Numerics.t_130 = some (.int ((t49Val t + 8192 + p * 8 + 0 - 8192 : Nat) : ℤ)) := by
    have h := exactVal_sub_u64_const (c := 8192) (by omega) (by decide) ha0
    simp only [subU64Nat, (by omega : 8192 ≤ t49Val t + 8192 + p * 8 + 0), ↓reduceIte] at h
    exact h
  have hs133 : exactVal envF M₀ Numerics.t_133 = some (.int (swizInvNat (t49Val t + 8192 + p * 8 + 0 - 8192) : ℤ)) :=
    exactVal_swizInv hsub0 (by omega)
  have hf136 : exactVal envF M₀ Numerics.t_136 = some (.int (if swizBranchHit (t49Val t + 8192 + p * 8 + 0) (t49Val t + 8192 + p * 8 + 0 - 8192) 8192 576 then 1 else 0)) := by
    have h : exactVal envF M₀ Numerics.t_136 = some (.int (if swizFwdNat 8192 576 (swizInvNat (t49Val t + 8192 + p * 8 + 0 - 8192)) == t49Val t + 8192 + p * 8 + 0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8192) (c4 := 576) (by decide) (by decide) ht44F hs133 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt137 := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (t49Val t + 8192 + p * 8 + 0 - 8192); omega) (by decide) hs133
  have hb138 := exactVal_branchCond ht44F hf136 hpt137 htidF
  have hx139 : exactVal envF M₀ Numerics.t_139 = some (.int (((t49Val t + 8192 + p * 8 + 0) ^^^ 8256 : Nat) : ℤ)) :=
    exactVal_xor_u32_const (by omega) (by decide) ha0
  have hx139_lt : (t49Val t + 8192 + p * 8 + 0) ^^^ 8256 < 2 ^ 20 := Nat.xor_lt_two_pow (by omega) (by decide)
  have hs142 : exactVal envF M₀ Numerics.t_142 = some (.int (swizInvNat ((t49Val t + 8192 + p * 8 + 0) ^^^ 8256) : ℤ)) :=
    exactVal_swizInv hx139 (by omega)
  have hf145 : exactVal envF M₀ Numerics.t_145 = some (.int (if swizBranchHit (t49Val t + 8192 + p * 8 + 0) ((t49Val t + 8192 + p * 8 + 0) ^^^ 8256) 8256 448 then 1 else 0)) := by
    have h : exactVal envF M₀ Numerics.t_145 = some (.int (if swizFwdNat 8256 448 (swizInvNat ((t49Val t + 8192 + p * 8 + 0) ^^^ 8256)) == t49Val t + 8192 + p * 8 + 0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8256) (c4 := 448) (by decide) (by decide) ht44F hs142 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt146 := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 ((t49Val t + 8192 + p * 8 + 0) ^^^ 8256); omega) (by decide) hs142
  have hb147 := exactVal_branchCond ht44F hf145 hpt146 htidF
  have hp135 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (t49Val t + 8192 + p * 8 + 0 - 8192)) 8; have := swizInvNat_lt_512 (t49Val t + 8192 + p * 8 + 0 - 8192); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs133)
  have hp144 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat ((t49Val t + 8192 + p * 8 + 0) ^^^ 8256)) 8; have := swizInvNat_lt_512 ((t49Val t + 8192 + p * 8 + 0) ^^^ 8256); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs142)
  have ht152 := hhalf 0 (Or.inl rfl) Numerics.t_129 Numerics.t_133 Numerics.t_142 Numerics.t_138 Numerics.t_147 Numerics.t_137 Numerics.t_146 _ _ Numerics.t_152 d0 d1
    ha0 hs133 hs142 hb138 hb147 hpt137 hpt146 hp135 hp144 (by decide) (by decide) rfl (by simpa using hd0) (by simpa using hd1)
  -- Second half (`add4 = 4`):
  have ha4 : exactVal envF M₀ Numerics.t_153 = some (.int ((t49Val t + 8192 + p * 8 + 4 : Nat) : ℤ)) :=
    exactVal_add_u32_4 (by omega) ht129
  have hsub4 : exactVal envF M₀ Numerics.t_154 = some (.int ((t49Val t + 8192 + p * 8 + 4 - 8192 : Nat) : ℤ)) := by
    have h := exactVal_sub_u64_const (c := 8192) (by omega) (by decide) ha4
    simp only [subU64Nat, (by omega : 8192 ≤ t49Val t + 8192 + p * 8 + 4), ↓reduceIte] at h
    exact h
  have hs157 : exactVal envF M₀ Numerics.t_157 = some (.int (swizInvNat (t49Val t + 8192 + p * 8 + 4 - 8192) : ℤ)) :=
    exactVal_swizInv hsub4 (by omega)
  have hf160 : exactVal envF M₀ Numerics.t_160 = some (.int (if swizBranchHit (t49Val t + 8192 + p * 8 + 4) (t49Val t + 8192 + p * 8 + 4 - 8192) 8192 576 then 1 else 0)) := by
    have h : exactVal envF M₀ Numerics.t_160 = some (.int (if swizFwdNat 8192 576 (swizInvNat (t49Val t + 8192 + p * 8 + 4 - 8192)) == t49Val t + 8192 + p * 8 + 4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8192) (c4 := 576) (by decide) (by decide) ht44F hs157 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt161 := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (t49Val t + 8192 + p * 8 + 4 - 8192); omega) (by decide) hs157
  have hb162 := exactVal_branchCond ht44F hf160 hpt161 htidF
  have hx163 : exactVal envF M₀ Numerics.t_163 = some (.int (((t49Val t + 8192 + p * 8 + 4) ^^^ 8256 : Nat) : ℤ)) :=
    exactVal_xor_u32_const (by omega) (by decide) ha4
  have hx163_lt : (t49Val t + 8192 + p * 8 + 4) ^^^ 8256 < 2 ^ 20 := Nat.xor_lt_two_pow (by omega) (by decide)
  have hs166 : exactVal envF M₀ Numerics.t_166 = some (.int (swizInvNat ((t49Val t + 8192 + p * 8 + 4) ^^^ 8256) : ℤ)) :=
    exactVal_swizInv hx163 (by omega)
  have hf169 : exactVal envF M₀ Numerics.t_169 = some (.int (if swizBranchHit (t49Val t + 8192 + p * 8 + 4) ((t49Val t + 8192 + p * 8 + 4) ^^^ 8256) 8256 448 then 1 else 0)) := by
    have h : exactVal envF M₀ Numerics.t_169 = some (.int (if swizFwdNat 8256 448 (swizInvNat ((t49Val t + 8192 + p * 8 + 4) ^^^ 8256)) == t49Val t + 8192 + p * 8 + 4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8256) (c4 := 448) (by decide) (by decide) ht44F hs166 (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt170 := exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 ((t49Val t + 8192 + p * 8 + 4) ^^^ 8256); omega) (by decide) hs166
  have hb171 := exactVal_branchCond ht44F hf169 hpt170 htidF
  have hp159 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (t49Val t + 8192 + p * 8 + 4 - 8192)) 8; have := swizInvNat_lt_512 (t49Val t + 8192 + p * 8 + 4 - 8192); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs157)
  have hp168 := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat ((t49Val t + 8192 + p * 8 + 4) ^^^ 8256)) 8; have := swizInvNat_lt_512 ((t49Val t + 8192 + p * 8 + 4) ^^^ 8256); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs166)
  have ht176 := hhalf 4 (Or.inr rfl) Numerics.t_153 Numerics.t_157 Numerics.t_166 Numerics.t_162 Numerics.t_171 Numerics.t_161 Numerics.t_170 _ _ Numerics.t_176 d2 d3
    ha4 hs157 hs166 hb162 hb171 hpt161 hpt170 hp159 hp168 (by decide) (by decide) rfl (by simpa using hd2) (by rw [hd3]; push_cast; ring)
  exact exactVal_pack_b64 ht152 ht176 (by intro x y h; cases h.1)

set_option maxHeartbeats 1600000 in
private theorem eval_fd14_write {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    {cuts : CutVal} {env : Var → Option (Val 𝕜)} {cid : Dim3} {t p0 p1 : Nat}
    (cf : ConvFacts L M₀ sz i)
    (hL : Structural.summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hM : MemIntFits M₀)
    (hspec : (memSpec (𝕜 := 𝕜)).Specialized L)
    (hmem : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    (hpre_mem : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hcuts : Structural.summary.CutValSatisfies L M₀ cuts)
    (hgrid_t : InGrid L 256 cid t) (hp0 : p0 < 2) (hp1 : p1 < 2)
    (hbase : EnvBaseAgree (writeBaseEnv cuts L cid t none 0) env)
    (hruns : Numerics.summary.ExactDefsRun env M₀)
    (ht44 : exactVal env M₀ Numerics.t_44 = some (.int 1))
    {b_f : Fin sz.B} {i_f : Fin (sz.seqlen_q b_f)} {h_f : Fin sz.H} {d0 d1 d2 d3 : Fin sz.D}
    (hb_eq : (b_f : ℤ) = (cid.y : ℤ))
    (hi_eq : (i_f : ℤ) = ((64 * cid.x + 32 + t / 8 : Nat) : ℤ))
    (hh_eq : (h_f : ℤ) = (cid.z : ℤ))
    (hd0 : (d0 : ℤ) = ((p1 * 64 + (t % 8) * 8 + p0 * 4 : Nat) : ℤ))
    (hd1 : (d1 : ℤ) = ((p1 * 64 + (t % 8) * 8 + p0 * 4 + 1 : Nat) : ℤ))
    (hd2 : (d2 : ℤ) = ((p1 * 64 + (t % 8) * 8 + p0 * 4 + 2 : Nat) : ℤ))
    (hd3 : (d3 : ℤ) = ((p1 * 64 + (t % 8) * 8 + p0 * 4 + 3 : Nat) : ℤ)) :
    let val (d : Fin sz.D) : Val 𝕜 :=
      .num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f d : 𝕜) : ExtReal 𝕜)
    exactVal env M₀ (.app3 (.familyReadOf 0 346 0) (.var .tid) (.var (.iter 0))
      (.app2 .idxCons (.const p0) (.app2 .idxCons (.const p1) (.const 0)))) =
      some (.pair (.pair (val d0) (val d1)) (.pair (val d2) (val d3))) := by
  have ht_lt : t < 256 := hgrid_t.2.2.2
  have htid_env : env .tid = some (.int t) := by
    rw [hbase .tid rfl]; simp [writeBaseEnv, envAt, cutThreadEnv, withCutVal, threadEnv]
  have hiter_env : env (.iter 0) = some (.int 0) := by
    rw [hbase (.iter 0) rfl]; simp [writeBaseEnv, envAt]
  rw [show Fn3.familyReadOf 0 346 0 = Fn3.familyReadOf Numerics.fd_14.group Numerics.fd_14.site Numerics.fd_14.part from rfl,
    exactVal_familyReadOf hruns (EnvGlobalAgree.refl env) (d := Numerics.fd_14) (by simp [Numerics.summary])
    (by rw [exactVal_var, htid_env]) (by rw [exactVal_var, hiter_env]) (indexInts_pair_const _ _ _) rfl]
  dsimp only [Numerics.fd_14, Numerics.t_356]
  set envF := envAtIndices env 0 (t : ℤ) 0 [.partIndex 346 0, .partIndex 346 1] [(p0 : ℤ), (p1 : ℤ)]
  have hagreeF : EnvGlobalAgree env envF := (EnvGlobalAgree.refl env).envAtIndices 0 (t : ℤ) 0 rfl [(p0 : ℤ), (p1 : ℤ)]
  have htidF : envF .tid = some (.int t) := rfl
  have hiterF : exactVal envF M₀ (.var (.iter 0)) = some (.int 0) := by
    rw [exactVal_var]; rfl
  have hpi0F : envF (.partIndex 346 0) = some (.int (p0 : ℤ)) := rfl
  have hpi1F : envF (.partIndex 346 1) = some (.int (p1 : ℤ)) := rfl
  have ht44F : exactVal envF M₀ Numerics.t_44 = some (.int 1) := by
    rw [exactVal, readExp_of_noMathOps rfl] at ht44 ⊢
    rw [evalVal_eq_of_noLocalVars hagreeF rfl]; exact ht44
  have ht49_val := eval_t49_exact (M₀ := M₀) htidF ht_lt
  have ht49_b : t49Val t < 4096 := of_decide_eq_true (List.all_eq_true.mp t49_lt t (List.mem_range.mpr ht_lt))
  have ht208 : exactVal envF M₀ Numerics.t_208 = some (.int ((t49Val t + p0 * 8 + 4096 + p1 * 8192 : Nat) : ℤ)) := by
    have hp0v : exactVal envF M₀ (.var (.partIndex 346 0)) = some (.int (p0 : ℤ)) := by rw [exactVal_var, hpi0F]
    have hp1v : exactVal envF M₀ (.var (.partIndex 346 1)) = some (.int (p1 : ℤ)) := by rw [exactVal_var, hpi1F]
    have hm0 := exactVal_mulLo_u64_c (v := p0) (c := 8) (by omega) (by decide) hp0v
    have hm1 := exactVal_mulLo_u64_c (v := p1) (c := 8192) (by omega) (by decide) hp1v
    have ha1 := exactVal_add_u64_n (v1 := 4096) (v2 := p1 * 8192) (by decide) (by omega) (exactVal_const envF M₀ 4096) hm1
    have ha2 := exactVal_add_u64_n (by omega) (by omega) hm0 ha1
    have ha3 := exactVal_add_b32_n (by omega) (by omega) ht49_val ha2
    rw [show t49Val t + (p0 * 8 + (4096 + p1 * 8192)) = t49Val t + p0 * 8 + 4096 + p1 * 8192 by omega] at ha3
    exact ha3
  have hhalf : ∀ (add4 : Nat) (hadd4 : add4 = 0 ∨ add4 = 4)
      (aTerm b0 b1 b2 b3 b4 b5 pt0 pt1 pt2 pt3 pt4 pt5 p0T p1T p2T p3T p4T p5T selpTerm : SymTerm)
      (dL dH : Fin sz.D),
      let a := t49Val t + p0 * 8 + 4096 + p1 * 8192 + add4
      let s0 := swizInvNat (subU64Nat a 4096 % 2 ^ 32)
      let s1 := swizInvNat (a ^^^ 4160)
      let s2 := swizInvNat (subU64Nat a 8192 % 2 ^ 32)
      let s3 := swizInvNat (a ^^^ 8256)
      let s4 := swizInvNat (subU64Nat a 12288 % 2 ^ 32)
      let s5 := swizInvNat (a ^^^ 12352)
      exactVal envF M₀ b0 = some (.int (if swizBranchHit a (subU64Nat a 4096 % 2 ^ 32) 4096 576 then 1 else 0)) →
      exactVal envF M₀ b1 = some (.int (if swizBranchHit a (a ^^^ 4160) 4160 448 then 1 else 0)) →
      exactVal envF M₀ b2 = some (.int (if swizBranchHit a (subU64Nat a 8192 % 2 ^ 32) 8192 576 then 1 else 0)) →
      exactVal envF M₀ b3 = some (.int (if swizBranchHit a (a ^^^ 8256) 8256 448 then 1 else 0)) →
      exactVal envF M₀ b4 = some (.int (if swizBranchHit a (subU64Nat a 12288 % 2 ^ 32) 12288 576 then 1 else 0)) →
      exactVal envF M₀ b5 = some (.int (if swizBranchHit a (a ^^^ 12352) 12352 448 then 1 else 0)) →
      exactVal envF M₀ pt0 = some (.int ((s0 &&& 255 : Nat) : ℤ)) →
      exactVal envF M₀ pt1 = some (.int ((s1 &&& 255 : Nat) : ℤ)) →
      exactVal envF M₀ pt2 = some (.int ((s2 &&& 255 : Nat) : ℤ)) →
      exactVal envF M₀ pt3 = some (.int ((s3 &&& 255 : Nat) : ℤ)) →
      exactVal envF M₀ pt4 = some (.int ((s4 &&& 255 : Nat) : ℤ)) →
      exactVal envF M₀ pt5 = some (.int ((s5 &&& 255 : Nat) : ℤ)) →
      exactVal envF M₀ p0T = some (.int (((s0 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal envF M₀ p1T = some (.int (((s1 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal envF M₀ p2T = some (.int (((s2 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal envF M₀ p3T = some (.int (((s3 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal envF M₀ p4T = some (.int (((s4 >>> 8) &&& 1 : Nat) : ℤ)) →
      exactVal envF M₀ p5T = some (.int (((s5 >>> 8) &&& 1 : Nat) : ℤ)) →
      isPureIntExpr [.tid, .partIndex 346 0, .partIndex 346 1] p0T = true →
      isPureIntExpr [.tid, .partIndex 346 0, .partIndex 346 1] p1T = true →
      isPureIntExpr [.tid, .partIndex 346 0, .partIndex 346 1] p2T = true →
      isPureIntExpr [.tid, .partIndex 346 0, .partIndex 346 1] p3T = true →
      isPureIntExpr [.tid, .partIndex 346 0, .partIndex 346 1] p4T = true →
      isPureIntExpr [.tid, .partIndex 346 0, .partIndex 346 1] p5T = true →
      (let nb0 := SymTerm.app1 .pnot b0
       let nb1 := SymTerm.app1 .pnot b1
       let nb2 := SymTerm.app1 .pnot b2
       let nb3 := SymTerm.app1 .pnot b3
       let nb4 := SymTerm.app1 .pnot b4
       let nb5 := SymTerm.app1 .pnot b5
       let eq (x y : SymTerm) := SymTerm.app2 (.setp .eq { basic := .s, width := .w64 }) x y
       let pand (x y : SymTerm) := SymTerm.app2 (.pbin .and) x y
       let por (x y : SymTerm) := SymTerm.app2 (.pbin .or) x y
       let c0 := .app3 (.familyReadOf 0 325 0) pt0 (.var (.iter 0)) (.app2 .idxCons p0T (.const 0))
       let c1 := .app3 (.familyReadOf 0 327 0) pt1 (.var (.iter 0)) (.app2 .idxCons p1T (.const 0))
       let c2 := .app3 (.familyReadOf 0 329 0) pt2 (.var (.iter 0)) (.app2 .idxCons p2T (.const 0))
       let c3 := .app3 (.familyReadOf 0 331 0) pt3 (.var (.iter 0)) (.app2 .idxCons p3T (.const 0))
       let c4 := .app3 (.familyReadOf 0 333 0) pt4 (.var (.iter 0)) (.app2 .idxCons p4T (.const 0))
       let c5 := .app3 (.familyReadOf 0 335 0) pt5 (.var (.iter 0)) (.app2 .idxCons p5T (.const 0))
       let fb := .app1 (.initShared .w32) aTerm
       let s5' := SymTerm.app3 .selp (pand (pand (pand (pand (pand b5 (por nb0 (eq pt0 pt5))) (por nb1 (eq pt1 pt5))) (por nb2 (eq pt2 pt5))) (por nb3 (eq pt3 pt5))) (por nb4 (eq pt4 pt5))) c5 fb
       let s4' := SymTerm.app3 .selp (pand (pand (pand (pand (pand b4 (por nb0 (eq pt0 pt4))) (por nb1 (eq pt1 pt4))) (por nb2 (eq pt2 pt4))) (por nb3 (eq pt3 pt4))) nb5) c4 s5'
       let s3' := SymTerm.app3 .selp (pand (pand (pand (pand (pand b3 (por nb0 (eq pt0 pt3))) (por nb1 (eq pt1 pt3))) (por nb2 (eq pt2 pt3))) nb4) nb5) c3 s4'
       let s2' := SymTerm.app3 .selp (pand (pand (pand (pand (pand b2 (por nb0 (eq pt0 pt2))) (por nb1 (eq pt1 pt2))) nb3) nb4) nb5) c2 s3'
       let s1' := SymTerm.app3 .selp (pand (pand (pand (pand (pand b1 (por nb0 (eq pt0 pt1))) nb2) nb3) nb4) nb5) c1 s2'
       selpTerm = SymTerm.app3 .selp (pand (pand (pand (pand (pand b0 nb1) nb2) nb3) nb4) nb5) c0 s1') →
      (dL : ℤ) = ((p1 * 64 + (t % 8) * 8 + p0 * 4 + (if add4 == 0 then 0 else 2) : Nat) : ℤ) →
      (dH : ℤ) = ((p1 * 64 + (t % 8) * 8 + p0 * 4 + (if add4 == 0 then 0 else 2) + 1 : Nat) : ℤ) →
      exactVal envF M₀ selpTerm =
        some (.pair
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dL : 𝕜) : ExtReal 𝕜))
          (.num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b_f i_f h_f dH : 𝕜) : ExtReal 𝕜))) := by
    intro add4 hadd4 aTerm b0 b1 b2 b3 b4 b5 pt0 pt1 pt2 pt3 pt4 pt5 p0T p1T p2T p3T p4T p5T selpTerm dL dH
    dsimp only
    intro hb0 hb1 hb2 hb3 hb4 hb5 hpt0 hpt1 hpt2 hpt3 hpt4 hpt5 hp0T hp1T hp2T hp3T hp4T hp5T
      hnp0 hnp1 hnp2 hnp3 hnp4 hnp5 hselp hdL hdH
    have hchk : checkFd14Half p0 p1 add4 t = true := by
      have h1 := List.all_eq_true.mp fd14_check_all p0 (List.mem_range.mpr hp0)
      have h2 := List.all_eq_true.mp h1 p1 (List.mem_range.mpr hp1)
      have h3 := List.all_eq_true.mp h2 add4 (by rcases hadd4 with rfl | rfl <;> simp)
      exact List.all_eq_true.mp h3 t (List.mem_range.mpr ht_lt)
    dsimp only [checkFd14Half] at hchk
    set a := t49Val t + p0 * 8 + 4096 + p1 * 8192 + add4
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
    have hvarsF : ∀ v ∈ ([.tid, .partIndex 346 0, .partIndex 346 1] : List Var), ∃ w, envF v = some (.int w) := by
      intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨t, htidF⟩
      · exact ⟨p0, hpi0F⟩
      · exact ⟨p1, hpi1F⟩
    rw [hselp, exactVal_selp6 hb0 hb1 hb2 hb3 hb4 hb5 hpt0 hpt1 hpt2 hpt3 hpt4 hpt5 hone]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hone
    rcases hone with (((((⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩ | ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩) |
        ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩) | ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩) |
        ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩) | ⟨⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩, hm4⟩, hm5⟩)
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hM hspec hmem hpre_mem hpre hcuts hgrid_t hpt_lt
        (Nat.lt_succ_of_le Nat.and_le_right) (by omega) hbase hruns hagreeF ht44 hpt0 hiterF hp0T hvarsF hnp0
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]) (by rw [hdH, hcH])
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hM hspec hmem hpre_mem hpre hcuts hgrid_t hpt_lt
        (Nat.lt_succ_of_le Nat.and_le_right) (by omega) hbase hruns hagreeF ht44 hpt1 hiterF hp1T hvarsF hnp1
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]) (by rw [hdH, hcH])
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hM hspec hmem hpre_mem hpre hcuts hgrid_t hpt_lt
        (Nat.lt_succ_of_le Nat.and_le_right) (by omega) hbase hruns hagreeF ht44 hpt2 hiterF hp2T hvarsF hnp2
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]) (by rw [hdH, hcH])
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hM hspec hmem hpre_mem hpre hcuts hgrid_t hpt_lt
        (Nat.lt_succ_of_le Nat.and_le_right) (by omega) hbase hruns hagreeF ht44 hpt3 hiterF hp3T hvarsF hnp3
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]) (by rw [hdH, hcH])
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hM hspec hmem hpre_mem hpre hcuts hgrid_t hpt_lt
        (Nat.lt_succ_of_le Nat.and_le_right) (by omega) hbase hruns hagreeF ht44 hpt4 hiterF hp4T hvarsF hnp4
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]) (by rw [hdH, hcH])
    · simp only [hm0, hm1, hm2, hm3, hm4, hm5, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] at hchk ⊢
      obtain ⟨hpt_lt, hrL, hcL, hrH, hcH⟩ := hchk
      refine prod_call_val cf hL hM hspec hmem hpre_mem hpre hcuts hgrid_t hpt_lt
        (Nat.lt_succ_of_le Nat.and_le_right) (by omega) hbase hruns hagreeF ht44 hpt5 hiterF hp5T hvarsF hnp5
        hb_eq (by rw [hi_eq, hrL]; omega) (by rw [hi_eq, hrH]; omega) hh_eq (by rw [hdL, hcL]) (by rw [hdH, hcH])
  -- Helper for evaluating the 6 branch inputs from `aTerm`:
  have mk6 : ∀ (add4 : Nat) (aTerm : SymTerm),
      let a := t49Val t + p0 * 8 + 4096 + p1 * 8192 + add4
      add4 ≤ 4 → exactVal envF M₀ aTerm = some (.int (a : ℤ)) →
      (exactVal envF M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) aTerm (.const 4096)) = some (.int (subU64Nat a 4096 : ℤ))) ∧
      (exactVal envF M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) aTerm (.const 4160)) = some (.int ((a ^^^ 4160 : Nat) : ℤ))) ∧
      (exactVal envF M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) aTerm (.const 8192)) = some (.int (subU64Nat a 8192 : ℤ))) ∧
      (exactVal envF M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) aTerm (.const 8256)) = some (.int ((a ^^^ 8256 : Nat) : ℤ))) ∧
      (exactVal envF M₀ (.app2 (.ibin .sub { basic := .u, width := .w64 }) aTerm (.const 12288)) = some (.int (subU64Nat a 12288 : ℤ))) ∧
      (exactVal envF M₀ (.app2 (.ibin .xor { basic := .u, width := .w32 }) aTerm (.const 12352)) = some (.int ((a ^^^ 12352 : Nat) : ℤ))) := by
    intro add4 aTerm
    dsimp only
    intro hle haT
    exact ⟨exactVal_sub_u64_const (by omega) (by decide) haT,
           exactVal_xor_u32_const (by omega) (by decide) haT,
           exactVal_sub_u64_const (by omega) (by decide) haT,
           exactVal_xor_u32_const (by omega) (by decide) haT,
           exactVal_sub_u64_const (by omega) (by decide) haT,
           exactVal_xor_u32_const (by omega) (by decide) haT⟩
  -- First half (`add4 = 0`, `t_208` → `t_281`):
  set a0 := t49Val t + p0 * 8 + 4096 + p1 * 8192 + 0
  have ha0_lt : a0 < 2 ^ 20 := by omega
  have ha0 : exactVal envF M₀ Numerics.t_208 = some (.int (a0 : ℤ)) := ht208
  obtain ⟨hx0, hx1, hx2, hx3, hx4, hx5⟩ := mk6 0 Numerics.t_208 (by decide) ha0
  have hs0 : exactVal envF M₀ Numerics.t_212 = some (.int (swizInvNat (subU64Nat a0 4096 % 2 ^ 32) : ℤ)) :=
    exactVal_swizInv_u64 hx0
  have hs1 : exactVal envF M₀ Numerics.t_221 = some (.int (swizInvNat (a0 ^^^ 4160) : ℤ)) :=
    exactVal_swizInv hx1 ((Nat.xor_lt_two_pow ha0_lt (by decide : 4160 < 2 ^ 20)).trans (by decide))
  have hs2 : exactVal envF M₀ Numerics.t_231 = some (.int (swizInvNat (subU64Nat a0 8192 % 2 ^ 32) : ℤ)) :=
    exactVal_swizInv_u64 hx2
  have hs3 : exactVal envF M₀ Numerics.t_241 = some (.int (swizInvNat (a0 ^^^ 8256) : ℤ)) :=
    exactVal_swizInv hx3 ((Nat.xor_lt_two_pow ha0_lt (by decide : 8256 < 2 ^ 20)).trans (by decide))
  have hs4 : exactVal envF M₀ Numerics.t_251 = some (.int (swizInvNat (subU64Nat a0 12288 % 2 ^ 32) : ℤ)) :=
    exactVal_swizInv_u64 hx4
  have hs5 : exactVal envF M₀ Numerics.t_261 = some (.int (swizInvNat (a0 ^^^ 12352) : ℤ)) :=
    exactVal_swizInv hx5 ((Nat.xor_lt_two_pow ha0_lt (by decide : 12352 < 2 ^ 20)).trans (by decide))
  have hf0 : exactVal envF M₀ Numerics.t_215 = some (.int (if swizBranchHit a0 (subU64Nat a0 4096 % 2 ^ 32) 4096 576 then 1 else 0)) := by
    have h : exactVal envF M₀ Numerics.t_215 = some (.int (if swizFwdNat 4096 576 (swizInvNat (subU64Nat a0 4096 % 2 ^ 32)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 4096) (c4 := 576) (by decide) (by decide) ht44F hs0 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hf1 : exactVal envF M₀ Numerics.t_224 = some (.int (if swizBranchHit a0 (a0 ^^^ 4160) 4160 448 then 1 else 0)) := by
    have h : exactVal envF M₀ Numerics.t_224 = some (.int (if swizFwdNat 4160 448 (swizInvNat (a0 ^^^ 4160)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 4160) (c4 := 448) (by decide) (by decide) ht44F hs1 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hf2 : exactVal envF M₀ Numerics.t_234 = some (.int (if swizBranchHit a0 (subU64Nat a0 8192 % 2 ^ 32) 8192 576 then 1 else 0)) := by
    have h : exactVal envF M₀ Numerics.t_234 = some (.int (if swizFwdNat 8192 576 (swizInvNat (subU64Nat a0 8192 % 2 ^ 32)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8192) (c4 := 576) (by decide) (by decide) ht44F hs2 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hf3 : exactVal envF M₀ Numerics.t_244 = some (.int (if swizBranchHit a0 (a0 ^^^ 8256) 8256 448 then 1 else 0)) := by
    have h : exactVal envF M₀ Numerics.t_244 = some (.int (if swizFwdNat 8256 448 (swizInvNat (a0 ^^^ 8256)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8256) (c4 := 448) (by decide) (by decide) ht44F hs3 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hf4 : exactVal envF M₀ Numerics.t_254 = some (.int (if swizBranchHit a0 (subU64Nat a0 12288 % 2 ^ 32) 12288 576 then 1 else 0)) := by
    have h : exactVal envF M₀ Numerics.t_254 = some (.int (if swizFwdNat 12288 576 (swizInvNat (subU64Nat a0 12288 % 2 ^ 32)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 12288) (c4 := 576) (by decide) (by decide) ht44F hs4 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hf5 : exactVal envF M₀ Numerics.t_264 = some (.int (if swizBranchHit a0 (a0 ^^^ 12352) 12352 448 then 1 else 0)) := by
    have h : exactVal envF M₀ Numerics.t_264 = some (.int (if swizFwdNat 12352 448 (swizInvNat (a0 ^^^ 12352)) == a0 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 12352) (c4 := 448) (by decide) (by decide) ht44F hs5 (swizInvNat_lt_512 _) ha0 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt0 : exactVal envF M₀ Numerics.t_216 = some (.int ((swizInvNat (subU64Nat a0 4096 % 2 ^ 32) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a0 4096 % 2 ^ 32); omega) (by decide) hs0
  have hpt1 : exactVal envF M₀ Numerics.t_225 = some (.int ((swizInvNat (a0 ^^^ 4160) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 ^^^ 4160); omega) (by decide) hs1
  have hpt2 : exactVal envF M₀ Numerics.t_235 = some (.int ((swizInvNat (subU64Nat a0 8192 % 2 ^ 32) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a0 8192 % 2 ^ 32); omega) (by decide) hs2
  have hpt3 : exactVal envF M₀ Numerics.t_245 = some (.int ((swizInvNat (a0 ^^^ 8256) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 ^^^ 8256); omega) (by decide) hs3
  have hpt4 : exactVal envF M₀ Numerics.t_255 = some (.int ((swizInvNat (subU64Nat a0 12288 % 2 ^ 32) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a0 12288 % 2 ^ 32); omega) (by decide) hs4
  have hpt5 : exactVal envF M₀ Numerics.t_265 = some (.int ((swizInvNat (a0 ^^^ 12352) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a0 ^^^ 12352); omega) (by decide) hs5
  have hb0 := exactVal_branchCond ht44F hf0 hpt0 htidF
  have hb1 := exactVal_branchCond ht44F hf1 hpt1 htidF
  have hb2 := exactVal_branchCond ht44F hf2 hpt2 htidF
  have hb3 := exactVal_branchCond ht44F hf3 hpt3 htidF
  have hb4 := exactVal_branchCond ht44F hf4 hpt4 htidF
  have hb5 := exactVal_branchCond ht44F hf5 hpt5 htidF
  have hp0T := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a0 4096 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a0 4096 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs0)
  have hp1T := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 ^^^ 4160)) 8; have := swizInvNat_lt_512 (a0 ^^^ 4160); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs1)
  have hp2T := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a0 8192 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a0 8192 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs2)
  have hp3T := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 ^^^ 8256)) 8; have := swizInvNat_lt_512 (a0 ^^^ 8256); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs3)
  have hp4T := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a0 12288 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a0 12288 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs4)
  have hp5T := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a0 ^^^ 12352)) 8; have := swizInvNat_lt_512 (a0 ^^^ 12352); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs5)
  have ht281 := hhalf 0 (Or.inl rfl) Numerics.t_208
    Numerics.t_217 Numerics.t_226 Numerics.t_236 Numerics.t_246 Numerics.t_256 Numerics.t_266
    Numerics.t_216 Numerics.t_225 Numerics.t_235 Numerics.t_245 Numerics.t_255 Numerics.t_265
    _ _ _ _ _ _ Numerics.t_281 d0 d1
    hb0 hb1 hb2 hb3 hb4 hb5 hpt0 hpt1 hpt2 hpt3 hpt4 hpt5 hp0T hp1T hp2T hp3T hp4T hp5T
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by simpa using hd0) (by simpa using hd1)
  -- Second half (`add4 = 4`, `t_282` → `t_355`):
  set a4 := t49Val t + p0 * 8 + 4096 + p1 * 8192 + 4
  have ha4_lt : a4 < 2 ^ 20 := by omega
  have ha4 : exactVal envF M₀ Numerics.t_282 = some (.int (a4 : ℤ)) :=
    exactVal_add_u32_4 (by omega) ht208
  obtain ⟨hx0', hx1', hx2', hx3', hx4', hx5'⟩ := mk6 4 Numerics.t_282 (by decide) ha4
  have hs0' : exactVal envF M₀ Numerics.t_286 = some (.int (swizInvNat (subU64Nat a4 4096 % 2 ^ 32) : ℤ)) :=
    exactVal_swizInv_u64 hx0'
  have hs1' : exactVal envF M₀ Numerics.t_295 = some (.int (swizInvNat (a4 ^^^ 4160) : ℤ)) :=
    exactVal_swizInv hx1' ((Nat.xor_lt_two_pow ha4_lt (by decide : 4160 < 2 ^ 20)).trans (by decide))
  have hs2' : exactVal envF M₀ Numerics.t_305 = some (.int (swizInvNat (subU64Nat a4 8192 % 2 ^ 32) : ℤ)) :=
    exactVal_swizInv_u64 hx2'
  have hs3' : exactVal envF M₀ Numerics.t_315 = some (.int (swizInvNat (a4 ^^^ 8256) : ℤ)) :=
    exactVal_swizInv hx3' ((Nat.xor_lt_two_pow ha4_lt (by decide : 8256 < 2 ^ 20)).trans (by decide))
  have hs4' : exactVal envF M₀ Numerics.t_325 = some (.int (swizInvNat (subU64Nat a4 12288 % 2 ^ 32) : ℤ)) :=
    exactVal_swizInv_u64 hx4'
  have hs5' : exactVal envF M₀ Numerics.t_335 = some (.int (swizInvNat (a4 ^^^ 12352) : ℤ)) :=
    exactVal_swizInv hx5' ((Nat.xor_lt_two_pow ha4_lt (by decide : 12352 < 2 ^ 20)).trans (by decide))
  have hf0' : exactVal envF M₀ Numerics.t_289 = some (.int (if swizBranchHit a4 (subU64Nat a4 4096 % 2 ^ 32) 4096 576 then 1 else 0)) := by
    have h : exactVal envF M₀ Numerics.t_289 = some (.int (if swizFwdNat 4096 576 (swizInvNat (subU64Nat a4 4096 % 2 ^ 32)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 4096) (c4 := 576) (by decide) (by decide) ht44F hs0' (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hf1' : exactVal envF M₀ Numerics.t_298 = some (.int (if swizBranchHit a4 (a4 ^^^ 4160) 4160 448 then 1 else 0)) := by
    have h : exactVal envF M₀ Numerics.t_298 = some (.int (if swizFwdNat 4160 448 (swizInvNat (a4 ^^^ 4160)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 4160) (c4 := 448) (by decide) (by decide) ht44F hs1' (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hf2' : exactVal envF M₀ Numerics.t_308 = some (.int (if swizBranchHit a4 (subU64Nat a4 8192 % 2 ^ 32) 8192 576 then 1 else 0)) := by
    have h : exactVal envF M₀ Numerics.t_308 = some (.int (if swizFwdNat 8192 576 (swizInvNat (subU64Nat a4 8192 % 2 ^ 32)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8192) (c4 := 576) (by decide) (by decide) ht44F hs2' (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hf3' : exactVal envF M₀ Numerics.t_318 = some (.int (if swizBranchHit a4 (a4 ^^^ 8256) 8256 448 then 1 else 0)) := by
    have h : exactVal envF M₀ Numerics.t_318 = some (.int (if swizFwdNat 8256 448 (swizInvNat (a4 ^^^ 8256)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 8256) (c4 := 448) (by decide) (by decide) ht44F hs3' (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hf4' : exactVal envF M₀ Numerics.t_328 = some (.int (if swizBranchHit a4 (subU64Nat a4 12288 % 2 ^ 32) 12288 576 then 1 else 0)) := by
    have h : exactVal envF M₀ Numerics.t_328 = some (.int (if swizFwdNat 12288 576 (swizInvNat (subU64Nat a4 12288 % 2 ^ 32)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 12288) (c4 := 576) (by decide) (by decide) ht44F hs4' (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hf5' : exactVal envF M₀ Numerics.t_338 = some (.int (if swizBranchHit a4 (a4 ^^^ 12352) 12352 448 then 1 else 0)) := by
    have h : exactVal envF M₀ Numerics.t_338 = some (.int (if swizFwdNat 12352 448 (swizInvNat (a4 ^^^ 12352)) == a4 then 1 else 0)) :=
      exactVal_swizFwdC (c0 := 12352) (c4 := 448) (by decide) (by decide) ht44F hs5' (swizInvNat_lt_512 _) ha4 (by omega)
    simpa [swizBranchHit, swizInvNat_lt_512] using h
  have hpt0' : exactVal envF M₀ Numerics.t_290 = some (.int ((swizInvNat (subU64Nat a4 4096 % 2 ^ 32) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a4 4096 % 2 ^ 32); omega) (by decide) hs0'
  have hpt1' : exactVal envF M₀ Numerics.t_299 = some (.int ((swizInvNat (a4 ^^^ 4160) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 ^^^ 4160); omega) (by decide) hs1'
  have hpt2' : exactVal envF M₀ Numerics.t_309 = some (.int ((swizInvNat (subU64Nat a4 8192 % 2 ^ 32) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a4 8192 % 2 ^ 32); omega) (by decide) hs2'
  have hpt3' : exactVal envF M₀ Numerics.t_319 = some (.int ((swizInvNat (a4 ^^^ 8256) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 ^^^ 8256); omega) (by decide) hs3'
  have hpt4' : exactVal envF M₀ Numerics.t_329 = some (.int ((swizInvNat (subU64Nat a4 12288 % 2 ^ 32) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (subU64Nat a4 12288 % 2 ^ 32); omega) (by decide) hs4'
  have hpt5' : exactVal envF M₀ Numerics.t_339 = some (.int ((swizInvNat (a4 ^^^ 12352) &&& 255 : Nat) : ℤ)) :=
    exactVal_and_u64_const (m := 255) (by have := swizInvNat_lt_512 (a4 ^^^ 12352); omega) (by decide) hs5'
  have hb0' := exactVal_branchCond ht44F hf0' hpt0' htidF
  have hb1' := exactVal_branchCond ht44F hf1' hpt1' htidF
  have hb2' := exactVal_branchCond ht44F hf2' hpt2' htidF
  have hb3' := exactVal_branchCond ht44F hf3' hpt3' htidF
  have hb4' := exactVal_branchCond ht44F hf4' hpt4' htidF
  have hb5' := exactVal_branchCond ht44F hf5' hpt5' htidF
  have hp0T' := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a4 4096 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a4 4096 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs0')
  have hp1T' := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 ^^^ 4160)) 8; have := swizInvNat_lt_512 (a4 ^^^ 4160); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs1')
  have hp2T' := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a4 8192 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a4 8192 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs2')
  have hp3T' := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 ^^^ 8256)) 8; have := swizInvNat_lt_512 (a4 ^^^ 8256); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs3')
  have hp4T' := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (subU64Nat a4 12288 % 2 ^ 32)) 8; have := swizInvNat_lt_512 (subU64Nat a4 12288 % 2 ^ 32); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs4')
  have hp5T' := exactVal_and_u64_const (m := 1) (by have := Nat.shiftRight_le (swizInvNat (a4 ^^^ 12352)) 8; have := swizInvNat_lt_512 (a4 ^^^ 12352); omega) (by decide) (exactVal_shr_u64_8 (swizInvNat_lt_512 _) hs5')
  have ht355 := hhalf 4 (Or.inr rfl) Numerics.t_282
    Numerics.t_291 Numerics.t_300 Numerics.t_310 Numerics.t_320 Numerics.t_330 Numerics.t_340
    Numerics.t_290 Numerics.t_299 Numerics.t_309 Numerics.t_319 Numerics.t_329 Numerics.t_339
    _ _ _ _ _ _ Numerics.t_355 d2 d3
    hb0' hb1' hb2' hb3' hb4' hb5' hpt0' hpt1' hpt2' hpt3' hpt4' hpt5' hp0T' hp1T' hp2T' hp3T' hp4T' hp5T'
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by simpa using hd2) (by rw [hd3]; push_cast; ring)
  exact exactVal_pack_b64 ht281 ht355 (by intro x y h; cases h.1)

/-- Main release-clean functional correctness theorem for `flash_bwd_convert_dq_kernel` (`0a3cf1ea0b`). -/
theorem final_values :
    AllFinalValues (memSpec (𝕜 := 𝕜)) Structural.summary Numerics.summary where
  writes_len := rfl
  writes_aligned := by
    intro j hj
    have hj8 : j < 8 := by simpa [Structural.summary] using hj
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | exact ⟨rfl, rfl, rfl⟩ | omega
  write_values := by
    intro j hj L M₀ sz s i cuts env _ hL hM _hdisj hpre_mem hpre hcuts cid t iter hgrid hiter hguard hbase hruns
      layout hlay view hview idx hidx
    have hj8 : j < 8 := by simpa [Structural.summary] using hj
    have hspec : (memSpec (𝕜 := 𝕜)).Specialized L := hpre_mem.2.2.1
    have hmem : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ :=
      (hpre_mem.2.2.2.2.2 sz s i hpre).1
    have cf := extract_convFacts hL hpre
    have hcx_lt : cid.x < 2 ^ 31 := lt_trans hgrid.1 cf.hcx_lim
    have hcy_lt : cid.y < 65536 := lt_trans hgrid.2.1 cf.hcy_lim
    have hcz_lt : cid.z < 65536 := lt_trans hgrid.2.2.1 cf.hcz_lim
    have ht_lt : t < 256 := hgrid.2.2.2
    have hw_meta : (Structural.summary.writes[j]'hj).loop = none ∧
        (Structural.summary.writes[j]'hj).elem.view = 0 ∧
        (Structural.summary.writes[j]'hj).span = 4 := by
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | exact ⟨rfl, rfl, rfl⟩ | omega
    have hiter0 : iter = 0 := by
      rw [hw_meta.1] at hiter; exact hiter
    subst hiter0
    rw [hw_meta.1] at hguard hbase hidx
    have ht44 := t44_of_write_guard hj8 hguard hbase
    have hidx_eq := write_indices_at (cuts := cuts) (L := L) (M₀ := M₀) hcx_lt hcy_lt hcz_lt ht_lt hj8
    rw [hidx_eq] at hidx; cases hidx
    -- Unpack `layout` and `view` (`output.dq`, `hasBuffer = false`)!
    have hlay_orig : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout := hlay
    dsimp only [MemSpec.of, memSpec, flash_bwd_convert_dq_kernel_spec, Spec.TensorLayout.withAllocation] at hlay
    injection hlay with hlay_eq; subst hlay_eq
    rw [hw_meta.2.1] at hview
    dsimp only [List.getElem?_cons_zero] at hview
    injection hview with hview_eq; subst hview_eq
    -- Use `Structural.writes_land` to obtain in-shape indices `e0..e3` for all 4 lanes `k < 4`!
    have hwl := Structural.writes_land L M₀ sz s i cuts hL hM hspec hpre hcuts
      (Structural.summary.writes[j]'hj) (List.getElem_mem _)
    obtain ⟨view', hview', f_l', hf_l', idx', hidx', _, _, _, _, hrun⟩ :=
      (hwl cid t hgrid).2 0 (by rw [hw_meta.1]; rfl) (by rw [hw_meta.1]; exact hguard) _ hlay_orig
    rw [hw_meta.2.1] at hview'
    dsimp only [List.getElem?_cons_zero] at hview'
    injection hview' with hv'; subst hv'
    rw [hw_meta.1, hidx_eq] at hidx'; cases hidx'
    have hrun_in : ∀ k < 4,
        (Shape.dim sz.B fun b => Shape.dim (sz.seqlen_q b) fun _ => Shape.dim sz.H fun _ => Shape.dim sz.D fun _ => Shape.scalar).InShape
          (bumpLast [(cid.y : ℤ), ((64 * cid.x + writeRowOff j + t / 8 : Nat) : ℤ), (cid.z : ℤ), ((writeColOff j + (t % 8) * 8 : Nat) : ℤ)] k) := by
      rcases hrun with h | ⟨_, hpad⟩
      · intro k hk; exact (h k (by rw [hw_meta.2.2]; exact hk)).1
      · exfalso
        obtain ⟨k0, hk0, hsh0⟩ := Structural.write_nopad (List.getElem_mem hj)
          L M₀ sz s i cuts hL hM hspec hpre hcuts _ hlay_orig _ (by rw [hw_meta.2.1]; rfl) cid t 0 hgrid
          (by rw [hw_meta.1]; rfl) (by rw [hw_meta.1]; exact hguard) _ (by rw [hw_meta.1]; exact hidx_eq)
        exact (hpad k0 hk0).1 hsh0
    have hlane_ex : ∀ k < 4, ∃ e : (Shape.dim sz.B fun b => Shape.dim (sz.seqlen_q b) fun _ => Shape.dim sz.H fun _ => Shape.dim sz.D fun _ => Shape.scalar).Index,
        e.toInts = [(cid.y : ℤ), ((64 * cid.x + writeRowOff j + t / 8 : Nat) : ℤ), (cid.z : ℤ), ((writeColOff j + (t % 8) * 8 + k : Nat) : ℤ)] := by
      intro k hk
      obtain ⟨e, he⟩ := (hrun_in k hk).exists_toInts
      refine ⟨e, ?_⟩
      rw [he]; simp [bumpLast]
    obtain ⟨⟨b0, i0, h0, d0, ⟨⟩⟩, he0⟩ := hlane_ex 0 (by decide)
    obtain ⟨⟨b1, i1, h1, d1, ⟨⟩⟩, he1⟩ := hlane_ex 1 (by decide)
    obtain ⟨⟨b2, i2, h2, d2, ⟨⟩⟩, he2⟩ := hlane_ex 2 (by decide)
    obtain ⟨⟨b3, i3, h3, d3, ⟨⟩⟩, he3⟩ := hlane_ex 3 (by decide)
    simp only [Shape.Index.toInts, List.cons.injEq, and_true] at he0 he1 he2 he3
    have hb_eq : (b0 : ℤ) = (cid.y : ℤ) := he0.1
    have hi_eq : (i0 : ℤ) = ((64 * cid.x + writeRowOff j + t / 8 : Nat) : ℤ) := he0.2.1
    have hh_eq : (h0 : ℤ) = (cid.z : ℤ) := he0.2.2.1
    have hd0_eq : (d0 : ℤ) = ((writeColOff j + (t % 8) * 8 + 0 : Nat) : ℤ) := he0.2.2.2
    have hd1_eq : (d1 : ℤ) = ((writeColOff j + (t % 8) * 8 + 1 : Nat) : ℤ) := he1.2.2.2
    have hd2_eq : (d2 : ℤ) = ((writeColOff j + (t % 8) * 8 + 2 : Nat) : ℤ) := he2.2.2.2
    have hd3_eq : (d3 : ℤ) = ((writeColOff j + (t % 8) * 8 + 3 : Nat) : ℤ) := he3.2.2.2
    -- Evaluate `Numerics.summary.writes[j].ptxValue` to the packed 4-element `bf16` value!
    let val (d : Fin sz.D) : Val 𝕜 :=
      .num .bf16 ((i.scale_softmax_rp_dropout * ∑ sp : Fin sz.Nsplit, i.dq_accum sp b0 i0 h0 d : 𝕜) : ExtReal 𝕜)
    have hpv : exactVal env M₀ (Numerics.summary.writes[j]'(by simp [Numerics.summary]; omega)).ptxValue =
        some (.pair (.pair (val d0) (val d1)) (.pair (val d2) (val d3))) := by
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
      · exact eval_fd8_write cf hL hM hspec hmem hpre_mem hpre hcuts hgrid (by decide) hbase hruns ht44
          hb_eq (by simpa [writeRowOff] using hi_eq) hh_eq
          (by simpa [writeColOff] using hd0_eq) (by simpa [writeColOff] using hd1_eq)
          (by simpa [writeColOff] using hd2_eq) (by simpa [writeColOff] using hd3_eq)
      · exact eval_fd8_write cf hL hM hspec hmem hpre_mem hpre hcuts hgrid (by decide) hbase hruns ht44
          hb_eq (by simpa [writeRowOff] using hi_eq) hh_eq
          (by rw [hd0_eq]; simp [writeColOff]; omega) (by rw [hd1_eq]; simp [writeColOff]; omega)
          (by rw [hd2_eq]; simp [writeColOff]; omega) (by rw [hd3_eq]; simp [writeColOff]; omega)
      · exact eval_fd11_write cf hL hM hspec hmem hpre_mem hpre hcuts hgrid (by decide) hbase hruns ht44
          hb_eq (by simpa [writeRowOff] using hi_eq) hh_eq
          (by simpa [writeColOff] using hd0_eq) (by simpa [writeColOff] using hd1_eq)
          (by simpa [writeColOff] using hd2_eq) (by simpa [writeColOff] using hd3_eq)
      · exact eval_fd11_write cf hL hM hspec hmem hpre_mem hpre hcuts hgrid (by decide) hbase hruns ht44
          hb_eq (by simpa [writeRowOff] using hi_eq) hh_eq
          (by rw [hd0_eq]; simp [writeColOff]; omega) (by rw [hd1_eq]; simp [writeColOff]; omega)
          (by rw [hd2_eq]; simp [writeColOff]; omega) (by rw [hd3_eq]; simp [writeColOff]; omega)
      · exact eval_fd14_write cf hL hM hspec hmem hpre_mem hpre hcuts hgrid (by decide) (by decide) hbase hruns ht44
          hb_eq (by simpa [writeRowOff] using hi_eq) hh_eq
          (by simpa [writeColOff] using hd0_eq) (by simpa [writeColOff] using hd1_eq)
          (by simpa [writeColOff] using hd2_eq) (by simpa [writeColOff] using hd3_eq)
      · exact eval_fd14_write cf hL hM hspec hmem hpre_mem hpre hcuts hgrid (by decide) (by decide) hbase hruns ht44
          hb_eq (by simpa [writeRowOff] using hi_eq) hh_eq
          (by rw [hd0_eq]; simp [writeColOff]; omega) (by rw [hd1_eq]; simp [writeColOff]; omega)
          (by rw [hd2_eq]; simp [writeColOff]; omega) (by rw [hd3_eq]; simp [writeColOff]; omega)
      · exact eval_fd14_write cf hL hM hspec hmem hpre_mem hpre hcuts hgrid (by decide) (by decide) hbase hruns ht44
          hb_eq (by simpa [writeRowOff] using hi_eq) hh_eq
          (by simpa [writeColOff] using hd0_eq) (by simpa [writeColOff] using hd1_eq)
          (by simpa [writeColOff] using hd2_eq) (by simpa [writeColOff] using hd3_eq)
      · exact eval_fd14_write cf hL hM hspec hmem hpre_mem hpre hcuts hgrid (by decide) (by decide) hbase hruns ht44
          hb_eq (by simpa [writeRowOff] using hi_eq) hh_eq
          (by rw [hd0_eq]; simp [writeColOff]; omega) (by rw [hd1_eq]; simp [writeColOff]; omega)
          (by rw [hd2_eq]; simp [writeColOff]; omega) (by rw [hd3_eq]; simp [writeColOff]; omega)
      · omega
    refine ⟨_, hpv, ?_⟩
    intro k hk e he
    rw [hw_meta.2.2] at hk ⊢
    -- Determine `target = .float .bf16` from `params.dq_ptr`:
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
    have hbe : be = b0 := Fin.ext (by omega)
    subst hbe
    have hie : ie = i0 := Fin.ext (by omega)
    subst hie
    have hhe : he' = h0 := Fin.ext (by omega)
    subst hhe
    rcases k with _ | _ | _ | _ | k
    · have hde : de = d0 := Fin.ext (by omega)
      subst hde
      refine ⟨val de, by simp [valElementOf_span4], fun f_l _ p target hev => ?_⟩
      dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_bwd_convert_dq_kernel_spec,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, val] at hev ⊢
      rw [htarget_bf16 _ p target hev, Spec.Lowering.srcValue_real]
      exact srcValue_same_float_num rfl
    · have hde : de = d1 := Fin.ext (by omega)
      subst hde
      refine ⟨val de, by simp [valElementOf_span4], fun f_l _ p target hev => ?_⟩
      dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_bwd_convert_dq_kernel_spec,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, val] at hev ⊢
      rw [htarget_bf16 _ p target hev, Spec.Lowering.srcValue_real]
      exact srcValue_same_float_num rfl
    · have hde : de = d2 := Fin.ext (by omega)
      subst hde
      refine ⟨val de, by simp [valElementOf_span4], fun f_l _ p target hev => ?_⟩
      dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_bwd_convert_dq_kernel_spec,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, val] at hev ⊢
      rw [htarget_bf16 _ p target hev, Spec.Lowering.srcValue_real]
      exact srcValue_same_float_num rfl
    · have hde : de = d3 := Fin.ext (by omega)
      subst hde
      refine ⟨val de, by simp [valElementOf_span4], fun f_l _ p target hev => ?_⟩
      dsimp (config := { instances := true }) only [MemSpec.of, memSpec, flash_bwd_convert_dq_kernel_spec,
        Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.getElem_eq_at, GetElem.getElem,
        Spec.Shape.at, Spec.Lowering.tensor_nil, Spec.Lowering.instHasSpecEntryTypeα, val] at hev ⊢
      rw [htarget_bf16 _ p target hev, Spec.Lowering.srcValue_real]
      exact srcValue_same_float_num rfl
    · omega

end Helpers

#print axioms final_values

end FA_2.flash_bwd_convert_dq_kernel.«0a3cf1ea0b».Functional
