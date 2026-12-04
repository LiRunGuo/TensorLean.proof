import Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout.transpose_fp32.sm100.transpose_fp32
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for DeepGEMM `transpose_fp32` (`sm100_ef090e4942`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled PTX
of `deep_gemm::transpose_fp32<512, 64, 32, 128, 33>` (`sm100`) directly to:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)`
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`

under `SafeFromIssue490 sz` (`(((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) * 32 ≤ 2 ^ 32`), the exact
arithmetic domain avoiding the 32-bit `madLo_s32` overflow in `smxx_layout.cuh:67`
(DeepGEMM Issue #490, formally disproved outside this domain in `Structural/Structural.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 400000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.FootprintCert
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.SummaryTactic
open _ZN9deep_gemm14transpose_fp32ILj512ELj64ELj32ELj128ELj33EEEvPKfPfj
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout
  (transpose_fp32_spec transpose_fp32_In transpose_fp32_Out)

namespace DeepGEMM.transpose_fp32.sm100_ef090e4942.Concrete

/-! ## 1. Compiled PTX & Kernel-Checked `fpExecStmt` -/

def ptx : String :=
  include_str "../../kernel.ptx"

def body : Stmt :=
  stmt_of% ptx "_ZN9deep_gemm14transpose_fp32ILj512ELj64ELj32ELj128ELj33EEEvPKfPfj"

private def t0 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 6)
private def t1 : SymTerm :=
  .app2 (.ibin .min ⟨.u, .w32⟩)
    (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 16 .w32)) t0)
    (.const 64)
private def t2 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) t1 (.const 5)
private def t4 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const 7)
private def t5 : SymTerm :=
  .app2 (.ibin .and ⟨.b, .w32⟩)
    (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 16 .w32)) (.const 3))
    (.const 4294967292)
private def t6 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 8 .w64))
    (.app2 (.mulWide ⟨.u, .w32⟩) t4 t5)
private def w16 : SymTerm := .app1 (.cvt false .w32 false .w16 .w16) t1

private def uTerm (k : ℤ) : SymTerm :=
  if k = 0 then .var (.sreg .tidX)
  else .app2 (.ibin .or ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const k)

private def addrOf (k : ℤ) : SymTerm :=
  let u16 := SymTerm.app1 (.cvt false .w32 false .w16 .w16) (uTerm k)
  let q16 := SymTerm.app2 (.ibin .div ⟨.u, .w16⟩) u16 w16
  let q32 := SymTerm.app1 (.cvt false .w16 false .w32 .w32) q16
  let qw16 := SymTerm.app2 (.ibin .mulLo ⟨.s, .w16⟩) q16 w16
  let r16 := SymTerm.app2 (.ibin .sub ⟨.s, .w16⟩) u16 qw16
  let r32 := SymTerm.app1 (.cvt false .w16 false .w32 .w32) r16
  let m32 := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) t0 r32
  let off32 := SymTerm.app3 (.madLo ⟨.s, .w32⟩) t5 q32 m32
  let byteOff := SymTerm.app2 (.mulWide ⟨.u, .w32⟩) off32 (.const 4)
  .app2 (.ibin .add ⟨.s, .w64⟩) t6 byteOff

private def gdOf (k : ℤ) : SymTerm :=
  .app1 .pnot (.app2 (.setp .ge ⟨.u, .w32⟩) (uTerm k) t2)

private def matchOp (k : ℕ) (op : SymTmaOp) : Bool :=
  match op with
  | .memStore _ (g :: _) addr .w32 1 =>
    symTermEq g (gdOf ((512 * k : ℕ) : ℤ)) && symTermEq addr (addrOf ((512 * k : ℕ) : ℤ))
  | _ => false

private def checkOps : ℕ → List SymTmaOp → Bool
  | k, [] => decide (k = 4)
  | k, op :: rest => decide (k < 4) && matchOp k op && checkOps (k + 1) rest

private def checkFp : Option FpExecOut → Bool
  | some out => out.loops.isEmpty && checkOps 0 out.ops
  | none => false

set_option maxHeartbeats 4000000 in
private theorem checkFp_eq :
    checkFp (fpExecStmt (stmtAsyncDsts body) [] [] [] body) = true := by rfl

private theorem mem_of_checkOps {ops : List SymTmaOp} :
    ∀ {k : ℕ}, checkOps k ops = true →
      ∀ op ∈ ops, ∃ s < 4, ∃ site pcRest,
        op = .memStore site (gdOf ((512 * s : ℕ) : ℤ) :: pcRest) (addrOf ((512 * s : ℕ) : ℤ)) .w32 1 := by
  induction ops with
  | nil => intro _ _ _ h; cases h
  | cons op rest ih =>
    intro k hchk op' hop'
    simp only [checkOps, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases List.mem_cons.mp hop' with rfl | hmem
    · cases op' with
      | load _ _ _ _ _ | store _ _ _ _ _ => simp [matchOp] at hchk
      | memStore site pc addr w cnt =>
        cases pc with
        | nil => simp [matchOp] at hchk
        | cons g pcRest =>
          cases w <;> simp [matchOp] at hchk
          by_cases hc1 : cnt = 1
          · subst hc1
            simp only [matchOp, Bool.and_eq_true] at hchk
            exact ⟨k, hchk.1.1, site, pcRest, by
              rw [(symTermEq_iff _ _).mp hchk.1.2.1, (symTermEq_iff _ _).mp hchk.1.2.2]
              have : (512 * (k : ℤ)) = ((512 * k : ℕ) : ℤ) := by push_cast; rfl
              rw [this]⟩
          · exfalso
            have hm := hchk.1.2
            split at hm <;> simp_all
    · exact ih hchk.2 op' hmem

private theorem fpExec_spec :
    ∃ out : FpExecOut,
      fpExecStmt (stmtAsyncDsts body) [] [] [] body = some out ∧
      out.loops = [] ∧
      ∀ op ∈ out.ops, ∃ s < 4, ∃ site pcRest,
        op = .memStore site (gdOf ((512 * s : ℕ) : ℤ) :: pcRest) (addrOf ((512 * s : ℕ) : ℤ)) .w32 1 := by
  have hc := checkFp_eq
  cases h : fpExecStmt (stmtAsyncDsts body) [] [] [] body with
  | none => simp [h, checkFp] at hc
  | some out =>
    simp only [h, checkFp, Bool.and_eq_true, List.isEmpty_iff] at hc
    exact ⟨out, rfl, hc.1, mem_of_checkOps hc.2⟩

/-! ## 2. Exact Safe Domain & Pure Arithmetic Helpers -/

/-- Exact arithmetic domain avoiding the 32-bit `madLo_s32` overflow in `smxx_layout.cuh:67`
(DeepGEMM Issue #490): `align4(MN) * 32 ≤ 2^32`. -/
def SafeFromIssue490 (sz : Sizes) : Prop :=
  (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) * 32 ≤ 2 ^ 32

private def isPureInt : SymTerm → Bool
  | .const _ | .var _ => true
  | .unknown => false
  | .app1 f a => !f.isData && isPureInt a
  | .app2 f a b =>
    !f.isData && (match f with | .cutValue _ _ => false | _ => true) && isPureInt a && isPureInt b
  | .app3 f a b c =>
    (match f with | .madLo _ | .madWide _ | .bfe _ | .prmt => true | _ => false) &&
      isPureInt a && isPureInt b && isPureInt c

private theorem evalVal_eq_map_int_eval {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option ℤ} {M₀ : Mem 𝕜} :
    ∀ {t : SymTerm}, isPureInt t = true →
      t.evalVal (fun v => (env v).map .int) M₀ = (t.eval env).map .int
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .unknown, h => by simp [isPureInt] at h
  | .app1 f a, h => by
    simp only [isPureInt, Bool.and_eq_true, Bool.not_eq_true'] at h
    have iha := evalVal_eq_map_int_eval (env := env) (M₀ := M₀) h.2
    simp only [SymTerm.evalVal, SymTerm.eval, iha, Option.bind_eq_bind]
    cases ha : a.eval env with
    | none => rfl
    | some za =>
      simp only [Option.map_some, Option.bind_some]
      rw [Fn1.evalIn_of_not_isData env (by simp [h.1]), Fn1.evalVal_int h.1]
  | .app2 f a b, h => by
    simp only [isPureInt, Bool.and_eq_true, Bool.not_eq_true'] at h
    have iha := evalVal_eq_map_int_eval (env := env) (M₀ := M₀) h.1.2
    have ihb := evalVal_eq_map_int_eval (env := env) (M₀ := M₀) h.2
    have hcut : ∀ s w, f ≠ .cutValue s w := by
      intro s w heq; subst heq; cases h.1.1.2
    simp only [SymTerm.evalVal, SymTerm.eval, iha, ihb, Option.bind_eq_bind]
    cases ha : a.eval env with
    | none => rfl
    | some za =>
      cases hb : b.eval env with
      | none => rfl
      | some zb =>
        simp only [Option.map_some, Option.bind_some]
        exact Fn2.evalVal_int h.1.1.1 hcut _ M₀ za zb
  | .app3 f a b c, h => by
    simp only [isPureInt, Bool.and_eq_true] at h
    have iha := evalVal_eq_map_int_eval (env := env) (M₀ := M₀) h.1.1.2
    have ihb := evalVal_eq_map_int_eval (env := env) (M₀ := M₀) h.1.2
    have ihc := evalVal_eq_map_int_eval (env := env) (M₀ := M₀) h.2
    cases f with
    | madLo _ | madWide _ | bfe _ | prmt =>
      simp only [SymTerm.evalVal, SymTerm.eval, iha, ihb, ihc, Option.bind_eq_bind]
      cases ha : a.eval env with
      | none => rfl
      | some za =>
        cases hb : b.eval env with
        | none => rfl
        | some zb =>
          cases hc : c.eval env with
          | none => rfl
          | some zc =>
            simp only [Option.map_some, Option.bind_some]
            exact Fn3.evalVal_int (𝕜 := 𝕜) rfl za zb zc
    | _ => cases h.1.1.1

private theorem eval_of_evalInt_pure {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option ℤ} {M₀ : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (hp : isPureInt t = true)
    (he : evalInt (fun v => (env v).map Val.int) M₀ t = some z) :
    t.eval env = some z := by
  have hv : t.evalVal (fun v => (env v).map .int) M₀ = some (.int z) := evalVal_of_evalInt he
  rw [evalVal_eq_map_int_eval hp] at hv
  cases he' : t.eval env with
  | none => rw [he'] at hv; cases hv
  | some z' => rw [he'] at hv; simp only [Option.map_some, Option.some.injEq, Val.int.injEq] at hv; exact congrArg some hv

private theorem emod_add_l (a b m : ℤ) : (a % m + b) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem nat_and_mask_low2 (n : Nat) (hn : n < 2 ^ 32) :
    n &&& 4294967292 = (n / 4) * 4 := by
  have hmask : ∀ j < 32, (4294967292 : Nat).testBit j = decide (2 ≤ j) := by
    have hc : (List.range 32).all (fun j => (4294967292 : Nat).testBit j == decide (2 ≤ j)) = true := by decide
    intro j hj
    exact beq_iff_eq.mp (List.all_eq_true.mp hc j (List.mem_range.mpr hj))
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hdecomp : n = 2 ^ 2 * (n / 4) + n % 4 := by omega
  have hL : n.testBit i = if i < 2 then (n % 4).testBit i else (n / 4).testBit (i - 2) := by
    conv_lhs => rw [hdecomp]
    exact Nat.testBit_two_pow_mul_add (n / 4) (by omega) i
  have hR : ((n / 4) * 4).testBit i = if i < 2 then false else (n / 4).testBit (i - 2) := by
    have : (n / 4) * 4 = 2 ^ 2 * (n / 4) + 0 := by omega
    rw [this, Nat.testBit_two_pow_mul_add (n / 4) (by decide) i]
    split_ifs <;> simp
  rw [hL, hR]
  by_cases h32 : i < 32
  · rw [hmask i h32]
    by_cases h2 : i < 2
    · simp [h2, show ¬ 2 ≤ i by omega]
    · simp [h2, show 2 ≤ i by omega]
  · have hM0 : (4294967292 : Nat).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : (4294967292 : Nat) < 2 ^ 32)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ i)))
    have hq0 : (n / 4).testBit (i - 2) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (show n / 4 < 2 ^ 30 by omega)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 30 ≤ i - 2)))
    simp [hM0, hq0, show ¬ i < 2 by omega]

private theorem nat_or_disjoint_512 (t s : Nat) (ht : t < 512) :
    t ||| (512 * s) = t + 512 * s := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have h512 : 512 * s = 2 ^ 9 * s + 0 := by omega
  have hadd : t + 512 * s = 2 ^ 9 * s + t := by omega
  rw [hadd, h512, Nat.testBit_two_pow_mul_add s (by decide : 0 < 2 ^ 9) i,
      Nat.testBit_two_pow_mul_add s (by omega : t < 2 ^ 9) i]
  by_cases hi : i < 9
  · simp [hi]
  · have ht0 : t.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (show t < 2 ^ 9 by omega)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 ≤ i)))
    simp [hi, ht0]

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem evalInt_and_u32_mask {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {n : Nat}
    (ha : evalInt env M a = some (n : ℤ)) (hn : n < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .and ⟨.b, .w32⟩) a (.const 4294967292)) = some (((n / 4) * 4 : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, bitsOf,
    reduceCtorEq, ↓reduceIte, Width.bits, Option.map_some, Option.some.injEq]
  have h1 : ((n : ℤ) % 2 ^ 32).toNat = n := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg n) (by omega)]; exact Int.toNat_natCast n
  have h2 : ((4294967292 : ℤ) % 2 ^ 32).toNat = 4294967292 := by decide
  rw [h1, h2, nat_and_mask_low2 n hn]
  exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem evalInt_or_b32_512 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm}
    {t s : Nat} (ha : evalInt env M a = some (t : ℤ)) (ht : t < 512) (hs : s < 4) :
    evalInt env M (.app2 (.ibin .or ⟨.b, .w32⟩) a (.const ((512 * s : ℕ) : ℤ))) =
      some ((t + 512 * s : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, bitsOf,
    reduceCtorEq, ↓reduceIte, Width.bits, Option.map_some, Option.some.injEq]
  have h1 : ((t : ℤ) % 2 ^ 32).toNat = t := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg t) (by omega)]; exact Int.toNat_natCast t
  have h2 : (((512 * s : ℕ) : ℤ) % 2 ^ 32).toNat = 512 * s := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]; exact Int.toNat_natCast _
  rw [h1, h2, nat_or_disjoint_512 t s ht]
  exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem evalInt_cvt_u32_u16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 16) :
    evalInt env M (.app1 (.cvt false .w32 false .w16 .w16) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    false_and, Width.bits, Option.map_some, Option.some.injEq]
  omega

private theorem evalInt_cvt_u16_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 16) :
    evalInt env M (.app1 (.cvt false .w16 false .w32 .w32) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    false_and, Width.bits, Option.map_some, Option.some.injEq]
  omega

private theorem evalInt_div_u16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 16) (hy0 : 0 < y) (hyl : y < 2 ^ 16) :
    evalInt env M (.app2 (.ibin .div ⟨.u, .w16⟩) a b) = some (x / y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits,
    reduceCtorEq, false_and, or_false, ↓reduceIte]
  have hy_mod : y % 2 ^ 16 = y := Int.emod_eq_of_lt (by omega) hyl
  have hx_mod : x % 2 ^ 16 = x := Int.emod_eq_of_lt hx0 hxl
  simp only [hy_mod, hx_mod, show y ≠ 0 by omega, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hx0 (by omega)) (lt_of_le_of_lt (Int.ediv_le_self y hx0) hxl)

private theorem evalInt_mulLo_s16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 15) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 15)
    (hxy : x * y < 2 ^ 15) :
    evalInt env M (.app2 (.ibin .mulLo ⟨.s, .w16⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  have sx : toSigned .w16 x = x := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have sy : toSigned .w16 y = y := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  rw [sx, sy]
  exact Int.emod_eq_of_lt (mul_nonneg hx0 hy0) (by simp only [Width.bits]; omega)

private theorem evalInt_sub_s16 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 15) (hy0 : 0 ≤ y) (hyx : y ≤ x) :
    evalInt env M (.app2 (.ibin .sub ⟨.s, .w16⟩) a b) = some (x - y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Option.map_some, Option.some.injEq]
  have sx : toSigned .w16 x = x := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have sy : toSigned .w16 y = y := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  rw [sx, sy]
  exact Int.emod_eq_of_lt (by omega) (by simp only [Width.bits]; omega)

private theorem evalInt_madLo32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b c : SymTerm} {x y z : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hc : evalInt env M c = some z)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31)
    (hz0 : 0 ≤ z) (hz1 : z < 2 ^ 31) :
    evalInt env M (.app3 (.madLo ⟨.s, .w32⟩) a b c) = some ((x * y + z) % 2 ^ 32) := by
  have hva := evalVal_of_evalInt ha
  have hvb := evalVal_of_evalInt hb
  have hvc := evalVal_of_evalInt hc
  have hfv : Fn3.evalVal (𝕜 := 𝕜) (.madLo ⟨.s, .w32⟩) (.int x) (.int y) (.int z) =
      some (.int ((x * y + z) % 2 ^ 32)) := rfl
  simp only [evalInt, SymTerm.evalVal, Option.bind_eq_bind, hva, hvb, hvc, Option.bind_some, hfv]

private theorem evalInt_mulWide_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 32) :
    evalInt env M (.app2 (.mulWide ⟨.u, .w32⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, reduceCtorEq, Width.bits, Option.map_some, Option.some.injEq]
  have hmul_hi : x * y < 2 ^ 64 := by nlinarith
  exact Int.emod_eq_of_lt (mul_nonneg hx0 hy0) hmul_hi

private theorem evalInt_add64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .add ⟨.s, .w64⟩) a b) = some ((x + y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Option.map_some, Option.some.injEq]
  have hmod : ∀ u : ℤ, toSigned .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
    intro u; dsimp [toSigned, Width.bits]; split_ifs <;> omega
  show (toSigned .w64 x + toSigned .w64 y) % 2 ^ 64 = (x + y) % 2 ^ 64
  rw [Int.add_emod, hmod x, hmod y, ← Int.add_emod]

/-! ## 3. Launch Precondition Extraction & Output-Cell Bridge -/

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hntid_eq : L.ntid = some ⟨512, 1, 1⟩
  hny_lt   : L.nctaid.y < 65536
  hload_out : L.param.load 8 .w64 = some (.int (paramInt L 8 .w64))
  hout_0   : 0 ≤ paramInt L 8 .w64
  hout_lt  : paramInt L 8 .w64 < 2 ^ 64
  hload_mn : L.param.load 16 .w32 = some (.int (paramInt L 16 .w32))
  hmn_eq   : paramInt L 16 .w32 = (sz.MN : ℤ)
  hmn_lt   : sz.MN < 2147483648
  hsfk_eq  : sz.SFK = 32
  hgx_eq   : L.nctaid.x = (sz.MN + 63) / 64
  hgy_eq   : L.nctaid.y = sz.G
  hgz_eq   : L.nctaid.z = 1

private theorem cuda_param_facts {L : Launch 𝕜} (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (nm : String) (p : Param) (off : Nat) (ty : SrcType) (w : Width)
    (hbind : binding nm = some (.param p.name off ty))
    (hpmem : p ∈ params)
    (hpw : ty.ptxWidth = some w) (hnotf : ∀ fmt, ty ≠ .float fmt) :
    MemRead.load L.param (p.offset + off) w = some (.int (paramInt L (p.offset + off) w)) ∧
    MemRead.intAt? L.param (p.offset + off) w = some (paramInt L (p.offset + off) w) ∧
    0 ≤ paramInt L (p.offset + off) w ∧ paramInt L (p.offset + off) w < 2 ^ w.bits := by
  have h := hC.2.2.2.2 nm p.name off ty hbind p hpmem rfl
  cases ty with
  | float fmt => exact absurd rfl (hnotf fmt)
  | int _ _ | bool | pointer _ =>
    obtain ⟨_z, _hc, _h0, _hlt⟩ := h w hpw
    have _hload := (fun {a} (hc : MemRead.cellAt? L.param a w = some (.int _z)) => show MemRead.load L.param a w = some (.int _z) from by unfold MemRead.load; rw [hc]; rfl) _hc
    have _hint := (fun {a} (hl : MemRead.load L.param a w = some (.int _z)) => show MemRead.intAt? L.param a w = some _z from by simp [MemRead.intAt?, hl]) _hload
    have _hp := (fun {a} (hi : MemRead.intAt? L.param a w = some _z) => show paramInt L a w = _z from by simp [paramInt, Mem.intAt?, hi]) _hint
    exact ⟨by rw [_hp]; exact _hload, by rw [_hp]; exact _hint, by rw [_hp]; exact _h0, by rw [_hp]; exact _hlt⟩

private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  have hp8 := cuda_param_facts hC "out" (params[1]'(by decide)) 0 (.pointer (.float .fp32)) .w64
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  have hp16 := cuda_param_facts hC "mn" (params[2]'(by decide)) 0 (.int .w32 false) .w32
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  have hoff8 : (params[1]'(by decide)).offset + 0 = 8 := rfl
  have hoff16 : (params[2]'(by decide)).offset + 0 = 16 := rfl
  rw [hoff8] at hp8
  rw [hoff16] at hp16
  have hitems := hpre.2
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, transpose_fp32_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hitems
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hitems
  obtain ⟨_, hmn_item, hsfk_item, hmn_bound, hgrid_item, _⟩ := hitems
  have hmn_eq : paramInt L 16 .w32 = (sz.MN : ℤ) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp16.2.1] at hmn_item
    exact hmn_item
  have hsfk_eq : sz.SFK = 32 := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hsfk_item
    omega
  have hmn_lt : sz.MN < 2147483648 := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp16.2.1] at hmn_bound
    omega
  have hgrid : L.nctaid.x = (sz.MN + 63) / 64 ∧ L.nctaid.y = sz.G ∧ L.nctaid.z = 1 := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp16.2.1] at hgrid_item
    have h1 : (paramInt L 16 .w32 + 64 - 1).tdiv 64 = (((sz.MN + 63) / 64 : ℕ) : ℤ) := by
      rw [hmn_eq]
      have hnn : (0 : ℤ) ≤ (sz.MN : ℤ) + 64 - 1 := by omega
      rw [Int.tdiv_eq_ediv_of_nonneg hnn]
      omega
    have h159 : Int.tdiv 159 128 = 1 := rfl
    obtain ⟨hx, hy, hz⟩ := hgrid_item
    rw [h1, h159, mul_one] at hx
    exact ⟨by omega, by omega, by omega⟩
  exact ⟨hC.1, hC.2.2.1, hp8.1, hp8.2.2.1, hp8.2.2.2, hp16.1, hmn_eq, hmn_lt, hsfk_eq,
    hgrid.1, hgrid.2.1, hgrid.2.2⟩

private theorem outputCell_out {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (g m q : ℕ) (hg : g < sz.G) (hm : m < sz.MN) (hq : q < 32) :
    let padMN : ℕ := (sz.MN + 3) / 4 * 4
    let aZ : ℤ := paramInt L 8 .w64 + (((g : ℤ) * 32 + (q : ℤ)) * (padMN : ℤ) + (m : ℤ)) * 4
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ aZ .w32 := by
  intro padMN aZ
  have hint8 : MemRead.intAt? L.param 8 .w64 = some (paramInt L 8 .w64) := by
    simp [MemRead.intAt?, F.hload_out]
  have hint16 : MemRead.intAt? L.param 16 .w32 = some (paramInt L 16 .w32) := by
    simp [MemRead.intAt?, F.hload_mn]
  refine ⟨_, rfl, _, List.Mem.head _, _, rfl, ⟨⟨g, hg⟩, ⟨m, hm⟩, ⟨q, by rw [F.hsfk_eq]; exact hq⟩, ()⟩,
    .float .fp32, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, transpose_fp32_spec]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, binding, hint8, hint16]
  rw [F.hmn_eq]
  have hdiv : ((sz.MN : ℤ) + 3).tdiv 4 * 4 = (padMN : ℤ) := by
    have hnn : (0 : ℤ) ≤ (sz.MN : ℤ) + 3 := by omega
    rw [Int.tdiv_eq_ediv_of_nonneg hnn]
    dsimp only [padMN]; push_cast; omega
  rw [hdiv]

private theorem outputCell_inMem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hvim : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    {a : ℤ} {w : Width}
    (hoc : OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ a w) :
    0 ≤ a ∧ a + (w.bytes : ℤ) ≤ 2 ^ 64 := by
  rcases hoc with ⟨layout, hlay, view, hv, fl, hfl, idx, target, hev, htw⟩
  exact (hvim layout hlay).2 view hv fl hfl idx a target w hev htw

private def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  w = .w32 ∧
  ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (b : ℤ) .w32

/-! ## 4. Exact Per-Op Evaluation Under `SafeFromIssue490` -/

private theorem eval_all_ops {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) (hsafe : SafeFromIssue490 sz)
    (cid : Dim3) (t : ℕ)
    (hcx_lt : cid.x < L.nctaid.x) (hcy_lt : cid.y < L.nctaid.y)
    (ht : t < 512)
    (env : Var → Option ℤ)
    (htx : env (.sreg .tidX) = some (t : ℤ))
    (hcx : env (.sreg .ctaidX) = some (cid.x : ℤ))
    (hcy : env (.sreg .ctaidY) = some (cid.y : ℤ))
    (hp8 : env (.param 8 .w64) = some (paramInt L 8 .w64))
    (hp16 : env (.param 16 .w32) = some (paramInt L 16 .w32)) :
    let w := min (sz.MN - cid.x * 64) 64
    let padMN := (sz.MN + 3) / 4 * 4
    (∀ s : ℕ, s < 4 →
      (gdOf ((512 * s : ℕ) : ℤ)).eval env = some (if t + 512 * s < w * 32 then 1 else 0)) ∧
    (∀ s : ℕ, s < 4 → t + 512 * s < w * 32 →
      let u := t + 512 * s
      let q := u / w
      let m := cid.x * 64 + u % w
      q < 32 ∧ m < sz.MN ∧
      (addrOf ((512 * s : ℕ) : ℤ)).eval env =
        some ((paramInt L 8 .w64 + (((cid.y : ℤ) * 32 + (q : ℤ)) * (padMN : ℤ) + (m : ℤ)) * 4) % 2 ^ 64)) := by
  intro w padMN
  let venv : Var → Option (Val 𝕜) := fun v => (env v).map Val.int
  have hcx_b : cid.x * 64 < sz.MN := by rw [F.hgx_eq] at hcx_lt; omega
  have hcy_b : cid.y < 65536 := lt_trans hcy_lt F.hny_lt
  have hw_pos : 1 ≤ w := by dsimp only [w]; omega
  have hw_le : w ≤ 64 := Nat.min_le_right _ _
  have hmn_lt := F.hmn_lt
  have hpad_b : (padMN : ℤ) * 32 ≤ 2 ^ 32 := hsafe
  have hpad_lt : padMN < 2 ^ 31 := by
    have : (padMN : ℤ) * 32 ≤ 2 ^ 32 := hsafe; omega
  have htid_ev : evalInt venv M₀ (.var (.sreg .tidX)) = some (t : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, htx]
  have hcx_ev : evalInt venv M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, hcx]
  have hcy_ev : evalInt venv M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, hcy]
  have hp8_ev : evalInt venv M₀ (.var (.param 8 .w64)) = some (paramInt L 8 .w64) := by
    simp [evalInt, SymTerm.evalVal, venv, hp8]
  have hp16_ev : evalInt venv M₀ (.var (.param 16 .w32)) = some (sz.MN : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, hp16, F.hmn_eq]
  have ht0_ev : evalInt venv M₀ t0 = some ((cid.x * 64 : ℕ) : ℤ) := by
    unfold t0
    change evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const ((6 : ℕ) : ℤ))) = _
    rw [evalInt_shl32 (bas := .b) (k := 6) (by decide) hcx_ev]
    congr 1; push_cast; omega
  have ht1_ev : evalInt venv M₀ t1 = some (w : ℤ) := by
    unfold t1
    have hsub : evalInt venv M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 16 .w32)) t0) =
        some ((sz.MN - cid.x * 64 : ℕ) : ℤ) := by
      rw [evalInt_sub32 hp16_ev ht0_ev]
      congr 1; omega
    rw [evalInt_min_u32 hsub (evalInt_const venv M₀ 64)]
    congr 1
    have hmin_eq : min ((sz.MN - cid.x * 64 : ℕ) : ℤ) 64 = (w : ℤ) := by dsimp only [w]; omega
    rw [hmin_eq]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht2_ev : evalInt venv M₀ t2 = some ((w * 32 : ℕ) : ℤ) := by
    unfold t2
    change evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) t1 (.const ((5 : ℕ) : ℤ))) = _
    rw [evalInt_shl32 (bas := .b) (k := 5) (by decide) ht1_ev]
    congr 1; push_cast; omega
  have ht4_ev : evalInt venv M₀ t4 = some ((cid.y * 128 : ℕ) : ℤ) := by
    unfold t4
    change evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const ((7 : ℕ) : ℤ))) = _
    rw [evalInt_shl32 (bas := .b) (k := 7) (by decide) hcy_ev]
    congr 1; push_cast; omega
  have ht5_ev : evalInt venv M₀ t5 = some (padMN : ℤ) := by
    unfold t5
    have hadd3 : evalInt venv M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 16 .w32)) (.const 3)) =
        some ((sz.MN + 3 : ℕ) : ℤ) := by
      rw [evalInt_add32 hp16_ev (evalInt_const venv M₀ 3)]
      congr 1; push_cast; omega
    exact evalInt_and_u32_mask hadd3 (by omega)
  have ht6_ev : evalInt venv M₀ t6 =
      some ((paramInt L 8 .w64 + ((cid.y * 128 : ℕ) : ℤ) * (padMN : ℤ)) % 2 ^ 64) := by
    unfold t6
    have hmw := evalInt_mulWide_u32 ht4_ev ht5_ev (by omega) (by omega) (by omega) (by omega)
    exact evalInt_add64 hp8_ev hmw
  have hw16_ev : evalInt venv M₀ w16 = some (w : ℤ) := by
    unfold w16
    exact evalInt_cvt_u32_u16 ht1_ev (by omega) (by omega)
  have hu_ev : ∀ s : ℕ, s < 4 →
      evalInt venv M₀ (uTerm ((512 * s : ℕ) : ℤ)) = some ((t + 512 * s : ℕ) : ℤ) := by
    intro s hs
    unfold uTerm
    split_ifs with h0
    · have hs0 : s = 0 := by omega
      subst hs0; simpa using htid_ev
    · exact evalInt_or_b32_512 htid_ev ht hs
  constructor
  · intro s hs
    have hpure : isPureInt (gdOf ((512 * s : ℕ) : ℤ)) = true := by
      unfold gdOf uTerm t2 t1 t0; split_ifs <;> rfl
    apply eval_of_evalInt_pure (M₀ := M₀) hpure
    unfold gdOf
    have hge := evalInt_setp_u (c := .ge) (w := .w32) (hu_ev s hs) ht2_ev
    rw [evalInt_pnot hge]
    congr 1
    simp only [Cmp.eval, decide_eq_true_eq]
    split_ifs <;> omega
  · intro s hs hlt
    have hq_lt : (t + 512 * s) / w < 32 := Nat.div_lt_of_lt_mul (by omega)
    have hr_lt : (t + 512 * s) % w < w := Nat.mod_lt _ (by omega)
    have hr_le : (t + 512 * s) % w < sz.MN - cid.x * 64 := lt_of_lt_of_le hr_lt (Nat.min_le_left _ _)
    have hm_lt : cid.x * 64 + (t + 512 * s) % w < sz.MN := by omega
    refine ⟨hq_lt, hm_lt, ?_⟩
    have hpure : isPureInt (addrOf ((512 * s : ℕ) : ℤ)) = true := by
      unfold addrOf uTerm t6 t5 t4 w16 t1 t0; split_ifs <;> rfl
    apply eval_of_evalInt_pure (M₀ := M₀) hpure
    unfold addrOf
    set u := t + 512 * s
    set q := u / w
    set r := u % w
    set m := cid.x * 64 + r
    have hu16_ev : evalInt venv M₀ (.app1 (.cvt false .w32 false .w16 .w16) (uTerm ((512 * s : ℕ) : ℤ))) =
        some (u : ℤ) :=
      evalInt_cvt_u32_u16 (hu_ev s hs) (by omega) (by omega)
    have hq16_ev : evalInt venv M₀ (.app2 (.ibin .div ⟨.u, .w16⟩)
        (.app1 (.cvt false .w32 false .w16 .w16) (uTerm ((512 * s : ℕ) : ℤ))) w16) = some (q : ℤ) := by
      rw [evalInt_div_u16 hu16_ev hw16_ev (by omega) (by omega) (by omega) (by omega)]
      exact congrArg some (Int.natCast_ediv u w).symm
    have hq32_ev : evalInt venv M₀ (.app1 (.cvt false .w16 false .w32 .w32)
        (.app2 (.ibin .div ⟨.u, .w16⟩)
          (.app1 (.cvt false .w32 false .w16 .w16) (uTerm ((512 * s : ℕ) : ℤ))) w16)) = some (q : ℤ) :=
      evalInt_cvt_u16_u32 hq16_ev (Int.natCast_nonneg q) (by omega)
    have hqw16_ev : evalInt venv M₀ (.app2 (.ibin .mulLo ⟨.s, .w16⟩)
        (.app2 (.ibin .div ⟨.u, .w16⟩)
          (.app1 (.cvt false .w32 false .w16 .w16) (uTerm ((512 * s : ℕ) : ℤ))) w16) w16) =
        some ((q * w : ℕ) : ℤ) := by
      have hqw_lt : (q : ℤ) * (w : ℤ) < 2 ^ 15 := by nlinarith
      rw [evalInt_mulLo_s16 hq16_ev hw16_ev (Int.natCast_nonneg q) (by omega) (by omega) (by omega) hqw_lt]
      push_cast; rfl
    have hr16_ev : evalInt venv M₀ (.app2 (.ibin .sub ⟨.s, .w16⟩)
        (.app1 (.cvt false .w32 false .w16 .w16) (uTerm ((512 * s : ℕ) : ℤ)))
        (.app2 (.ibin .mulLo ⟨.s, .w16⟩)
          (.app2 (.ibin .div ⟨.u, .w16⟩)
            (.app1 (.cvt false .w32 false .w16 .w16) (uTerm ((512 * s : ℕ) : ℤ))) w16) w16)) =
        some (r : ℤ) := by
      have hdivmod : q * w + r = u := Nat.div_add_mod' u w
      rw [evalInt_sub_s16 hu16_ev hqw16_ev (by omega) (by omega) (by omega) (by omega)]
      congr 1; omega
    have hr32_ev := evalInt_cvt_u16_u32 hr16_ev (by omega) (by omega)
    have hm32_ev : evalInt venv M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t0
        (.app1 (.cvt false .w16 false .w32 .w32)
          (.app2 (.ibin .sub ⟨.s, .w16⟩)
            (.app1 (.cvt false .w32 false .w16 .w16) (uTerm ((512 * s : ℕ) : ℤ)))
            (.app2 (.ibin .mulLo ⟨.s, .w16⟩)
              (.app2 (.ibin .div ⟨.u, .w16⟩)
                (.app1 (.cvt false .w32 false .w16 .w16) (uTerm ((512 * s : ℕ) : ℤ))) w16) w16)))) =
        some (m : ℤ) := by
      rw [evalInt_add32 ht0_ev hr32_ev]
      congr 1; dsimp only [m]; push_cast; omega
    have hmad_no_wrap : (padMN : ℤ) * (q : ℤ) + (m : ℤ) < 2 ^ 32 := by
      have hq31 : (q : ℤ) ≤ 31 := by omega
      have hmp : (m : ℤ) < (padMN : ℤ) := by dsimp only [padMN]; omega
      nlinarith
    have hmad_ev : evalInt venv M₀ (.app3 (.madLo ⟨.s, .w32⟩) t5
        (.app1 (.cvt false .w16 false .w32 .w32)
          (.app2 (.ibin .div ⟨.u, .w16⟩)
            (.app1 (.cvt false .w32 false .w16 .w16) (uTerm ((512 * s : ℕ) : ℤ))) w16))
        (.app2 (.ibin .add ⟨.s, .w32⟩) t0
          (.app1 (.cvt false .w16 false .w32 .w32)
            (.app2 (.ibin .sub ⟨.s, .w16⟩)
              (.app1 (.cvt false .w32 false .w16 .w16) (uTerm ((512 * s : ℕ) : ℤ)))
              (.app2 (.ibin .mulLo ⟨.s, .w16⟩)
                (.app2 (.ibin .div ⟨.u, .w16⟩)
                  (.app1 (.cvt false .w32 false .w16 .w16) (uTerm ((512 * s : ℕ) : ℤ))) w16) w16))))) =
        some ((padMN : ℤ) * (q : ℤ) + (m : ℤ)) := by
      rw [evalInt_madLo32 ht5_ev hq32_ev hm32_ev (by omega) (by omega) (by positivity) (by omega) (by omega) (by omega)]
      congr 1
      exact Int.emod_eq_of_lt (by positivity) hmad_no_wrap
    have hbyte_ev := evalInt_mulWide_u32 hmad_ev (evalInt_const venv M₀ 4)
      (by positivity) hmad_no_wrap (by decide) (by decide)
    rw [evalInt_add64 ht6_ev hbyte_ev]
    congr 1
    rw [emod_add_l]
    congr 1; push_cast; ring

/-! ## 5. Top-Level Concrete Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

/-- **Main Concrete Theorem** for DeepGEMM `transpose_fp32` (`sm100_ef090e4942`):
For ANY launch `L` satisfying `CudaLaunchFits memSpec L`, any initial global memory `M₀` with
`M₀.CellsLe8` and no `.pair` cell strictly straddling a non-output address, and any launch
precondition in the exact Issue #490 safe domain `SafeFromIssue490 sz` (`align4(MN) * 32 ≤ 2^32`),
EVERY multi-CTA `SGridStep*` reachable state `g` from `SGridConfig.init body L regs M₀` satisfies:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (global memory frame), AND
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`. -/
theorem sgrid_frame_and_footprint
    {m n : Nat} {L : Launch 𝕜} {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hm : m ≤ L.nctaid.x * L.nctaid.y * L.nctaid.z)
    (hn : n = 512)
    (hm8 : M₀.CellsLe8)
    (hnp : ∀ a : Addr, ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hpre_ex : ∃ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hpre_all : ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ∧
      SafeFromIssue490 sz)
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op) := by
  obtain ⟨out, hfp, hloops_eq, hops_mem⟩ := fpExec_spec
  obtain ⟨sz₀, s₀, i₀, hpre₀⟩ := hpre_ex
  have F₀ := extract_pre_facts hC hpre₀
  have hsafe₀ := (hpre_all sz₀ s₀ i₀ hpre₀).2
  have hcta_bounds : ∀ c : Fin m,
      (L.cta c.val).ctaid.x < L.nctaid.x ∧
      (L.cta c.val).ctaid.y < L.nctaid.y ∧
      (L.cta c.val).ctaid.z < L.nctaid.z := by
    intro c
    have hcm : c.val < L.nctaid.x * L.nctaid.y * L.nctaid.z := lt_of_lt_of_le c.isLt hm
    have hxy_pos : 0 < L.nctaid.x * L.nctaid.y := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hcm
    have hxpos : 0 < L.nctaid.x := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hxy_pos
    have hypos : 0 < L.nctaid.y := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hxy_pos
    have hctaid : (L.cta c.val).ctaid = L.nctaid.pos c.val := by
      unfold Launch.cta; simp [hcluster, Dim3.size]
    rw [hctaid]; dsimp only [Dim3.pos]
    refine ⟨Nat.mod_lt _ hxpos, Nat.mod_lt _ hypos, ?_⟩
    exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hxpos hypos)).mpr (by simpa [Nat.mul_comm] using hcm)
  have hmain :=
    sgrid_footprint_of_fpExec_noPairStraddle (𝕜 := 𝕜) (L := L) (body := body) (regs := regs) (M₀ := M₀)
      (AW := AllowedWrite L M₀) (AR := fun _ _ => True)
      hfp
      (fun c tid => by
        let cid := (L.cta c.val).ctaid
        let env : Var → Option ℤ := fun
          | .sreg .tidX   => some (tid.val : ℤ)
          | .sreg .ctaidX => some (cid.x : ℤ)
          | .sreg .ctaidY => some (cid.y : ℤ)
          | .sreg .ctaidZ => some (cid.z : ℤ)
          | .param off w  =>
            match L.param.load off w with
            | some (.int z) => if 0 ≤ z ∧ z < 2 ^ w.bits then some z else none
            | _ => none
          | _ => none
        obtain ⟨hcx_lt, hcy_lt, hcz_lt⟩ := hcta_bounds c
        have htid_lt : tid.val < 512 := hn ▸ tid.isLt
        have hcta_param : (L.cta c.val).param = L.param := by
          unfold Launch.cta; simp [hcluster, Dim3.size]
        have hcta_ntid : (L.cta c.val).ntid = some ⟨512, 1, 1⟩ := by
          unfold Launch.cta; simp [hcluster, Dim3.size, F₀.hntid_eq]
        have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by
          unfold Launch.cta; simp [hcluster, Dim3.size]
        have hcx_lt32 : cid.x < 2 ^ 32 := by dsimp only [cid]; have := F₀.hgx_eq; have := F₀.hmn_lt; omega
        have hcy_lt32 : cid.y < 2 ^ 32 := by dsimp only [cid]; have := F₀.hny_lt; omega
        have hcz_lt32 : cid.z < 2 ^ 32 := by dsimp only [cid]; have := F₀.hgz_eq; omega
        have hok : FpEnvOk (L.cta c.val) tid.val env := {
          noInit := fun _ _ => rfl
          sreg32 := fun sr _ v hv z hz => by
            cases sr <;> simp [env] at hz
            · subst hz
              simp [Launch.sreg, hcta_ntid, Launch.localTid, Launch.clustered, hcta_cluster,
                Dim3.size] at hv
              rw [Nat.mod_eq_of_lt htid_lt] at hv
              subst hv; exact ⟨rfl, by omega⟩
            · subst hz
              simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
              subst hv; exact ⟨rfl, by omega⟩
            · subst hz
              simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
              subst hv; exact ⟨rfl, by omega⟩
            · subst hz
              simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
              subst hv; exact ⟨rfl, by omega⟩
          sreg64 := fun sr hw _ _ _ hz => by
            cases sr <;> simp [env, SReg.width] at hw hz
          param := fun off w v hv z hz => by
            rw [hcta_param] at hv
            simp only [env] at hz
            rw [hv] at hz
            cases v with
            | int z' =>
              simp only at hz
              split_ifs at hz with hfit
              injection hz with hz; subst hz
              refine ⟨by simp [Val.bits?, Int.emod_eq_of_lt hfit.1 hfit.2],
                by simp [Val.Fits, hfit.1, hfit.2]⟩
            | num _ _ | pair _ _ => cases hz
        }
        have hp_env : ∀ off w, L.param.load off w = some (.int (paramInt L off w)) →
            0 ≤ paramInt L off w → paramInt L off w < 2 ^ w.bits →
            env (.param off w) = some (paramInt L off w) := by
          intro off w hld hlo hhi
          dsimp only [env]; rw [hld]; simp [hlo, hhi]
        have hp8_e := hp_env 8 .w64 F₀.hload_out F₀.hout_0 F₀.hout_lt
        have hp16_e := hp_env 16 .w32 F₀.hload_mn (by rw [F₀.hmn_eq]; omega)
          (by rw [F₀.hmn_eq]; simp [Width.bits]; have := F₀.hmn_lt; omega)
        have hev₀ := eval_all_ops (M₀ := M₀) F₀ hsafe₀ cid tid.val hcx_lt hcy_lt htid_lt env rfl rfl rfl hp8_e hp16_e
        refine ⟨env, hok, ?_, by rw [hloops_eq]; intro vc hvc; cases hvc⟩
        intro op hop
        obtain ⟨s_idx, hs_lt, site, pcRest, rfl⟩ := hops_mem op hop
        intro hpc
        have hgd_ne := hpc (gdOf ((512 * s_idx : ℕ) : ℤ)) List.mem_cons_self
        have hgd_ev := hev₀.1 s_idx hs_lt
        rw [hgd_ev] at hgd_ne
        have hlt : tid.val + 512 * s_idx < min (sz₀.MN - cid.x * 64) 64 * 32 := by
          split_ifs at hgd_ne with h
          · exact h
          · exact absurd rfl hgd_ne
        obtain ⟨hq₀, hm₀, haddr₀⟩ := hev₀.2 s_idx hs_lt hlt
        refine ⟨by decide, _, haddr₀, fun j hj => ?_⟩
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [Nat.zero_mul, Nat.add_zero]
        refine ⟨rfl, fun sz s i hpre => ?_⟩
        have F := extract_pre_facts hC hpre
        have ⟨hvim, hsafe⟩ := hpre_all sz s i hpre
        have hp16_e' := hp_env 16 .w32 F.hload_mn (by rw [F.hmn_eq]; omega)
          (by rw [F.hmn_eq]; simp [Width.bits]; have := F.hmn_lt; omega)
        have hev := eval_all_ops (M₀ := M₀) F hsafe cid tid.val hcx_lt hcy_lt htid_lt env rfl rfl rfl hp8_e hp16_e'
        have hgd_ne' := hpc (gdOf ((512 * s_idx : ℕ) : ℤ)) List.mem_cons_self
        rw [hev.1 s_idx hs_lt] at hgd_ne'
        have hlt' : tid.val + 512 * s_idx < min (sz.MN - cid.x * 64) 64 * 32 := by
          split_ifs at hgd_ne' with h
          · exact h
          · exact absurd rfl hgd_ne'
        obtain ⟨hq, hm', haddr⟩ := hev.2 s_idx hs_lt hlt'
        have hoc := outputCell_out (M₀ := M₀) F cid.y
          (cid.x * 64 + (tid.val + 512 * s_idx) % min (sz.MN - cid.x * 64) 64)
          ((tid.val + 512 * s_idx) / min (sz.MN - cid.x * 64) 64)
          (F.hgy_eq ▸ hcy_lt) hm' hq
        have hmem := outputCell_inMem hvim hoc
        have heq := Option.some.inj (haddr₀.symm.trans haddr)
        have hmod : (paramInt L 8 .w64 + (((cid.y : ℤ) * 32 +
            (((tid.val + 512 * s_idx) / min (sz.MN - cid.x * 64) 64 : ℕ) : ℤ)) *
            (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) +
            ((cid.x * 64 + (tid.val + 512 * s_idx) % min (sz.MN - cid.x * 64) 64 : ℕ) : ℤ)) * 4) % 2 ^ 64 =
            paramInt L 8 .w64 + (((cid.y : ℤ) * 32 +
            (((tid.val + 512 * s_idx) / min (sz.MN - cid.x * 64) 64 : ℕ) : ℤ)) *
            (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) +
            ((cid.x * 64 + (tid.val + 512 * s_idx) % min (sz.MN - cid.x * 64) 64 : ℕ) : ℤ)) * 4 := by
          have hw : Width.w32.bytes = 4 := rfl
          rw [hw] at hmem
          exact Int.emod_eq_of_lt hmem.1 (by omega)
        have hpZ_eq : ((((paramInt L 8 .w64 + (((cid.y : ℤ) * 32 +
            (((tid.val + 512 * s_idx) / min (sz₀.MN - cid.x * 64) 64 : ℕ) : ℤ)) *
            (((sz₀.MN + 3) / 4 * 4 : ℕ) : ℤ) +
            ((cid.x * 64 + (tid.val + 512 * s_idx) % min (sz₀.MN - cid.x * 64) 64 : ℕ) : ℤ)) * 4) % 2 ^ 64).toNat) : ℤ) =
            paramInt L 8 .w64 + (((cid.y : ℤ) * 32 +
            (((tid.val + 512 * s_idx) / min (sz.MN - cid.x * 64) 64 : ℕ) : ℤ)) *
            (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) +
            ((cid.x * 64 + (tid.val + 512 * s_idx) % min (sz.MN - cid.x * 64) 64 : ℕ) : ℤ)) * 4 := by
          rw [heq, hmod, Int.toNat_of_nonneg hmem.1]
        rwa [hpZ_eq])
      hm8
      ⟨2 ^ 64 + 16,
        fun b w haw => by
          have hvim₀ := (hpre_all sz₀ s₀ i₀ hpre₀).1
          rcases haw with ⟨rfl, hoc⟩
          have hm := outputCell_inMem hvim₀ (hoc sz₀ s₀ i₀ hpre₀)
          have hw : Width.w32.bytes = 4 := rfl
          rw [hw] at hm
          have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
          left; exact Nat.le_trans hm2 (Nat.le_add_right _ _),
        fun b w d haw _ _ _ => by
          have hvim₀ := (hpre_all sz₀ s₀ i₀ hpre₀).1
          rcases haw with ⟨rfl, hoc⟩
          have hm := outputCell_inMem hvim₀ (hoc sz₀ s₀ i₀ hpre₀)
          have hw : Width.w32.bytes = 4 := rfl
          rw [hw] at hm
          have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
          exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hm2 (Nat.lt_add_of_pos_right (by decide)))⟩
      hsteps
  refine ⟨?_, hmain.2⟩
  intro a ha
  have hfar : ∀ b w, AllowedWrite L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
    intro b w haw
    rcases haw with ⟨rfl, hoc⟩
    have h1 := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (Or.inl (hoc sz₀ s₀ i₀ hpre₀))
    have hw : Width.w32.bytes = 4 := rfl
    rw [hw] at h1 ⊢
    rcases h1 with h1 | h1
    · right; exact_mod_cast h1
    · left; exact_mod_cast h1
  exact hmain.1 a hfar (hnp a)

#print axioms sgrid_frame_and_footprint

end ConcreteProof

end DeepGEMM.transpose_fp32.sm100_ef090e4942.Concrete
