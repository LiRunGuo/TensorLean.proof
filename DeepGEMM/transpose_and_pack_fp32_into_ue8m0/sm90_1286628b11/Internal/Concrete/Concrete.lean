import Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout.transpose_and_pack_fp32_into_ue8m0.sm90.transpose_and_pack_fp32_into_ue8m0
import Reconstruct.StmtElab
import Reconstruct.FootprintCertT
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for DeepGEMM `transpose_and_pack_fp32_into_ue8m0` (`1286628b11`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled PTX
of `deep_gemm::transpose_and_pack_fp32_into_ue8m0<512, 48, 32, 128, 1, false>` (`sm90`) directly to:
1. Packed-output global memory frame: every address `a` disjoint from all `PackedOutputCell`
   32-bit cells (`cellsRead` of `layout.outputs`) retains `M₀.rd a` in every multi-CTA
   `SGridStep*` reachable state `g`;
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`,
   where `AllowedWrite L M₀ b w` asserts `w = .w32` and `(b, .w32)` is a `PackedOutputCell`.

Note on `MemSpec.frameOf`: in `smxx_layout.lean`, `transpose_and_pack_fp32_into_ue8m0_spec` declares
its sole output view as a packed expression (`var := 2 ^ (out[(g * ((SF_K + 3) / 4) + k / 4) * ((mn + 3) / 4 * 4) + m] / 256 ^ (k % 4) % 256 - 127)`)
with `f_layout = none`, `buffer = none`, `allocated = none`. Because `MemSpec.frameOf` currently
only exempts `OutputCell` (`f_layout = some _`) and `OutputBufferCell` (`buffer`/`allocated`),
we state the faithful packed-output frame over `PackedOutputCell` (`cellsRead` of `view.expr e`),
matching `CellsReadInMemory` in `memSpec.pre`, unconditionally under `CudaLaunchFits memSpec L`
with zero extra assumptions.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 400000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.FootprintCert
open PtxSem.Symbolic.Reconstruct.FootprintCertT
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.SummaryTactic
open _ZN9deep_gemm34transpose_and_pack_fp32_into_ue8m0ILj512ELj48ELj32ELj128ELj1ELb0EEEvPfPjjPKjj
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout
  (transpose_and_pack_fp32_into_ue8m0_spec transpose_and_pack_fp32_into_ue8m0_In
   transpose_and_pack_fp32_into_ue8m0_Out)

namespace DeepGEMM.transpose_and_pack_fp32_into_ue8m0.«1286628b11».Concrete

/-! ## 1. Compiled PTX & Kernel-Checked `fpExecStmtT` -/

def ptx : String :=
  include_str "../../kernel.ptx"

def body : Stmt :=
  stmt_of% ptx "_ZN9deep_gemm34transpose_and_pack_fp32_into_ue8m0ILj512ELj48ELj32ELj128ELj1ELb0EEEvPfPjjPKjj"

private def tTid16 : SymTerm := .app1 (.cvt false .w32 false .w16 .w16) (.var (.sreg .tidX))
private def tQ16 : SymTerm :=
  .app1 (.cvt false .w32 false .w16 .w16)
    (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.mulWide ⟨.u, .w16⟩) tTid16 (.const 43691)) (.const 21))
private def tR32 : SymTerm :=
  .app1 (.cvt false .w16 false .w32 .w32)
    (.app2 (.ibin .sub ⟨.s, .w16⟩) tTid16 (.app2 (.ibin .mulLo ⟨.s, .w16⟩) tQ16 (.const 48)))
private def tM32 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩)
    (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 48))
    tR32
private def tAlign4 : SymTerm :=
  .app2 (.ibin .and ⟨.b, .w64⟩)
    (.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app1 (.cvt false .w32 false .w64 .w64) (.var (.param 16 .w32)))
      (.const 3))
    (.const 8589934588)

private def gM0 : SymTerm := .app1 .pnot (.app2 (.setp .ge ⟨.u, .w32⟩) tM32 (.var (.param 16 .w32)))
private def gTid0 : SymTerm := .app1 .pnot (.app2 (.setp .gt ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 383))

private def wAddr0 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.var (.param 8 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩)
            (.app2 (.mulWide ⟨.u, .w32⟩) (.var (.sreg .ctaidY)) (.const 8))
            (.app1 (.cvt false .w16 false .w64 .w64) tQ16))
          tAlign4)
        (.app1 (.cvt false .w32 false .w64 .w64) tM32))
      (.const 2))

private def gDead : SymTerm :=
  .app1 .pnot (.app2 (.setp .gt ⟨.u, .w32⟩)
    (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 512))
    (.const 383))

private def matchOp0 (op : SymTmaOp) : Bool :=
  match op with
  | .memStore _ [g1, g2] addr .w32 1 =>
    symTermEq g1 gM0 && symTermEq g2 gTid0 && symTermEq addr wAddr0
  | _ => false

private def matchOp1 (op : SymTmaOp) : Bool :=
  match op with
  | .memStore _ [_, g2, _] _ .w32 1 => symTermEq g2 gDead
  | _ => false

private def checkFp : Option FpExecOutT → Bool
  | some out =>
    out.loops.isEmpty &&
    match out.ops with
    | [op0, op1] => matchOp0 op0 && matchOp1 op1
    | _ => false
  | none => false

set_option maxHeartbeats 4000000 in
private theorem checkFp_eq :
    checkFp (fpExecStmtT (stmtAsyncDsts body) [] [] .empty [] body) = true := by rfl

private theorem fpExec_spec :
    ∃ out : FpExecOutT,
      fpExecStmtT (stmtAsyncDsts body) [] [] .empty [] body = some out ∧
      out.loops = [] ∧
      ∀ op ∈ out.ops,
        (∃ site, op = .memStore site [gM0, gTid0] wAddr0 .w32 1) ∨
        (∃ site g1 g3 addr, op = .memStore site [g1, gDead, g3] addr .w32 1) := by
  have hc := checkFp_eq
  cases h : fpExecStmtT (stmtAsyncDsts body) [] [] .empty [] body with
  | none => simp [h, checkFp] at hc
  | some out =>
    simp only [h, checkFp, Bool.and_eq_true, List.isEmpty_iff] at hc
    obtain ⟨hloops, hops⟩ := hc
    cases ho : out.ops with
    | nil => simp [ho] at hops
    | cons op0 rest0 =>
      cases rest0 with
      | nil => simp [ho] at hops
      | cons op1 rest1 =>
        cases rest1 with
        | cons _ _ => simp [ho] at hops
        | nil =>
          rw [ho] at hops
          simp only [Bool.and_eq_true] at hops
          obtain ⟨hm0, hm1⟩ := hops
          refine ⟨out, rfl, hloops, fun op' hop' => ?_⟩
          rw [ho] at hop'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hop'
          rcases hop' with rfl | rfl
          · left
            cases op' with
            | load _ _ _ _ _ | store _ _ _ _ _ => simp [matchOp0] at hm0
            | memStore site pc addr w cnt =>
              cases pc with
              | nil => simp [matchOp0] at hm0
              | cons g1 r1 =>
                cases r1 with
                | nil => simp [matchOp0] at hm0
                | cons g2 r2 =>
                  cases r2 with
                  | cons _ _ => simp [matchOp0] at hm0
                  | nil =>
                    cases w <;> simp [matchOp0] at hm0
                    by_cases hc1 : cnt = 1
                    · subst hc1
                      simp only [matchOp0, Bool.and_eq_true] at hm0
                      exact ⟨site, by
                        rw [(symTermEq_iff _ _).mp hm0.1.1, (symTermEq_iff _ _).mp hm0.1.2,
                            (symTermEq_iff _ _).mp hm0.2]⟩
                    · exfalso; split at hm0 <;> simp_all
          · right
            cases op' with
            | load _ _ _ _ _ | store _ _ _ _ _ => simp [matchOp1] at hm1
            | memStore site pc addr w cnt =>
              cases pc with
              | nil => simp [matchOp1] at hm1
              | cons g1 r1 =>
                cases r1 with
                | nil => simp [matchOp1] at hm1
                | cons g2 r2 =>
                  cases r2 with
                  | nil => simp [matchOp1] at hm1
                  | cons g3 r3 =>
                    cases r3 with
                    | cons _ _ => simp [matchOp1] at hm1
                    | nil =>
                      cases w <;> simp [matchOp1] at hm1
                      by_cases hc1 : cnt = 1
                      · subst hc1
                        simp only [matchOp1] at hm1
                        exact ⟨site, g1, g3, addr, by rw [(symTermEq_iff _ _).mp hm1]⟩
                      · exfalso; split at hm1 <;> simp_all

/-! ## 2. Pure Integer Evaluation & Bitmask Helpers -/

private def isPureInt : SymTerm → Bool
  | .const _ | .var _ => true
  | .unknown => false
  | .app1 f a => !f.isData && isPureInt a
  | .app2 f a b =>
    !f.isData && (match f with | .cutValue _ _ => false | _ => true) && isPureInt a && isPureInt b
  | .app3 f a b c =>
    (match f with | .madLo _ | .madWide _ | .bfe _ | .prmt => true | _ => false) &&
      isPureInt a && isPureInt b && isPureInt c

private theorem isPureInt_gM0 : isPureInt gM0 = true := by decide
private theorem isPureInt_gTid0 : isPureInt gTid0 = true := by decide
private theorem isPureInt_wAddr0 : isPureInt wAddr0 = true := by decide
private theorem isPureInt_gDead : isPureInt gDead = true := by decide

private theorem nat_and_align4_33 (x : ℕ) (hx : x < 2 ^ 33) :
    (x &&& 8589934588) = (x / 4) * 4 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  have hmul : (x / 4) * 4 = (x / 4) <<< 2 := by rw [Nat.shiftLeft_eq]
  rw [hmul, Nat.testBit_shiftLeft]
  by_cases hk2 : k < 2
  · have hge : ¬ (2 ≤ k) := by omega
    have hmask : (8589934588 : ℕ).testBit k = false := by
      rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;> decide
    simp [hge, hmask]
  · by_cases hk33 : k < 33
    · have hge : 2 ≤ k := by omega
      have hmask : (8589934588 : ℕ).testBit k = true := by
        have h : ∀ i : Fin 33, 2 ≤ i.val → (8589934588 : ℕ).testBit i.val = true := by decide
        exact h ⟨k, hk33⟩ hge
      simp only [hmask, Bool.and_true, hge, decide_true, Bool.true_and]
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, show 4 * 2 ^ (k - 2) = 2 ^ k from by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add]; congr 1; omega]
    · have hx0 : x.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      have hd0 : (x / 4).testBit (k - 2) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (show x / 4 < 2 ^ 31 by omega)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      simp [hx0, hd0]

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

private theorem evalVal_eq_map_int_eval {env : Var → Option ℤ} {M₀ : Mem 𝕜} :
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
    have hcut : ∀ s w, f ≠ .cutValue s w := by intro s w heq; subst heq; cases h.1.1.2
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
    | _ => simp at h

private theorem eval_of_evalInt {env : Var → Option ℤ} {M₀ : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (hp : isPureInt t = true)
    (he : evalInt (fun v => (env v).map .int) M₀ t = some z) :
    t.eval env = some z := by
  have hv : t.evalVal (fun v => (env v).map .int) M₀ = some (.int z) := evalVal_of_evalInt he
  rw [evalVal_eq_map_int_eval hp] at hv
  cases he' : t.eval env with
  | none => rw [he'] at hv; cases hv
  | some z' => rw [he'] at hv; injection hv with hv; injection hv with hv; subst hv; rfl

private theorem evalInt_var {env : Var → Option ℤ} {M₀ : Mem 𝕜} {v : Var} {z : ℤ}
    (h : env v = some z) :
    evalInt (fun u => (env u).map .int) M₀ (.var v) = some z := by
  simp [evalInt, SymTerm.evalVal, h]

private theorem evalInt_cvt_u32_u16 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 16) :
    evalInt env M₀ (.app1 (.cvt false .w32 false .w16 .w16) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    false_and, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hx0 hx1]

private theorem evalInt_cvt_u16_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 16) :
    evalInt env M₀ (.app1 (.cvt false .w16 false .w32 .w32) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    false_and, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 (by omega)]

private theorem evalInt_cvt_u16_u64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 16) :
    evalInt env M₀ (.app1 (.cvt false .w16 false .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    false_and, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 (by omega)]

private theorem evalInt_cvt_u32_u64 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) :
    evalInt env M₀ (.app1 (.cvt false .w32 false .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    false_and, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hx0 (by omega), Int.emod_eq_of_lt hx0 (by omega)]

private theorem evalInt_mulWide_u16_const {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : evalInt env M₀ a = some (x : ℤ)) (hx : x < 2 ^ 16) (c : ℕ) (hc : c < 2 ^ 16) :
    evalInt env M₀ (.app2 (.mulWide ⟨.u, .w16⟩) a (.const (c : ℤ))) = some ((x * c : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read,
    reduceCtorEq, Width.dbl, Width.bits, Option.map_some, Option.some.injEq]
  have hmul : (x : ℤ) * (c : ℤ) = ((x * c : ℕ) : ℤ) := by push_cast; rfl
  rw [hmul]
  have hlt : x * c < 2 ^ 32 := by nlinarith
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_mulWide_u32_const {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 32) (c : ℕ) (hc : c < 2 ^ 32) :
    evalInt env M₀ (.app2 (.mulWide ⟨.u, .w32⟩) a (.const (c : ℤ))) = some (x * (c : ℤ)) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read,
    reduceCtorEq, Width.dbl, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt (mul_nonneg hx0 (Int.natCast_nonneg c)) (by nlinarith)

private theorem evalInt_shr_u32_ex {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (k : ℕ) (hk : k ≤ 32) {a : SymTerm} {n : ℕ}
    (ha : evalInt env M₀ a = some (n : ℤ)) (hn : n < 2 ^ 32) :
    evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) a (.const (k : ℤ))) = some ((n / 2 ^ k : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_shr, Fn2.eval, ITy.read, reduceCtorEq, Width.bits, ↓reduceIte,
    Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some, Option.some.injEq]
  have hdiv : ((n : ℤ) / (2 ^ k : ℤ)) = ((n / 2 ^ k : ℕ) : ℤ) := by exact_mod_cast (Int.natCast_ediv n (2 ^ k)).symm
  rw [hdiv]
  have hle : n / 2 ^ k ≤ n := Nat.div_le_self n (2 ^ k)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

private theorem evalInt_mulLo16_ex {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x c : ℕ}
    (ha : evalInt env M₀ a = some (x : ℤ)) (hhi : x * c < 2 ^ 15) :
    evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w16⟩) a (.const (c : ℤ))) = some ((x * c : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Option.some.injEq]
  have hmod : ∀ u : ℤ, toSigned .w16 u % 2 ^ 16 = u % 2 ^ 16 := by
    intro u; dsimp [toSigned, Width.bits]; split_ifs <;> omega
  show (toSigned .w16 (x : ℤ) * toSigned .w16 (c : ℤ)) % 2 ^ 16 = ((x * c : ℕ) : ℤ)
  rw [Int.mul_emod, hmod _, hmod _, ← Int.mul_emod]
  have hmul : (x : ℤ) * (c : ℤ) = ((x * c : ℕ) : ℤ) := by push_cast; rfl
  rw [hmul]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

private theorem evalInt_sub16_ex {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : evalInt env M₀ a = some (x : ℤ)) (hb : evalInt env M₀ b = some (y : ℤ))
    (hle : y ≤ x) (hhi : x - y < 2 ^ 15) :
    evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w16⟩) a b) = some ((x - y : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Option.some.injEq]
  have hmod : ∀ u : ℤ, toSigned .w16 u % 2 ^ 16 = u % 2 ^ 16 := by
    intro u; dsimp [toSigned, Width.bits]; split_ifs <;> omega
  show (toSigned .w16 (x : ℤ) - toSigned .w16 (y : ℤ)) % 2 ^ 16 = ((x - y : ℕ) : ℤ)
  rw [Int.sub_emod, hmod _, hmod _, ← Int.sub_emod]
  have hsub : (x : ℤ) - (y : ℤ) = ((x - y : ℕ) : ℤ) := by omega
  rw [hsub]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

private theorem evalInt_mulLo32_u_ex {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x c : ℕ}
    (ha : evalInt env M₀ a = some (x : ℤ)) (hhi : x * c < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) a (.const (c : ℤ))) = some ((x * c : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Option.map_some, Option.some.injEq]
  have hmod : ∀ u : ℤ, toSigned .w32 u % 2 ^ 32 = u % 2 ^ 32 := by
    intro u; dsimp [toSigned, Width.bits]; split_ifs <;> omega
  show (toSigned .w32 (x : ℤ) * toSigned .w32 (c : ℤ)) % 2 ^ 32 = ((x * c : ℕ) : ℤ)
  rw [Int.mul_emod, hmod _, hmod _, ← Int.mul_emod]
  have hmul : (x : ℤ) * (c : ℤ) = ((x * c : ℕ) : ℤ) := by push_cast; rfl
  rw [hmul]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

private theorem evalInt_add32_u_ex {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : evalInt env M₀ a = some (x : ℤ)) (hb : evalInt env M₀ b = some (y : ℤ))
    (hhi : x + y < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) a b) = some ((x + y : ℕ) : ℤ) := by
  rw [evalInt_add32 ha hb]
  congr 1; push_cast; exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem evalInt_mulLo64_mod {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y) :
    evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) a b) = some ((x * y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Option.map_some, Option.some.injEq]
  have hmod : ∀ u : ℤ, toSigned .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
    intro u; dsimp [toSigned, Width.bits]; split_ifs <;> omega
  show (toSigned .w64 x * toSigned .w64 y) % 2 ^ 64 = (x * y) % 2 ^ 64
  rw [Int.mul_emod, hmod x, hmod y, ← Int.mul_emod]

private theorem evalInt_add64_mod {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y) :
    evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) a b) = some ((x + y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Option.map_some, Option.some.injEq]
  have hmod : ∀ u : ℤ, toSigned .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
    intro u; dsimp [toSigned, Width.bits]; split_ifs <;> omega
  show (toSigned .w64 x + toSigned .w64 y) % 2 ^ 64 = (x + y) % 2 ^ 64
  rw [Int.add_emod, hmod x, hmod y, ← Int.add_emod]

private theorem evalInt_shl64_mod {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℤ} {k : ℕ}
    (ha : evalInt env M₀ a = some x) (hk : k < 64) :
    evalInt env M₀ (.app2 (.shl ⟨.b, .w64⟩) a (.const (k : ℤ))) = some ((x * 2 ^ k) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.toNat_natCast, Nat.min_eq_left (by omega)]

private theorem evalInt_and_b64_small {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm}
    {n : ℕ} (ha : evalInt env M₀ a = some (n : ℤ)) (hn : n < 2 ^ 63) (mask : ℕ) (hmask : mask < 2 ^ 64) :
    evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w64⟩) a (.const (mask : ℤ))) = some ((n &&& mask : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, bitsOf, reduceCtorEq, Width.bits, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  have hn_mod : ((n : ℤ) % 2 ^ 64).toNat = n := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg n) (by omega), Int.toNat_natCast]
  have hm_mod : ((mask : ℤ) % 2 ^ 64).toNat = mask := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg mask) (by omega), Int.toNat_natCast]
  rw [hn_mod, hm_mod]
  have hle : n &&& mask ≤ n := Nat.and_le_left
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

private theorem evalInt_pnot_ge_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : evalInt env M₀ a = some (x : ℤ)) (hb : evalInt env M₀ b = some (y : ℤ))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    evalInt env M₀ (.app1 .pnot (.app2 (.setp .ge ⟨.u, .w32⟩) a b)) = some (if x < y then 1 else 0) := by
  have hge : evalInt env M₀ (.app2 (.setp .ge ⟨.u, .w32⟩) a b) = some (if y ≤ x then 1 else 0) := by
    rw [evalInt, SymTerm.evalVal]
    simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
      fn2_evalVal_setp, Fn2.eval, Cmp.eval, ITy.read, reduceCtorEq, ↓reduceIte,
      Width.bits, Option.map_some, Option.some.injEq]
    by_cases h : y ≤ x
    · have h' : (x : ℤ) ≥ (y : ℤ) := by omega
      simp [h, h']
    · have h' : ¬ ((x : ℤ) ≥ (y : ℤ)) := by omega
      simp [h, h']
  rw [evalInt_pnot hge]
  congr 1; by_cases h : x < y <;> simp [h, show y ≤ x ↔ ¬ x < y by omega]

private theorem evalInt_pnot_gt_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x c : ℕ}
    (ha : evalInt env M₀ a = some (x : ℤ)) (hx : x < 2 ^ 32) (hc : c < 2 ^ 32) :
    evalInt env M₀ (.app1 .pnot (.app2 (.setp .gt ⟨.u, .w32⟩) a (.const (c : ℤ)))) =
      some (if x ≤ c then 1 else 0) := by
  have hgt : evalInt env M₀ (.app2 (.setp .gt ⟨.u, .w32⟩) a (.const (c : ℤ))) =
      some (if c < x then 1 else 0) := by
    rw [evalInt, SymTerm.evalVal]
    simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
      fn2_evalVal_setp, Fn2.eval, Cmp.eval, ITy.read, reduceCtorEq, ↓reduceIte,
      Width.bits, Option.map_some, Option.some.injEq]
    by_cases h : c < x
    · have h' : (x : ℤ) > (c : ℤ) := by omega
      simp [h, h']
    · have h' : ¬ ((x : ℤ) > (c : ℤ)) := by omega
      simp [h, h']
  rw [evalInt_pnot hgt]
  congr 1; by_cases h : x ≤ c <;> simp [h, show c < x ↔ ¬ x ≤ c by omega]

private theorem emod_add_l (a b n : ℤ) : (a % n + b) % n = (a + b) % n := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
private theorem emod_add_r (a b n : ℤ) : (a + b % n) % n = (a + b) % n := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
private theorem emod_mul_l (a b n : ℤ) : (a % n * b) % n = (a * b) % n := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

/-! ## 3. Precondition Extraction & `PackedOutputCell` -/

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) where
  hntid_eq   : L.ntid = some ⟨512, 1, 1⟩
  hgx_eq     : L.nctaid.x = (sz.MN + 47) / 48
  hgy_eq     : L.nctaid.y = sz.G
  hgz_eq     : L.nctaid.z = 1
  hmn_eq     : paramInt L 16 .w32 = (sz.MN : ℤ)
  hsfk_eq    : sz.SFK = 32
  hmn_lt     : sz.MN < 2 ^ 31
  hny_lt     : L.nctaid.y < 2 ^ 32
  hout_0     : 0 ≤ paramInt L 8 .w64
  hout_lt    : paramInt L 8 .w64 < 2 ^ 64
  hload_out  : L.param.load 8 .w64 = some (.int (paramInt L 8 .w64))
  hload_mn   : L.param.load 16 .w32 = some (.int (paramInt L 16 .w32))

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
  have hp0 := cuda_param_facts hC "sf" (params[0]'(by decide)) 0 (.pointer (.float .fp32)) .w64
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  have hp8 := cuda_param_facts hC "out" (params[1]'(by decide)) 0 (.pointer (.int .w32 false)) .w64
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  have hp16 := cuda_param_facts hC "mn" (params[2]'(by decide)) 0 (.int .w32 false) .w32
    rfl (List.getElem_mem _) rfl (fun _ h => nomatch h)
  have hint_sf : MemRead.intAt? L.param 0 .w64 = some (paramInt L 0 .w64) := hp0.2.1
  have hint_mn : MemRead.intAt? L.param 16 .w32 = some (paramInt L 16 .w32) := hp16.2.1
  have hitems := hpre.2
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, transpose_and_pack_fp32_into_ue8m0_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hitems
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hitems
  obtain ⟨_, hmn_item, hsfk_item, hbounds, hgrid_item, _⟩ := hitems
  have hmn_eq : paramInt L 16 .w32 = (sz.MN : ℤ) := by
    have := hmn_item ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_mn] at this
    exact this
  have hsfk_eq : sz.SFK = 32 := by
    have := hsfk_item ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at this
    omega
  have hmn_lt : sz.MN < 2 ^ 31 := by
    have := hbounds ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_sf, hint_mn] at this
    rw [hmn_eq] at this; omega
  have hgrid : L.nctaid.x = (sz.MN + 47) / 48 ∧ L.nctaid.y = sz.G ∧ L.nctaid.z = 1 := by
    have h0 := hgrid_item ⟨⟨0, by decide⟩, ()⟩
    have h1 := hgrid_item ⟨⟨1, by decide⟩, ()⟩
    have h2 := hgrid_item ⟨⟨2, by decide⟩, ()⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint_mn] at h0 h1 h2
    rw [hmn_eq] at h0
    have hnn : (0 : ℤ) ≤ (sz.MN : ℤ) + 48 - 1 := by omega
    rw [Int.tdiv_eq_ediv_of_nonneg hnn] at h0
    have h159 : Int.tdiv 159 128 = 1 := rfl
    rw [h159, mul_one] at h0
    omega
  have hny_lt : L.nctaid.y < 2 ^ 32 := by have := hC.2.2.1; omega
  exact {
    hntid_eq := hC.1
    hgx_eq := hgrid.1
    hgy_eq := hgrid.2.1
    hgz_eq := hgrid.2.2
    hmn_eq := hmn_eq
    hsfk_eq := hsfk_eq
    hmn_lt := hmn_lt
    hny_lt := hny_lt
    hout_0 := hp8.2.2.1
    hout_lt := hp8.2.2.2
    hload_out := hp8.1
    hload_mn := hp16.1
  }

/-- A packed output cell of `spec`: a cell `(p, w)` in `cellsRead` of an output view's expression
`view.expr e`. For packed `ue8m0` outputs (`f_layout = none`, `buffer = none`, `allocated = none`),
this is the exact set of 32-bit `out[...]` words backing `layout.outputs`. -/
def PackedOutputCell {State In Out : Type} (spec : KernelSpec In Out State) (params : List Param)
    (binding : Binding) (L : Launch 𝕜) (M₀ : Mem 𝕜) (p : ℤ) (w : Width) : Prop :=
  ∃ layout, spec.Layout = some layout ∧ ∃ view ∈ layout.outputs,
    ∃ (e : view.shape.Index), (p, w) ∈ cellsRead binding params L M₀ (view.expr e)

private theorem packedOutputCell_out {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (g m pk : ℕ) (hg : g < sz.G) (hm : m < sz.MN) (hpk : pk < 8) :
    PackedOutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 8 .w64 +
        (((g : ℤ) * 8 + (pk : ℤ)) * (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) + (m : ℤ)) * 4) .w32 := by
  have hint_out : MemRead.intAt? L.param 8 .w64 = some (paramInt L 8 .w64) := by simp [MemRead.intAt?, F.hload_out]
  have hint_mn  : MemRead.intAt? L.param 16 .w32 = some (paramInt L 16 .w32) := by simp [MemRead.intAt?, F.hload_mn]
  have hk_lt : 4 * pk < sz.SFK := by rw [F.hsfk_eq]; omega
  refine ⟨_, rfl, _, List.Mem.head _, ⟨⟨g, hg⟩, ⟨m, hm⟩, ⟨4 * pk, hk_lt⟩, ()⟩, ?_⟩
  dsimp only [MemSpec.of, memSpec, transpose_and_pack_fp32_into_ue8m0_spec,
    Spec.TensorLayout.expr, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
  have hdiv_pk : ((4 * pk : ℕ) : ℤ).tdiv 4 = (pk : ℤ) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by positivity)]; omega
  have hdiv_mn : ((sz.MN : ℤ) + 3).tdiv 4 * 4 = (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  have hdiv_35 : Int.tdiv 35 4 = 8 := rfl
  simp only [Option.map_none, cast_eq]
  lowered_simp [cellsRead, ↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hint_out, hint_mn, F.hmn_eq, hdiv_pk, hdiv_mn, hdiv_35]
  simp

private theorem packedOutputCell_inMem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hcrim : CellsReadInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    {a : ℤ} {w : Width}
    (hpoc : PackedOutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ a w) :
    0 ≤ a ∧ a + (w.bytes : ℤ) ≤ 2 ^ 64 := by
  rcases hpoc with ⟨layout, hlay, view, hv, e, hmem⟩
  exact (hcrim layout hlay).2 view hv e (a, w) hmem

/-- Allowed global write: every global store writes 32-bit `PackedOutputCell`s of `out`. -/
def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  w = .w32 ∧
    ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      PackedOutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (b : ℤ) .w32

/-! ## 4. Exact Symbolic Evaluation of Guards and Store Address -/

private theorem eval_ops {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (cid : Dim3) (t : ℕ)
    (hcx_lt : cid.x < L.nctaid.x) (hcy_lt : cid.y < L.nctaid.y) (ht : t < 512)
    (env : Var → Option ℤ)
    (htx : env (.sreg .tidX) = some (t : ℤ))
    (hcx : env (.sreg .ctaidX) = some (cid.x : ℤ))
    (hcy : env (.sreg .ctaidY) = some (cid.y : ℤ))
    (hp8  : env (.param 8 .w64)  = some (paramInt L 8 .w64))
    (hp16 : env (.param 16 .w32) = some (paramInt L 16 .w32)) :
    let q := t / 48
    let m := cid.x * 48 + t % 48
    gDead.eval env = some 0 ∧
    (gTid0.eval env ≠ some 0 → t < 384) ∧
    (gTid0.eval env ≠ some 0 → gM0.eval env ≠ some 0 → m < sz.MN) ∧
    (gTid0.eval env ≠ some 0 →
      wAddr0.eval env = some ((paramInt L 8 .w64 +
        (((cid.y : ℤ) * 8 + (q : ℤ)) * (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) + (m : ℤ)) * 4) % 2 ^ 64)) := by
  let venv : Var → Option (Val 𝕜) := fun v => (env v).map .int
  have htx_e  := evalInt_var (M₀ := M₀) htx
  have hcx_e  := evalInt_var (M₀ := M₀) hcx
  have hcy_e  := evalInt_var (M₀ := M₀) hcy
  have hp8_e  := evalInt_var (M₀ := M₀) hp8
  have hp16_e : evalInt venv M₀ (.var (.param 16 .w32)) = some (sz.MN : ℤ) := by
    rw [← F.hmn_eq]; exact evalInt_var hp16
  have hdead_add : evalInt venv M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 512)) =
      some ((t + 512 : ℕ) : ℤ) :=
    evalInt_add32_u_ex htx_e (evalInt_const venv M₀ 512) (by omega)
  have hgDead_ev : gDead.eval env = some 0 := by
    have h := eval_of_evalInt (M₀ := M₀) isPureInt_gDead (evalInt_pnot_gt_u32 hdead_add (by omega) (by decide))
    have hnot : ¬ (t + 512 ≤ 383) := by omega
    simpa [hnot] using h
  have hgTid0_ev : gTid0.eval env = some (if t ≤ 383 then 1 else 0) :=
    eval_of_evalInt (M₀ := M₀) isPureInt_gTid0 (evalInt_pnot_gt_u32 htx_e (by omega) (by decide))
  have hgTid0_imp : gTid0.eval env ≠ some 0 → t < 384 := by
    intro hne; rw [hgTid0_ev] at hne
    have hle : t ≤ 383 := by split_ifs at hne with h; exact h; exact absurd rfl hne
    omega
  have hcx48_lt : cid.x * 48 < sz.MN := by have := F.hgx_eq; omega
  have hq_r : ∀ (ht384 : t < 384),
      evalInt venv M₀ tQ16 = some ((t / 48 : ℕ) : ℤ) ∧
      evalInt venv M₀ tR32 = some ((t % 48 : ℕ) : ℤ) ∧
      evalInt venv M₀ tM32 = some ((cid.x * 48 + t % 48 : ℕ) : ℤ) := by
    intro ht384
    have ht16 : evalInt venv M₀ tTid16 = some (t : ℤ) :=
      evalInt_cvt_u32_u16 htx_e (Int.natCast_nonneg _) (by omega)
    have hmw16 := evalInt_mulWide_u16_const ht16 (by omega) 43691 (by decide)
    have hshr := evalInt_shr_u32_ex 21 (by decide) hmw16 (by omega)
    have hmagic : t * 43691 / 2 ^ 21 = t / 48 := by
      have : ∀ k : Fin 384, k.val * 43691 / 2 ^ 21 = k.val / 48 := by decide
      exact this ⟨t, ht384⟩
    rw [hmagic] at hshr
    have hq16 : evalInt venv M₀ tQ16 = some ((t / 48 : ℕ) : ℤ) :=
      evalInt_cvt_u32_u16 hshr (Int.natCast_nonneg _) (by omega)
    have hq48 := evalInt_mulLo16_ex hq16 (c := 48) (by omega)
    have hsub := evalInt_sub16_ex ht16 hq48 (by omega) (by omega)
    have hrem : t - t / 48 * 48 = t % 48 := by omega
    rw [hrem] at hsub
    have hr32 : evalInt venv M₀ tR32 = some ((t % 48 : ℕ) : ℤ) :=
      evalInt_cvt_u16_u32 hsub (Int.natCast_nonneg _) (by omega)
    have hcx48 := evalInt_mulLo32_u_ex hcx_e (c := 48) (by have := F.hmn_lt; omega)
    have hm32 : evalInt venv M₀ tM32 = some ((cid.x * 48 + t % 48 : ℕ) : ℤ) :=
      evalInt_add32_u_ex hcx48 hr32 (by have := F.hmn_lt; omega)
    exact ⟨hq16, hr32, hm32⟩
  refine ⟨hgDead_ev, hgTid0_imp, ?_, ?_⟩
  · intro htG hmG
    have ht384 := hgTid0_imp htG
    obtain ⟨_, _, hm32⟩ := hq_r ht384
    have hgm := eval_of_evalInt (M₀ := M₀) isPureInt_gM0
      (evalInt_pnot_ge_u32 hm32 hp16_e (by have := F.hmn_lt; omega) (by have := F.hmn_lt; omega))
    rw [hgm] at hmG
    split_ifs at hmG with h
    · exact h
    · exact absurd rfl hmG
  · intro htG
    have ht384 := hgTid0_imp htG
    obtain ⟨hq16, _, hm32⟩ := hq_r ht384
    have hcy8 := evalInt_mulWide_u32_const hcy_e (Int.natCast_nonneg _) (by have := F.hny_lt; omega) 8 (by decide)
    have hq64 := evalInt_cvt_u16_u64 hq16 (Int.natCast_nonneg _) (by omega)
    have hrow := evalInt_add64_mod hcy8 hq64
    have hmn64 := evalInt_cvt_u32_u64 hp16_e (Int.natCast_nonneg _) (by have := F.hmn_lt; omega)
    have hmn3 : evalInt venv M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app1 (.cvt false .w32 false .w64 .w64) (.var (.param 16 .w32))) (.const 3)) =
        some ((sz.MN + 3 : ℕ) : ℤ) := by
      have h := evalInt_add64_mod hmn64 (evalInt_const venv M₀ 3)
      rw [Int.emod_eq_of_lt (by omega) (by have := F.hmn_lt; omega)] at h
      refine h.trans ?_; congr 1
    have halign4 : evalInt venv M₀ tAlign4 = some (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) := by
      unfold tAlign4
      have h := evalInt_and_b64_small hmn3 (by have := F.hmn_lt; omega) 8589934588 (by decide)
      rw [nat_and_align4_33 (sz.MN + 3) (by have := F.hmn_lt; omega)] at h
      exact h
    have hmul := evalInt_mulLo64_mod hrow halign4
    rw [emod_mul_l] at hmul
    have hm64 := evalInt_cvt_u32_u64 hm32 (Int.natCast_nonneg _) (by have := F.hmn_lt; omega)
    have hsum := evalInt_add64_mod hmul hm64
    rw [emod_add_l] at hsum
    have hsh2 := evalInt_shl64_mod hsum (k := 2) (by decide)
    rw [emod_mul_l] at hsh2
    have htot := evalInt_add64_mod hp8_e hsh2
    rw [emod_add_r] at htot
    rw [eval_of_evalInt (M₀ := M₀) isPureInt_wAddr0 htot]
    congr 1

/-! ## 5. Top-Level Concrete Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

/-- **Main Concrete Theorem** for DeepGEMM `transpose_and_pack_fp32_into_ue8m0` (`1286628b11`, `sm90`):
For ANY launch `L` satisfying `CudaLaunchFits memSpec L`, any initial global memory `M₀` with
`M₀.CellsLe8` and no `.pair` cell strictly straddling a non-output address, EVERY multi-CTA
`SGridStep*` reachable state `g` from `SGridConfig.init body L regs M₀` satisfies:
1. Packed-output global memory frame: every address `a` disjoint from all `PackedOutputCell`s
   retains `M₀.rd a`;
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
      CellsReadInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (∀ a : Addr,
      (∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
        ∀ p w, PackedOutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ p w →
          (a : ℤ) + 8 ≤ p ∨ p + w.bytes ≤ a) →
      (CellFnMem.of g.global).cell a = M₀.rd a) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op) := by
  obtain ⟨out, hfp, hloops_eq, hops_mem⟩ := fpExec_spec
  obtain ⟨sz₀, s₀, i₀, hpre₀⟩ := hpre_ex
  have F₀ := extract_pre_facts hC hpre₀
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
    sgrid_footprint_of_fpExecT_noPairStraddle (𝕜 := 𝕜) (L := L) (body := body) (regs := regs) (M₀ := M₀)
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
          intro off w hld hlo hhi; dsimp only [env]; rw [hld]; simp [hlo, hhi]
        have hp8_e  := hp_env 8 .w64 F₀.hload_out F₀.hout_0 F₀.hout_lt
        have hp16_e := hp_env 16 .w32 F₀.hload_mn (by rw [F₀.hmn_eq]; omega)
          (by rw [F₀.hmn_eq]; simp [Width.bits]; have := F₀.hmn_lt; omega)
        have hev₀ := eval_ops (M₀ := M₀) F₀ cid tid.val hcx_lt hcy_lt htid_lt env rfl rfl rfl hp8_e hp16_e
        refine ⟨env, hok, (fun _ hp => nomatch hp), ?_, (by rw [hloops_eq]; intro vc hvc; cases hvc)⟩
        intro op hop
        rcases hops_mem op hop with ⟨site, rfl⟩ | ⟨site, g1, g3, addr, rfl⟩
        · intro hpc
          have hmG : gM0.eval env ≠ some 0 := hpc gM0 List.mem_cons_self
          have htG : gTid0.eval env ≠ some 0 := hpc gTid0 (List.mem_cons_of_mem _ List.mem_cons_self)
          have haddr₀ := hev₀.2.2.2 htG
          refine ⟨by decide, _, haddr₀, fun j hj => ?_⟩
          have hj0 : j = 0 := by omega
          subst hj0
          simp only [Nat.zero_mul, Nat.add_zero]
          refine ⟨rfl, fun sz s i hpre => ?_⟩
          have F := extract_pre_facts hC hpre
          have hcrim := hpre_all sz s i hpre
          have hp16_e' := hp_env 16 .w32 F.hload_mn (by rw [F.hmn_eq]; omega)
            (by rw [F.hmn_eq]; simp [Width.bits]; have := F.hmn_lt; omega)
          have hev := eval_ops (M₀ := M₀) F cid tid.val hcx_lt hcy_lt htid_lt env rfl rfl rfl hp8_e hp16_e'
          have ht384 := hev.2.1 htG
          have hm_lt := hev.2.2.1 htG hmG
          have haddr := hev.2.2.2 htG
          have hpoc := packedOutputCell_out (M₀ := M₀) F cid.y (cid.x * 48 + tid.val % 48) (tid.val / 48)
            (F.hgy_eq ▸ hcy_lt) hm_lt (by omega)
          have hmem := packedOutputCell_inMem hcrim hpoc
          have heq := Option.some.inj (haddr₀.symm.trans haddr)
          have hmod : (paramInt L 8 .w64 + (((cid.y : ℤ) * 8 + ((tid.val / 48 : ℕ) : ℤ)) *
              (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) + ((cid.x * 48 + tid.val % 48 : ℕ) : ℤ)) * 4) % 2 ^ 64 =
              paramInt L 8 .w64 + (((cid.y : ℤ) * 8 + ((tid.val / 48 : ℕ) : ℤ)) *
              (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) + ((cid.x * 48 + tid.val % 48 : ℕ) : ℤ)) * 4 := by
            have hw : Width.w32.bytes = 4 := rfl
            rw [hw] at hmem
            exact Int.emod_eq_of_lt hmem.1 (by omega)
          have htarget : (((paramInt L 8 .w64 + (((cid.y : ℤ) * 8 + ((tid.val / 48 : ℕ) : ℤ)) *
              (((sz₀.MN + 3) / 4 * 4 : ℕ) : ℤ) + ((cid.x * 48 + tid.val % 48 : ℕ) : ℤ)) * 4) % 2 ^ 64).toNat : ℤ) =
              paramInt L 8 .w64 + (((cid.y : ℤ) * 8 + ((tid.val / 48 : ℕ) : ℤ)) *
              (((sz.MN + 3) / 4 * 4 : ℕ) : ℤ) + ((cid.x * 48 + tid.val % 48 : ℕ) : ℤ)) * 4 := by
            rw [heq, hmod, Int.toNat_of_nonneg hmem.1]
          rwa [htarget]
        · intro hpc
          exact absurd hev₀.1 (hpc gDead (List.mem_cons_of_mem _ List.mem_cons_self)))
      hm8
      ⟨2 ^ 64 + 16,
        fun b w haw => by
          have hcrim₀ := hpre_all sz₀ s₀ i₀ hpre₀
          rcases haw with ⟨rfl, hpoc⟩
          have hm := packedOutputCell_inMem hcrim₀ (hpoc sz₀ s₀ i₀ hpre₀)
          have hw : Width.w32.bytes = 4 := rfl
          rw [hw] at hm
          have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
          left; exact Nat.le_trans hm2 (Nat.le_add_right _ _),
        fun b w d haw _ _ _ => by
          have hcrim₀ := hpre_all sz₀ s₀ i₀ hpre₀
          rcases haw with ⟨rfl, hpoc⟩
          have hm := packedOutputCell_inMem hcrim₀ (hpoc sz₀ s₀ i₀ hpre₀)
          have hw : Width.w32.bytes = 4 := rfl
          rw [hw] at hm
          have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
          exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hm2 (Nat.lt_add_of_pos_right (by decide)))⟩
      hsteps
  refine ⟨?_, hmain.2⟩
  intro a ha
  have hfar : ∀ b w, AllowedWrite L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
    intro b w haw
    rcases haw with ⟨rfl, hpoc⟩
    have h1 := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (hpoc sz₀ s₀ i₀ hpre₀)
    have hw : Width.w32.bytes = 4 := rfl
    rw [hw] at h1 ⊢
    rcases h1 with h1 | h1
    · right; exact_mod_cast h1
    · left; exact_mod_cast h1
  exact hmain.1 a hfar (hnp a)

#print axioms sgrid_frame_and_footprint

end ConcreteProof

end DeepGEMM.transpose_and_pack_fp32_into_ue8m0.«1286628b11».Concrete
