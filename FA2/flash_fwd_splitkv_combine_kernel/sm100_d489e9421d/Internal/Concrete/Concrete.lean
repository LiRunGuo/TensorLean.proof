import Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_split_hdim128_bf16_sm80.sm100.flash_fwd_split_hdim128_bf16_sm80
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for FA-2 `flash_fwd_splitkv_combine_kernel` (`sm100_d489e9421d`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled `sm100` PTX
of `flash::flash_fwd_splitkv_combine_kernel<kHeadDim=128, kBlockM=64, kBlockN=128, bf16, kNWarps=4, Log_max_splits=1, Is_even_K=true>`
directly to:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)`
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`

on the safe non-varlen domain avoiding upstream Issue #3190 (`softmax_lse` tail OOB write when
`(B * H * Lq) % 4 ≠ 0`) and Issue #3096 (`B * H * Lq < 2^31` signed 32-bit index bound), with
`params.unpadded_lse = 0` and `params.seqlenq_ngroups_swapped = 0`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 400000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.FootprintCert
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.SummaryTactic
open _ZN5flash32flash_fwd_splitkv_combine_kernelI23Flash_fwd_kernel_traitsILi128ELi64ELi128ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi4ES3_EELi4ELi1ELb1EEEvNS_16Flash_fwd_paramsE
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template
  (flash_fwd_splitkv_combine_kernel_spec flash_fwd_splitkv_combine_kernel_In)

namespace FA_2.flash_fwd_splitkv_combine_kernel.sm100_d489e9421d.Concrete

/-! ## 1. Compiled PTX & Kernel-Checked `fpExecStmtA` -/

def ptx : String :=
  include_str "../../kernel.ptx"

def body : Stmt :=
  stmt_of% ptx "_ZN5flash32flash_fwd_splitkv_combine_kernelI23Flash_fwd_kernel_traitsILi128ELi64ELi128ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi4ES3_EELi4ELi1ELb1EEEvNS_16Flash_fwd_paramsE"

private def t464Eq0 : SymTerm :=
  .app2 (.setp .eq ⟨.s, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 464 .w8))) (.const 0)

private def t465Eq0 : SymTerm :=
  .app2 (.setp .eq ⟨.s, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 465 .w8))) (.const 0)

private def fixedAssumes : List (SymTerm × Bool) :=
  [(t464Eq0, true), (t465Eq0, true)]

private def tCx4_64 : SymTerm :=
  .app1 (.cvt false .w32 false .w64 .w64)
    (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 2))

private def tWarp : SymTerm :=
  .app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 5)

private def tLseRow : SymTerm :=
  .app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 1)

private def tIdx32 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩)
    (.app1 (.cvt false .w64 false .w32 .w32) tCx4_64)
    tWarp

private def tHL : SymTerm :=
  .app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 96 .w32)) (.var (.param 180 .w32))

private def tB : SymTerm :=
  .app2 (.ibin .div ⟨.s, .w32⟩) tIdx32 tHL

private def tRemHL : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) tIdx32 (.app2 (.ibin .mulLo ⟨.s, .w32⟩) tB tHL)

private def tH : SymTerm :=
  .app2 (.ibin .div ⟨.s, .w32⟩) tRemHL (.var (.param 180 .w32))

private def tS : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) tIdx32
    (.app3 (.madLo ⟨.s, .w32⟩) (.var (.param 180 .w32)) tH
      (.app2 (.ibin .mulLo ⟨.s, .w32⟩) tB tHL))

private def tCol : SymTerm :=
  .app2 (.ibin .and ⟨.b, .w32⟩)
    (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 2))
    (.const 124)

private def lseGuard : SymTerm :=
  .app1 .pnot
    (.app2 (.setp .ne ⟨.s, .w32⟩)
      (.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 1017))
      (.const 0))

private def lseAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 160 .w64))
    (.app2 (.mulWide ⟨.u, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩)
        (.app1 (.cvt false .w64 false .w32 .w32) tCx4_64)
        tLseRow)
      (.const 4))

private def oGuard : SymTerm :=
  .app1 .pnot
    (.app2 (.setp .ge ⟨.s, .w32⟩) tIdx32
      (.app1 (.cvt false .w64 false .w32 .w32)
        (.app1 (.cvt true .w32 true .w64 .w64)
          (.app2 (.ibin .mulLo ⟨.s, .w32⟩)
            (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 96 .w32)) (.var (.param 180 .w32)))
            (.var (.param 176 .w32))))))

private def oElemOff : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 128 .w64))
          (.app1 (.cvt true .w32 true .w64 .w64) tB))
        (.app1 (.cvt false .w32 false .w64 .w64) tCol))
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 144 .w64))
        (.app1 (.cvt true .w32 true .w64 .w64) tH)))
    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 136 .w64))
      (.app1 (.cvt true .w32 true .w64 .w64) tS))

private def oAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 112 .w64))
    (.app2 (.ibin .add ⟨.s, .w64⟩) oElemOff oElemOff)

private def checkOp (op : SymTmaOp) : Bool :=
  match op with
  | .memStore _ (_ :: g1 :: _) addr .w32 1 =>
    symTermEq g1 lseGuard && symTermEq addr lseAddr
  | .memStore _ (g0 :: _) addr .w32 2 =>
    symTermEq g0 oGuard && symTermEq addr oAddr
  | _ => false

private def checkFp : Bool :=
  match fpExecStmtA (stmtAsyncDsts body) [] fixedAssumes {} [] body with
  | none => false
  | some out => out.loops.isEmpty && out.ops.all checkOp

set_option maxHeartbeats 8000000 in
private theorem checkFp_eq : checkFp = true := rfl

private theorem fpExec_spec :
    ∃ out, fpExecStmtA (stmtAsyncDsts body) [] fixedAssumes {} [] body = some out ∧
      out.loops = [] ∧
      ∀ op ∈ out.ops,
        (∃ site g0 pcRest, op = .memStore site (g0 :: lseGuard :: pcRest) lseAddr .w32 1) ∨
        (∃ site pcRest, op = .memStore site (oGuard :: pcRest) oAddr .w32 2) := by
  have h := checkFp_eq
  unfold checkFp at h
  cases hfp : fpExecStmtA (stmtAsyncDsts body) [] fixedAssumes {} [] body with
  | none => rw [hfp] at h; cases h
  | some out =>
    rw [hfp] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    have hloops : out.loops = [] := by
      cases hl : out.loops with
      | nil => rfl
      | cons _ _ => rw [hl] at h; cases h.1
    refine ⟨out, rfl, hloops, fun op hop => ?_⟩
    have hc := h.2 op hop
    cases op with
    | store _ _ _ _ _ | load _ _ _ _ _ => simp [checkOp] at hc
    | memStore site pc addr w cnt =>
      cases w with
      | w32 =>
        cases cnt with
        | zero => simp [checkOp] at hc
        | succ cnt' =>
          cases cnt' with
          | zero =>
            cases pc with
            | nil => simp [checkOp] at hc
            | cons g0 rest =>
              cases rest with
              | nil => simp [checkOp] at hc
              | cons g1 pcRest =>
                simp only [checkOp, Bool.and_eq_true, symTermEq_iff] at hc
                exact Or.inl ⟨site, g0, pcRest, by rw [hc.1, hc.2]⟩
          | succ cnt'' =>
            cases cnt'' with
            | zero =>
              cases pc with
              | nil => simp [checkOp] at hc
              | cons g0 pcRest =>
                simp only [checkOp, Bool.and_eq_true, symTermEq_iff] at hc
                exact Or.inr ⟨site, pcRest, by rw [hc.1, hc.2]⟩
            | succ _ => simp [checkOp] at hc
      | _ => simp [checkOp] at hc

/-! ## 2. Pure-Integer `SymTerm` Evaluation & Modular Arithmetic Helpers -/

private def isPureInt : SymTerm → Bool
  | .const _ | .var _ => true
  | .app1 f a => !f.isData && isPureInt a
  | .app2 f a b => !f.isData && (match f with | .cutValue _ _ => false | _ => true) && isPureInt a && isPureInt b
  | .app3 f a b c => (match f with | .selp | .madLo _ | .madWide _ | .bfe _ | .prmt => true | _ => false) &&
      isPureInt a && isPureInt b && isPureInt c
  | .unknown => false

private theorem evalVal_eq_map_int_eval {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {env : Var → Option ℤ} {M₀ : Mem 𝕜} :
    ∀ {t : SymTerm}, isPureInt t = true →
      t.evalVal (fun v => (env v).map Val.int) M₀ = (t.eval env).map Val.int
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .unknown, h => by cases h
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
    | selp =>
      simp only [SymTerm.evalVal, SymTerm.eval, iha, ihb, ihc, Option.bind_eq_bind]
      cases ha : a.eval env with
      | none => rfl
      | some za =>
        simp only [Option.map_some, Option.bind_some, Val.int.injEq]
        split_ifs <;> rfl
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
  | some z' => rw [he'] at hv; injection hv with hv; injection hv with hv; subst hv; rfl

private theorem nat_col_lt128 : ∀ n : Nat, n < 128 → ((n * 4) &&& 124) = (n % 32) * 4 := by
  intro n hn
  have : ∀ k : Fin 128, ((k.val * 4) &&& 124) = (k.val % 32) * 4 := by decide
  exact this ⟨n, hn⟩

private theorem nat_lseRow_lt4_of_and_zero : ∀ n : Nat, n < 128 → (n &&& 1017) = 0 → n / 2 ^ 1 < 4 := by
  intro n hn h
  have : ∀ k : Fin 128, (k.val &&& 1017) = 0 → k.val / 2 ^ 1 < 4 := by decide
  exact this ⟨n, hn⟩ h

private theorem emod_add_l (a b m : ℤ) : (a % m + b) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem emod_add_r (a b m : ℤ) : (a + b % m) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem mod64_fa2_o (base sb sh sr b col h s : ℤ) :
    let E := ((((sb * b % 2 ^ 64 + col) % 2 ^ 64 + sh * h % 2 ^ 64) % 2 ^ 64 +
      sr * s % 2 ^ 64) % 2 ^ 64)
    (base + (E + E) % 2 ^ 64) % 2 ^ 64 =
    (base + (b * signedBits .w64 sb + s * signedBits .w64 sr +
      h * signedBits .w64 sh + col) * 2) % 2 ^ 64 := by
  intro E
  have hs : ∀ u : ℤ, signedBits .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
    intro u; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hsb : (b * signedBits .w64 sb) % 2 ^ 64 = (b * sb) % 2 ^ 64 := by
    rw [Int.mul_emod, hs sb, ← Int.mul_emod]
  have hsr : (s * signedBits .w64 sr) % 2 ^ 64 = (s * sr) % 2 ^ 64 := by
    rw [Int.mul_emod, hs sr, ← Int.mul_emod]
  have hsh : (h * signedBits .w64 sh) % 2 ^ 64 = (h * sh) % 2 ^ 64 := by
    rw [Int.mul_emod, hs sh, ← Int.mul_emod]
  have hL : E = (sb * b + col + sh * h + sr * s) % 2 ^ 64 := by
    dsimp only [E]; simp only [emod_add_l, emod_add_r]
  have hR : (b * signedBits .w64 sb + s * signedBits .w64 sr + h * signedBits .w64 sh + col) % 2 ^ 64 =
      (b * sb + s * sr + h * sh + col) % 2 ^ 64 := by
    rw [Int.add_emod _ col, Int.add_emod _ (h * signedBits .w64 sh),
      Int.add_emod (b * signedBits .w64 sb), hsb, hsr, hsh,
      ← Int.add_emod (b * sb), ← Int.add_emod _ (h * sh), ← Int.add_emod _ col]
  have hL2 : (base + ((sb * b + col + sh * h + sr * s) % 2 ^ 64 +
      (sb * b + col + sh * h + sr * s) % 2 ^ 64) % 2 ^ 64) % 2 ^ 64 =
      (base + (sb * b + col + sh * h + sr * s) * 2) % 2 ^ 64 := by
    have h2x : ((sb * b + col + sh * h + sr * s) % 2 ^ 64 +
        (sb * b + col + sh * h + sr * s) % 2 ^ 64) % 2 ^ 64 =
        ((sb * b + col + sh * h + sr * s) * 2) % 2 ^ 64 := by
      rw [emod_add_l, emod_add_r]; congr 1; ring
    rw [h2x, emod_add_r]
  have hR2 : (base + (b * signedBits .w64 sb + s * signedBits .w64 sr + h * signedBits .w64 sh + col) * 2) % 2 ^ 64 =
      (base + (b * sb + s * sr + h * sh + col) * 2) % 2 ^ 64 := by
    rw [Int.add_emod base, Int.mul_emod _ 2, hR, ← Int.mul_emod _ 2, ← Int.add_emod base]
  rw [hL, hL2, hR2]
  congr 1; ring

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem evalInt_add64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .add ⟨.s, .w64⟩) a b) = some ((x + y) % 2 ^ 64) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Option.map_some, Option.some.injEq]
  have hmod : ∀ u : ℤ, toSigned .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
    intro u; dsimp [toSigned, Width.bits]; split_ifs <;> omega
  show (toSigned .w64 x + toSigned .w64 y) % 2 ^ 64 = (x + y) % 2 ^ 64
  rw [Int.add_emod, hmod x, hmod y, ← Int.add_emod]

private theorem evalInt_mulLo64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .mulLo ⟨.s, .w64⟩) a b) = some ((x * y) % 2 ^ 64) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Option.map_some, Option.some.injEq]
  have hmod : ∀ u : ℤ, toSigned .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
    intro u; dsimp [toSigned, Width.bits]; split_ifs <;> omega
  show (toSigned .w64 x * toSigned .w64 y) % 2 ^ 64 = (x * y) % 2 ^ 64
  rw [Int.mul_emod, hmod x, hmod y, ← Int.mul_emod]

private theorem evalInt_mulLo32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31)
    (hxy : x * y < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .mulLo ⟨.s, .w32⟩) a b) = some (x * y) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Option.map_some, Option.some.injEq]
  have sx : toSigned .w32 x = x := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have sy : toSigned .w32 y = y := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  rw [sx, sy]
  exact Int.emod_eq_of_lt (mul_nonneg hx0 hy0) (by simp [Width.bits]; omega)

private theorem evalInt_mulWide_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x k : ℤ}
    (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.mulWide ⟨.u, .w32⟩) a (.const k)) = some ((x * k) % 2 ^ 64) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.dbl, Width.bits, reduceCtorEq, Option.map_some, Option.some.injEq]

private theorem evalInt_div32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 < y) (hy1 : y < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .div ⟨.s, .w32⟩) a b) = some (x / y) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Option.map_some, Option.some.injEq]
  have sx : toSigned .w32 x = x := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have sy : toSigned .w32 y = y := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have hy_ne : y ≠ 0 := by omega
  have hnotovf : ¬ (x = -2 ^ (32 - 1) ∧ y = -1) := by omega
  have hnn : 0 ≤ x / y := Int.ediv_nonneg hx0 (le_of_lt hy0)
  have hlt : x / y < 2 ^ 32 := lt_of_le_of_lt (Int.ediv_le_self y hx0) (by omega)
  rw [sx, sy]
  simp only [hy_ne, hnotovf, false_or, true_and, ↓reduceIte, Int.tdiv_eq_ediv_of_nonneg hx0, Width.bits,
    Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt hnn hlt

private theorem evalInt_madLo32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b c : SymTerm} {x y z : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hc : evalInt env M c = some z)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31)
    (hz0 : 0 ≤ z) (hz1 : z < 2 ^ 31) (hsum : x * y + z < 2 ^ 31) :
    evalInt env M (.app3 (.madLo ⟨.s, .w32⟩) a b c) = some (x * y + z) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, evalVal_of_evalInt hc,
    Option.bind_some]
  have hev : Fn3.evalVal (𝕜 := 𝕜) (.madLo ⟨.s, .w32⟩) (Val.int x) (Val.int y) (Val.int z) =
      some (Val.int ((x * y + z) % 2 ^ 32)) := rfl
  rw [hev]
  exact congrArg some (Int.emod_eq_of_lt (by nlinarith) (by omega))

private theorem evalInt_shr32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (bas : Basic) {k : ℕ} (hk : k < 32) (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shr ⟨bas, .w32⟩) a (.const (k : ℤ))) =
      some (((if bas = .s then toSigned .w32 x else x) / 2 ^ k) % 2 ^ 32) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.toNat_natCast, Nat.min_eq_left (by omega)]

private theorem evalInt_cvt_s32_s64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M (.app1 (.cvt true .w32 true .w64 .w64) a) = some x := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    ne_eq, not_true_eq_false, and_false, Width.bits, Option.map_some, Option.some.injEq]
  have hx32 : x < 2 ^ 32 := by omega
  have hx64 : x < 2 ^ 64 := lt_trans hx32 (by decide)
  have hs : toSigned .w32 (x % 2 ^ 32) = x := by
    rw [Int.emod_eq_of_lt hx0 hx32]; dsimp [toSigned, Width.bits]; split_ifs <;> omega
  rw [hs, Int.emod_eq_of_lt hx0 hx64, Int.emod_eq_of_lt hx0 hx64]

private theorem evalInt_cvt_u32_u64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) :
    evalInt env M (.app1 (.cvt false .w32 false .w64 .w64) a) = some x := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    false_and, Width.bits, Option.map_some, Option.some.injEq]
  have hx64 : x < 2 ^ 64 := lt_trans hx1 (by decide)
  rw [Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hx0 hx64, Int.emod_eq_of_lt hx0 hx64]

private theorem evalInt_cvt_u64_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) :
    evalInt env M (.app1 (.cvt false .w64 false .w32 .w32) a) = some x := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    false_and, Width.bits, Option.map_some, Option.some.injEq]
  have hx64 : x < 2 ^ 64 := lt_trans hx1 (by decide)
  rw [Int.emod_eq_of_lt hx0 hx64, Int.emod_eq_of_lt hx0 hx1, Int.emod_eq_of_lt hx0 hx1]

private theorem evalInt_flag_zero {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm}
    (ha : evalInt env M a = some 0) :
    evalInt env M (.app2 (.setp .eq ⟨.s, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) a) (.const 0)) = some 1 := by
  have hvc : (SymTerm.app1 (.cvt false .w8 false .w16 .w16) a).evalVal env M = some (.int 0) := by
    simp only [SymTerm.evalVal, Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
      Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
      false_and, Width.bits, Option.map_some]
    rfl
  rw [evalInt, SymTerm.evalVal, hvc]
  simp only [Option.bind_eq_bind, SymTerm.evalVal, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Option.map_some, Option.some.injEq]
  decide

private theorem evalInt_and_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {n mask : Nat}
    (ha : evalInt env M a = some (n : ℤ)) (hn : n < 2 ^ 32) (hmask : mask < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .and ⟨.b, .w32⟩) a (.const (mask : ℤ))) = some (((n &&& mask : ℕ) : ℤ)) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, bitsOf,
    reduceCtorEq, ↓reduceIte, Width.bits, Option.map_some, Option.some.injEq]
  have h1 : ((n : ℤ) % 2 ^ 32).toNat = n := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg n) (by exact_mod_cast hn)]; exact Int.toNat_natCast n
  have h2 : ((mask : ℤ) % 2 ^ 32).toNat = mask := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg mask) (by exact_mod_cast hmask)]; exact Int.toNat_natCast mask
  rw [h1, h2]
  have hand_lt : (n &&& mask) < 2 ^ 32 := Nat.and_lt_two_pow n hmask
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hand_lt)

private theorem evalInt_lseGuard {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : Nat}
    (htx : evalInt env M (.var (.sreg .tidX)) = some (t : ℤ)) (ht : t < 128) :
    evalInt env M lseGuard = some (if (t &&& 1017) = 0 then 1 else 0) := by
  have hand : evalInt env M (.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 1017)) =
      some (((t &&& 1017 : ℕ) : ℤ)) :=
    evalInt_and_u32 (mask := 1017) htx (by omega) (by decide)
  have hlt : t &&& 1017 < 2 ^ 31 :=
    lt_trans (Nat.and_lt_two_pow t (by decide : 1017 < 2 ^ 10)) (by decide)
  have hne : evalInt env M (.app2 (.setp .ne ⟨.s, .w32⟩)
      (.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 1017)) (.const 0)) =
      some (if (t &&& 1017) = 0 then 0 else 1) := by
    rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hand]
    simp only [Option.bind_eq_bind, SymTerm.evalVal,
      Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
      Fn2.eval, ITy.read, Cmp.eval, Option.map_some, Option.some.injEq]
    have hs : toSigned .w32 ((t &&& 1017 : ℕ) : ℤ) = ((t &&& 1017 : ℕ) : ℤ) := by
      dsimp [toSigned, Width.bits]; split_ifs <;> omega
    have hs0 : toSigned .w32 0 = 0 := by decide
    rw [hs, hs0]
    by_cases h0 : (t &&& 1017) = 0 <;> simp [h0]
  unfold lseGuard
  rw [evalInt, SymTerm.evalVal, evalVal_of_evalInt hne]
  simp only [Option.bind_eq_bind, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    Option.map_some, Option.some.injEq]
  by_cases h0 : (t &&& 1017) = 0 <;> simp [h0]

/-! ## 3. Launch Precondition Extraction & Safe Domain -/

/-- Domain avoiding upstream Issue #3190 (`softmax_lse` tail OOB write when `(B * H * Lq) % 4 ≠ 0`)
and Issue #3096 (`B * H * Lq < 2^31` signed 32-bit index bound), on standard non-varlen split-KV
launches (`unpadded_lse = 0, seqlenq_ngroups_swapped = 0`). -/
def SafeCombineWrites (L : Launch 𝕜) (sz : Sizes) : Prop :=
  MemRead.load L.param 464 .w8 = some (.int 0) ∧
  MemRead.load L.param 465 .w8 = some (.int 0) ∧
  ((sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ)) % 4 = 0 ∧
  (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) < 2 ^ 31

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hgx       : (L.nctaid.x : ℤ) = ((sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) + 3) / 4
  hgy       : L.nctaid.y = 1
  hgz       : L.nctaid.z = 1
  hB_eq     : paramInt L 176 .w32 = (sz.B : ℤ)
  hB_lt     : (sz.B : ℤ) < 2 ^ 31
  hH_eq     : paramInt L 96 .w32 = (sz.H : ℤ)
  hH_lt     : (sz.H : ℤ) < 2 ^ 31
  hLq_eq    : paramInt L 180 .w32 = (sz.Lq : ℤ)
  hLq_lt    : (sz.Lq : ℤ) < 2 ^ 31
  hD_eq     : sz.D = 128
  hload_96  : MemRead.load L.param 96 .w32 = some (.int (paramInt L 96 .w32))
  hload_112 : MemRead.load L.param 112 .w64 = some (.int (paramInt L 112 .w64))
  hload_128 : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hload_136 : MemRead.load L.param 136 .w64 = some (.int (paramInt L 136 .w64))
  hload_144 : MemRead.load L.param 144 .w64 = some (.int (paramInt L 144 .w64))
  hload_160 : MemRead.load L.param 160 .w64 = some (.int (paramInt L 160 .w64))
  hload_176 : MemRead.load L.param 176 .w32 = some (.int (paramInt L 176 .w32))
  hload_180 : MemRead.load L.param 180 .w32 = some (.int (paramInt L 180 .w32))
  hload_464 : MemRead.load L.param 464 .w8 = some (.int 0)
  hload_465 : MemRead.load L.param 465 .w8 = some (.int 0)

private theorem cuda_param_facts {L : Launch 𝕜}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (nm : String) (off : Nat) (ty : SrcType) (w : Width)
    (hb : binding nm = some (.param (params[0]'(by decide)).name off ty))
    (hw : ty.ptxWidth = some w) (hnf : ∀ fmt, ty ≠ .float fmt) :
    MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
    MemRead.intAt? L.param off w = some (paramInt L off w) ∧
    0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  have h := hC.2.2.2.2 nm _ off ty hb (params[0]'(by decide)) (List.Mem.head _) rfl
  cases ty with
  | float fmt => exact absurd rfl (hnf fmt)
  | int _ _ | bool | pointer _ =>
    obtain ⟨z, hc, h0, hlt⟩ := h w hw
    have hoff : (params[0]'(by decide)).offset + off = off := Nat.zero_add off
    rw [hoff] at hc
    have hld : MemRead.load L.param off w = some (.int z) := by
      unfold MemRead.load; rw [hc]; rfl
    have hint : MemRead.intAt? L.param off w = some z := by
      simp [MemRead.intAt?, hld]
    have hz : paramInt L off w = z := by
      simp [paramInt, Mem.intAt?, hint]
    rw [hz]
    exact ⟨hld, hint, h0, hlt⟩

set_option maxHeartbeats 4000000 in
private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (h464 : MemRead.load L.param 464 .w8 = some (.int 0))
    (h465 : MemRead.load L.param 465 .w8 = some (.int 0))
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  have hp96  := cuda_param_facts hC "params.h" 96 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp112 := cuda_param_facts hC "params.o_ptr" 112 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp128 := cuda_param_facts hC "params.o_batch_stride" 128 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp136 := cuda_param_facts hC "params.o_row_stride" 136 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp144 := cuda_param_facts hC "params.o_head_stride" 144 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp160 := cuda_param_facts hC "params.softmax_lse_ptr" 160 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp176 := cuda_param_facts hC "params.b" 176 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp180 := cuda_param_facts hC "params.seqlen_q" 180 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp192 := cuda_param_facts hC "params.d" 192 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_splitkv_combine_kernel_spec,
    Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, h_b, h_h, h_d, h_lq, _, _, h_kt, _, _, _, _, h_grid, _⟩
  have hB_sb : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by
    have h := h_b ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp176.2.1] at h
    exact h
  have hB_eq_lt : paramInt L 176 .w32 = (sz.B : ℤ) ∧ (sz.B : ℤ) < 2 ^ 31 := by
    have h1 := hp176.2.2.1; have h2 := hp176.2.2.2
    dsimp [signedBits, Width.bits] at hB_sb h2; split_ifs at hB_sb <;> omega
  have hH_sb : signedBits .w32 (paramInt L 96 .w32) = (sz.H : ℤ) := by
    have h := h_h ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp96.2.1] at h
    exact h
  have hH_eq_lt : paramInt L 96 .w32 = (sz.H : ℤ) ∧ (sz.H : ℤ) < 2 ^ 31 := by
    have h1 := hp96.2.2.1; have h2 := hp96.2.2.2
    dsimp [signedBits, Width.bits] at hH_sb h2; split_ifs at hH_sb <;> omega
  have hLq_sb : signedBits .w32 (paramInt L 180 .w32) = (sz.Lq : ℤ) := by
    have h := h_lq ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp180.2.1] at h
    exact h
  have hLq_eq_lt : paramInt L 180 .w32 = (sz.Lq : ℤ) ∧ (sz.Lq : ℤ) < 2 ^ 31 := by
    have h1 := hp180.2.2.1; have h2 := hp180.2.2.2
    dsimp [signedBits, Width.bits] at hLq_sb h2; split_ifs at hLq_sb <;> omega
  have hD_eq : sz.D = 128 := by
    have hd := h_d ()
    have hkt := h_kt ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hp192.2.1] at hd hkt
    omega
  have hgrid : (L.nctaid.x : ℤ) = ((sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) + 3) / 4 ∧
      L.nctaid.y = 1 ∧ L.nctaid.z = 1 := by
    have hx := h_grid ⟨⟨0, by decide⟩, ()⟩
    have hy := h_grid ⟨⟨1, by decide⟩, ()⟩
    have hz := h_grid ⟨⟨2, by decide⟩, ()⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      hp176.2.1, hp96.2.1, hp180.2.1, hB_sb, hH_sb, hLq_sb] at hx hy hz
    have hprod : (0 : ℤ) ≤ (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hnn : (0 : ℤ) ≤ (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) + 4 - 1 := by omega
    rw [Int.tdiv_eq_ediv_of_nonneg hnn] at hx
    exact ⟨by omega, by omega, by omega⟩
  exact ⟨hgrid.1, hgrid.2.1, hgrid.2.2, hB_eq_lt.1, hB_eq_lt.2, hH_eq_lt.1, hH_eq_lt.2,
    hLq_eq_lt.1, hLq_eq_lt.2, hD_eq,
    hp96.1, hp112.1, hp128.1, hp136.1, hp144.1, hp160.1, hp176.1, hp180.1, h464, h465⟩

private theorem outputCell_lse {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (b h row : ℕ) (hb : b < sz.B) (hh : h < sz.H) (hrow : row < sz.Lq) :
    let aZ : ℤ := paramInt L 160 .w64 + (((b : ℤ) * (sz.H : ℤ) + (h : ℤ)) * (sz.Lq : ℤ) + (row : ℤ)) * 4
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ aZ .w32 := by
  intro aZ
  have hint96  : MemRead.intAt? L.param 96 .w32 = some (paramInt L 96 .w32) := by simp [MemRead.intAt?, F.hload_96]
  have hint160 : MemRead.intAt? L.param 160 .w64 = some (paramInt L 160 .w64) := by simp [MemRead.intAt?, F.hload_160]
  have hint180 : MemRead.intAt? L.param 180 .w32 = some (paramInt L 180 .w32) := by simp [MemRead.intAt?, F.hload_180]
  have hint464 : MemRead.intAt? L.param 464 .w8 = some 0 := by simp [MemRead.intAt?, F.hload_464]
  have hint465 : MemRead.intAt? L.param 465 .w8 = some 0 := by simp [MemRead.intAt?, F.hload_465]
  have hs96 : signedBits .w32 (paramInt L 96 .w32) = (sz.H : ℤ) := by
    rw [F.hH_eq]; have := F.hH_lt; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hs180 : signedBits .w32 (paramInt L 180 .w32) = (sz.Lq : ℤ) := by
    rw [F.hLq_eq]; have := F.hLq_lt; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.head _), _, rfl,
    ⟨⟨b, hb⟩, ⟨h, hh⟩, ⟨row, hrow⟩, ()⟩, .float .fp32, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hint96, hint160, hint180, hint464, hint465, hs96, hs180]

private theorem outputCell_o {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (b row h d : ℕ) (hb : b < sz.B) (hrow : row < sz.Lq) (hh : h < sz.H) (hd : d < sz.D) :
    let aZ : ℤ := paramInt L 112 .w64 +
      ((b : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
       (row : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
       (h : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (d : ℤ)) * 2
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ aZ .w16 := by
  intro aZ
  have hint112 : MemRead.intAt? L.param 112 .w64 = some (paramInt L 112 .w64) := by simp [MemRead.intAt?, F.hload_112]
  have hint128 : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64) := by simp [MemRead.intAt?, F.hload_128]
  have hint136 : MemRead.intAt? L.param 136 .w64 = some (paramInt L 136 .w64) := by simp [MemRead.intAt?, F.hload_136]
  have hint144 : MemRead.intAt? L.param 144 .w64 = some (paramInt L 144 .w64) := by simp [MemRead.intAt?, F.hload_144]
  refine ⟨_, rfl, _, List.Mem.head _, _, rfl,
    ⟨⟨b, hb⟩, ⟨row, hrow⟩, ⟨h, hh⟩, ⟨d, hd⟩, ()⟩, .float .bf16, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_combine_kernel_spec,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hint112, hint128, hint136, hint144]

private theorem outputCell_inMem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hvim : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    {a : ℤ} {w : Width}
    (hoc : OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ a w) :
    0 ≤ a ∧ a + (w.bytes : ℤ) ≤ 2 ^ 64 := by
  rcases hoc with ⟨layout, hlay, view, hv, fl, hfl, idx, target, hev, htw⟩
  exact (hvim layout hlay).2 view hv fl hfl idx a target w hev htw

/-- Every global write is a 32-bit write landing either on a 32-bit `softmax_lse` `OutputCell`
or across two adjacent 16-bit (`bf16`) `o` `OutputCell`s. -/
private def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  w = .w32 ∧
  ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (b : ℤ) .w32 ∨
    (∀ k < 2, OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ((b + 2 * k : ℕ) : ℤ) .w16)

/-! ## 4. Exact Evaluation of Static Assumptions, `lseGuard`, & Both Store Sites -/

private theorem lseRow_lt4_of_guard {M₀ : Mem 𝕜} {t : ℕ} (ht : t < 128)
    (env : Var → Option ℤ) (htx : env (.sreg .tidX) = some (t : ℤ))
    (hg : lseGuard.eval env ≠ some 0) :
    t / 2 ^ 1 < 4 := by
  let venv : Var → Option (Val 𝕜) := fun v => (env v).map Val.int
  have htid_ev : evalInt venv M₀ (.var (.sreg .tidX)) = some (t : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, htx]
  have hev : lseGuard.eval env = some (if (t &&& 1017) = 0 then 1 else 0) :=
    eval_of_evalInt_pure (M₀ := M₀) (by rfl) (evalInt_lseGuard htid_ev ht)
  have hzero : (t &&& 1017) = 0 := by
    by_contra hne
    simp [hne] at hev
    exact hg hev
  exact nat_lseRow_lt4_of_and_zero t ht hzero

private theorem eval_lse_op {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (hSafe : SafeCombineWrites L sz)
    (cid : Dim3) (t : ℕ)
    (hcx_lt : cid.x < L.nctaid.x) (ht : t < 128)
    (hlseRow_lt4 : t / 2 ^ 1 < 4)
    (env : Var → Option ℤ)
    (htx : env (.sreg .tidX) = some (t : ℤ))
    (hcx : env (.sreg .ctaidX) = some (cid.x : ℤ))
    (hp160 : env (.param 160 .w64) = some (paramInt L 160 .w64)) :
    let lseIdx : ℕ := cid.x * 4 + t / 2 ^ 1
    lseIdx < sz.B * sz.H * sz.Lq ∧
    lseAddr.eval env =
      some ((paramInt L 160 .w64 + ((lseIdx : ℤ) * 4) % 2 ^ 64) % 2 ^ 64) := by
  intro lseIdx
  let venv : Var → Option (Val 𝕜) := fun v => (env v).map Val.int
  have hmod4 := hSafe.2.2.1
  have hbhl_lt := hSafe.2.2.2
  have hlseIdx_lt : lseIdx < sz.B * sz.H * sz.Lq := by
    have hgx := F.hgx
    have hcxZ : (cid.x : ℤ) < ((sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) + 3) / 4 := by
      rw [← hgx]; exact_mod_cast hcx_lt
    have hidxZ : (lseIdx : ℤ) < (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) := by
      dsimp only [lseIdx]; push_cast; omega
    exact_mod_cast hidxZ
  have hlseIdx_lt31 : (lseIdx : ℤ) < 2 ^ 31 := by
    have : (lseIdx : ℤ) < (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) := by exact_mod_cast hlseIdx_lt
    omega
  have htid_ev  : evalInt venv M₀ (.var (.sreg .tidX)) = some (t : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, htx]
  have hcx_ev   : evalInt venv M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hcx]
  have hp160_ev : evalInt venv M₀ (.var (.param 160 .w64)) = some (paramInt L 160 .w64) := by simp [evalInt, SymTerm.evalVal, venv, hp160]
  have htLseRow_ev : evalInt venv M₀ tLseRow = some ((t / 2 ^ 1 : ℕ) : ℤ) := by
    unfold tLseRow
    change evalInt venv M₀ (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const ((1 : ℕ) : ℤ))) = _
    rw [evalInt_shr32 (bas := .u) (k := 1) (by decide) htid_ev]
    congr 1; simp only [reduceCtorEq, ↓reduceIte]; omega
  have htCx4_64_ev : evalInt venv M₀ tCx4_64 = some ((cid.x * 4 : ℕ) : ℤ) := by
    unfold tCx4_64
    have hsh : evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 2)) = some ((cid.x * 4 : ℕ) : ℤ) := by
      change evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const ((2 : ℕ) : ℤ))) = _
      rw [evalInt_shl32 (bas := .b) (k := 2) (by decide) hcx_ev]
      congr 1; dsimp only [lseIdx] at hlseIdx_lt31; push_cast at hlseIdx_lt31 ⊢; omega
    exact evalInt_cvt_u32_u64 hsh (by omega) (by dsimp only [lseIdx] at hlseIdx_lt31; push_cast at hlseIdx_lt31 ⊢; omega)
  refine ⟨hlseIdx_lt, ?_⟩
  apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
  unfold lseAddr
  have hcx4_32 := evalInt_cvt_u64_u32 htCx4_64_ev (by omega) (by dsimp only [lseIdx] at hlseIdx_lt31; push_cast at hlseIdx_lt31 ⊢; omega)
  have hsum32 : evalInt venv M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
      (.app1 (.cvt false .w64 false .w32 .w32) tCx4_64) tLseRow) = some (lseIdx : ℤ) := by
    rw [evalInt_add32 hcx4_32 htLseRow_ev]
    congr 1; dsimp only [lseIdx] at hlseIdx_lt31 ⊢; push_cast at hlseIdx_lt31 ⊢; omega
  have hmul := evalInt_mulWide_u32 (k := 4) hsum32
  exact evalInt_add64 hp160_ev hmul

private theorem eval_o_op {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (hSafe : SafeCombineWrites L sz)
    (cid : Dim3) (t : ℕ)
    (hcx_lt : cid.x < L.nctaid.x) (ht : t < 128)
    (env : Var → Option ℤ)
    (htx : env (.sreg .tidX) = some (t : ℤ))
    (hcx : env (.sreg .ctaidX) = some (cid.x : ℤ))
    (hp96  : env (.param 96 .w32)  = some (paramInt L 96 .w32))
    (hp112 : env (.param 112 .w64) = some (paramInt L 112 .w64))
    (hp128 : env (.param 128 .w64) = some (paramInt L 128 .w64))
    (hp136 : env (.param 136 .w64) = some (paramInt L 136 .w64))
    (hp144 : env (.param 144 .w64) = some (paramInt L 144 .w64))
    (hp180 : env (.param 180 .w32) = some (paramInt L 180 .w32))
    (hp464 : env (.param 464 .w8)  = some 0)
    (hp465 : env (.param 465 .w8)  = some 0) :
    let idx : ℕ := cid.x * 4 + t / 32
    let hl : ℕ := sz.H * sz.Lq
    let bIdx : ℕ := idx / hl
    let hIdx : ℕ := (idx % hl) / sz.Lq
    let sIdx : ℕ := idx % sz.Lq
    let col : ℕ := (t % 32) * 4
    idx < sz.B * sz.H * sz.Lq ∧
    (∀ p ∈ fixedAssumes, p.1.eval env = some (if p.2 then 1 else 0)) ∧
    oAddr.eval env =
      some ((paramInt L 112 .w64 +
        ((bIdx : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
         (sIdx : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
         (hIdx : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (col : ℤ)) * 2) % 2 ^ 64) := by
  intro idx hl bIdx hIdx sIdx col
  let venv : Var → Option (Val 𝕜) := fun v => (env v).map Val.int
  have hmod4 := hSafe.2.2.1
  have hbhl_lt := hSafe.2.2.2
  have hidx_lt : idx < sz.B * sz.H * sz.Lq := by
    have hgx := F.hgx
    have hcxZ : (cid.x : ℤ) < ((sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) + 3) / 4 := by
      rw [← hgx]; exact_mod_cast hcx_lt
    have hidxZ : (idx : ℤ) < (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) := by
      dsimp only [idx]; push_cast; omega
    exact_mod_cast hidxZ
  have hB_pos : 0 < sz.B := by
    by_contra h0
    have hz : sz.B = 0 := by omega
    rw [hz] at hidx_lt; simp at hidx_lt
  have hH_pos : 0 < sz.H := by
    by_contra h0
    have hz : sz.H = 0 := by omega
    rw [hz] at hidx_lt; simp at hidx_lt
  have hLq_pos : 0 < sz.Lq := by
    by_contra h0
    have hz : sz.Lq = 0 := by omega
    rw [hz] at hidx_lt; simp at hidx_lt
  have hhl_pos : 0 < hl := Nat.mul_pos hH_pos hLq_pos
  have hhl_lt : (hl : ℤ) < 2 ^ 31 := by
    have hle : sz.H * sz.Lq ≤ sz.B * sz.H * sz.Lq := by
      have : 1 * (sz.H * sz.Lq) ≤ sz.B * (sz.H * sz.Lq) := Nat.mul_le_mul_right _ hB_pos
      linarith
    have hleZ : (hl : ℤ) ≤ (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) := by exact_mod_cast hle
    omega
  have hidx_lt31 : (idx : ℤ) < 2 ^ 31 := by
    have : (idx : ℤ) < (sz.B : ℤ) * (sz.H : ℤ) * (sz.Lq : ℤ) := by exact_mod_cast hidx_lt
    omega
  have hH_lt := F.hH_lt
  have hLq_lt := F.hLq_lt
  have hB_lt := F.hB_lt
  have htid_ev  : evalInt venv M₀ (.var (.sreg .tidX)) = some (t : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, htx]
  have hcx_ev   : evalInt venv M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hcx]
  have hp96_ev  : evalInt venv M₀ (.var (.param 96 .w32))  = some (sz.H : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hp96, F.hH_eq]
  have hp112_ev : evalInt venv M₀ (.var (.param 112 .w64)) = some (paramInt L 112 .w64) := by simp [evalInt, SymTerm.evalVal, venv, hp112]
  have hp128_ev : evalInt venv M₀ (.var (.param 128 .w64)) = some (paramInt L 128 .w64) := by simp [evalInt, SymTerm.evalVal, venv, hp128]
  have hp136_ev : evalInt venv M₀ (.var (.param 136 .w64)) = some (paramInt L 136 .w64) := by simp [evalInt, SymTerm.evalVal, venv, hp136]
  have hp144_ev : evalInt venv M₀ (.var (.param 144 .w64)) = some (paramInt L 144 .w64) := by simp [evalInt, SymTerm.evalVal, venv, hp144]
  have hp180_ev : evalInt venv M₀ (.var (.param 180 .w32)) = some (sz.Lq : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hp180, F.hLq_eq]
  have hp464_ev : evalInt venv M₀ (.var (.param 464 .w8))  = some 0 := by simp [evalInt, SymTerm.evalVal, venv, hp464]
  have hp465_ev : evalInt venv M₀ (.var (.param 465 .w8))  = some 0 := by simp [evalInt, SymTerm.evalVal, venv, hp465]
  have htWarp_ev : evalInt venv M₀ tWarp = some ((t / 32 : ℕ) : ℤ) := by
    unfold tWarp
    change evalInt venv M₀ (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const ((5 : ℕ) : ℤ))) = _
    rw [evalInt_shr32 (bas := .u) (k := 5) (by decide) htid_ev]
    congr 1; simp only [reduceCtorEq, ↓reduceIte]; omega
  have htCx4_64_ev : evalInt venv M₀ tCx4_64 = some ((cid.x * 4 : ℕ) : ℤ) := by
    unfold tCx4_64
    have hsh : evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 2)) = some ((cid.x * 4 : ℕ) : ℤ) := by
      change evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const ((2 : ℕ) : ℤ))) = _
      rw [evalInt_shl32 (bas := .b) (k := 2) (by decide) hcx_ev]
      congr 1; dsimp only [idx] at hidx_lt31; push_cast at hidx_lt31 ⊢; omega
    exact evalInt_cvt_u32_u64 hsh (by omega) (by dsimp only [idx] at hidx_lt31; push_cast at hidx_lt31 ⊢; omega)
  have htIdx32_ev : evalInt venv M₀ tIdx32 = some (idx : ℤ) := by
    unfold tIdx32
    have hcx4_32 := evalInt_cvt_u64_u32 htCx4_64_ev (by omega) (by dsimp only [idx] at hidx_lt31; push_cast at hidx_lt31 ⊢; omega)
    rw [evalInt_add32 hcx4_32 htWarp_ev]
    congr 1; dsimp only [idx] at hidx_lt31 ⊢; push_cast at hidx_lt31 ⊢; omega
  have htHL_ev : evalInt venv M₀ tHL = some (hl : ℤ) := by
    unfold tHL
    rw [evalInt_mulLo32 hp96_ev hp180_ev (by omega) (by omega) (by omega) (by omega) (by dsimp only [hl] at hhl_lt; push_cast at hhl_lt; exact hhl_lt)]
    congr 1
  have htB_ev : evalInt venv M₀ tB = some (bIdx : ℤ) := by
    unfold tB
    rw [evalInt_div32 htIdx32_ev htHL_ev (by omega) hidx_lt31 (by exact_mod_cast hhl_pos) hhl_lt]
    congr 1
  have hbIdx_lt : bIdx < sz.B :=
    (Nat.div_lt_iff_lt_mul hhl_pos).mpr (by dsimp only [hl]; simpa [Nat.mul_assoc] using hidx_lt)
  have hbIdx_lt31 : (bIdx : ℤ) < 2 ^ 31 := by
    have : (bIdx : ℤ) < (sz.B : ℤ) := by exact_mod_cast hbIdx_lt
    omega
  have hbmul_le : bIdx * hl ≤ idx := Nat.div_mul_le_self idx hl
  have hbmul_lt : (bIdx : ℤ) * (hl : ℤ) < 2 ^ 31 := by
    have : ((bIdx * hl : ℕ) : ℤ) ≤ (idx : ℤ) := by exact_mod_cast hbmul_le
    push_cast at this; omega
  have htRemHL_ev : evalInt venv M₀ tRemHL = some ((idx % hl : ℕ) : ℤ) := by
    unfold tRemHL
    have hmul := evalInt_mulLo32 htB_ev htHL_ev (Int.natCast_nonneg bIdx) hbIdx_lt31 (by omega) hhl_lt hbmul_lt
    rw [evalInt_sub32 htIdx32_ev hmul]
    congr 1
    have hdm : hl * bIdx + idx % hl = idx := Nat.div_add_mod idx hl
    have hdmZ : (hl : ℤ) * (bIdx : ℤ) + ((idx % hl : ℕ) : ℤ) = (idx : ℤ) := by exact_mod_cast hdm
    have hcomm : (bIdx : ℤ) * (hl : ℤ) = (hl : ℤ) * (bIdx : ℤ) := mul_comm _ _
    have hsub : (idx : ℤ) - (bIdx : ℤ) * (hl : ℤ) = ((idx % hl : ℕ) : ℤ) := by linarith
    rw [hsub]
    have hlt_r : idx % hl < hl := Nat.mod_lt idx hhl_pos
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have htH_ev : evalInt venv M₀ tH = some (hIdx : ℤ) := by
    unfold tH
    have hlt_r : idx % hl < hl := Nat.mod_lt idx hhl_pos
    rw [evalInt_div32 htRemHL_ev hp180_ev (by omega) (by omega) (by exact_mod_cast hLq_pos) hLq_lt]
    congr 1
  have hhIdx_lt : hIdx < sz.H := by
    have hlt_r : idx % hl < sz.H * sz.Lq := Nat.mod_lt idx hhl_pos
    exact (Nat.div_lt_iff_lt_mul hLq_pos).mpr (by simpa [Nat.mul_comm] using hlt_r)
  have hhIdx_lt31 : (hIdx : ℤ) < 2 ^ 31 := by
    have : (hIdx : ℤ) < (sz.H : ℤ) := by exact_mod_cast hhIdx_lt
    omega
  have htS_ev : evalInt venv M₀ tS = some (sIdx : ℤ) := by
    unfold tS
    have hmulB := evalInt_mulLo32 htB_ev htHL_ev (Int.natCast_nonneg bIdx) hbIdx_lt31 (by omega) hhl_lt hbmul_lt
    have hdm1 : hl * bIdx + idx % hl = idx := Nat.div_add_mod idx hl
    have hdm2 : sz.Lq * hIdx + (idx % hl) % sz.Lq = idx % hl := Nat.div_add_mod (idx % hl) sz.Lq
    have hmod_eq : (idx % hl) % sz.Lq = sIdx := by
      dsimp only [sIdx, hl]; exact Nat.mod_mul_left_mod idx sz.H sz.Lq
    have hdecomp : sz.Lq * hIdx + bIdx * hl + sIdx = idx := by
      rw [← hmod_eq]; linarith
    have hsum_lt : (sz.Lq : ℤ) * (hIdx : ℤ) + (bIdx : ℤ) * (hl : ℤ) < 2 ^ 31 := by
      have : ((sz.Lq * hIdx + bIdx * hl : ℕ) : ℤ) ≤ (idx : ℤ) := by exact_mod_cast (by omega : sz.Lq * hIdx + bIdx * hl ≤ idx)
      push_cast at this; omega
    have hmad := evalInt_madLo32 hp180_ev htH_ev hmulB (by omega) hLq_lt (Int.natCast_nonneg hIdx) hhIdx_lt31 (by nlinarith) hbmul_lt hsum_lt
    rw [evalInt_sub32 htIdx32_ev hmad]
    congr 1
    have hdecompZ : (sz.Lq : ℤ) * (hIdx : ℤ) + (bIdx : ℤ) * (hl : ℤ) + (sIdx : ℤ) = (idx : ℤ) := by exact_mod_cast hdecomp
    have hsub : (idx : ℤ) - ((sz.Lq : ℤ) * (hIdx : ℤ) + (bIdx : ℤ) * (hl : ℤ)) = (sIdx : ℤ) := by linarith
    rw [hsub]
    have hs_lt : sIdx < sz.Lq := Nat.mod_lt idx hLq_pos
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have htCol_ev : evalInt venv M₀ tCol = some (col : ℤ) := by
    unfold tCol
    have hsh : evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 2)) = some (((t * 4 : ℕ) : ℤ)) := by
      change evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const ((2 : ℕ) : ℤ))) = _
      rw [evalInt_shl32 (bas := .b) (k := 2) (by decide) htid_ev]
      congr 1; push_cast; omega
    change evalInt venv M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) _ (.const ((124 : ℕ) : ℤ))) = _
    rw [evalInt_and_u32 (mask := 124) hsh (by omega) (by decide), nat_col_lt128 t ht]
  refine ⟨hidx_lt, ?_, ?_⟩
  · intro p hp
    dsimp only [fixedAssumes] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact eval_of_evalInt_pure (M₀ := M₀) (by rfl) (evalInt_flag_zero hp464_ev)
    · exact eval_of_evalInt_pure (M₀ := M₀) (by rfl) (evalInt_flag_zero hp465_ev)
  · apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
    unfold oAddr oElemOff
    have hs_lt : sIdx < sz.Lq := Nat.mod_lt idx hLq_pos
    have hc_b := evalInt_cvt_s32_s64 htB_ev (Int.natCast_nonneg bIdx) hbIdx_lt31
    have hc_col := evalInt_cvt_u32_u64 htCol_ev (by omega) (by dsimp only [col]; omega)
    have hc_h := evalInt_cvt_s32_s64 htH_ev (Int.natCast_nonneg hIdx) hhIdx_lt31
    have hc_s := evalInt_cvt_s32_s64 htS_ev (Int.natCast_nonneg sIdx) (by omega)
    have hm_b := evalInt_mulLo64 hp128_ev hc_b
    have ha1 := evalInt_add64 hm_b hc_col
    have hm_h := evalInt_mulLo64 hp144_ev hc_h
    have ha2 := evalInt_add64 ha1 hm_h
    have hm_s := evalInt_mulLo64 hp136_ev hc_s
    have ha3 := evalInt_add64 ha2 hm_s
    have hdbl := evalInt_add64 ha3 ha3
    rw [evalInt_add64 hp112_ev hdbl]
    congr 1
    exact mod64_fa2_o (paramInt L 112 .w64) (paramInt L 128 .w64) (paramInt L 144 .w64)
      (paramInt L 136 .w64) (bIdx : ℤ) (col : ℤ) (hIdx : ℤ) (sIdx : ℤ)

/-! ## 5. Top-Level Concrete Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

/-- **Main Concrete Theorem** for FA-2 `flash_fwd_splitkv_combine_kernel` (`sm100_d489e9421d`):
For ANY launch `L` satisfying `CudaLaunchFits memSpec L` and `SafeCombineWrites L sz` on every
spec size `sz` matching `L`, and any initial global memory `M₀` with `M₀.CellsLe8` and no `.pair`
cell strictly straddling a non-output address, EVERY multi-CTA `SGridStep*` reachable state `g`
from `SGridConfig.init body L regs M₀` satisfies:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (global memory frame), AND
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`. -/
theorem sgrid_frame_and_footprint
    {m n : Nat} {L : Launch 𝕜} {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hm : m ≤ L.nctaid.x * L.nctaid.y * L.nctaid.z)
    (hn : n = 128)
    (hm8 : M₀.CellsLe8)
    (hnp : ∀ a : Addr, ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hpre_ex : ∃ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hpre_all : ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      SafeCombineWrites L sz ∧ ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op) := by
  obtain ⟨out, hfp, hloops_eq, hops_mem⟩ := fpExec_spec
  obtain ⟨sz₀, s₀, i₀, hpre₀⟩ := hpre_ex
  obtain ⟨hSafe₀, hvim₀⟩ := hpre_all sz₀ s₀ i₀ hpre₀
  have F₀ := extract_pre_facts hC hSafe₀.1 hSafe₀.2.1 hpre₀
  have hcta_bounds : ∀ c : Fin m, (L.cta c.val).ctaid.x < L.nctaid.x := by
    intro c
    have hcm : c.val < L.nctaid.x * L.nctaid.y * L.nctaid.z := lt_of_lt_of_le c.isLt hm
    have hxy_pos : 0 < L.nctaid.x * L.nctaid.y := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hcm
    have hxpos : 0 < L.nctaid.x := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hxy_pos
    have hctaid : (L.cta c.val).ctaid = L.nctaid.pos c.val := by
      unfold Launch.cta; simp [hcluster, Dim3.size]
    rw [hctaid]; dsimp only [Dim3.pos]; exact Nat.mod_lt _ hxpos
  have hmain :=
    sgrid_footprint_of_fpExecA_noPairStraddle (𝕜 := 𝕜) (L := L) (body := body) (regs := regs) (M₀ := M₀)
      (AW := AllowedWrite L M₀) (AR := fun _ _ => True)
      hfp
      (fun c tid => by
        let cid := (L.cta c.val).ctaid
        let env : Var → Option ℤ := fun
          | .sreg .tidX   => some (tid.val : ℤ)
          | .sreg .ctaidX => some (cid.x : ℤ)
          | .param off w  =>
            match MemRead.load L.param off w with
            | some (.int z) => if 0 ≤ z ∧ z < 2 ^ w.bits then some z else none
            | _ => none
          | _ => none
        have hcx_lt := hcta_bounds c
        have htid_lt : tid.val < 128 := hn ▸ tid.isLt
        have hcta_param : (L.cta c.val).param = L.param := by
          unfold Launch.cta; simp [hcluster, Dim3.size]
        have hntid_eq : L.ntid = some ⟨128, 1, 1⟩ := by
          have := hC.1; dsimp only [memSpec, MemSpec.of] at this; exact this
        have hcta_ntid : (L.cta c.val).ntid = some ⟨128, 1, 1⟩ := by
          unfold Launch.cta; simp [hcluster, Dim3.size, hntid_eq]
        have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by
          unfold Launch.cta; simp [hcluster, Dim3.size]
        have hcx_lt32 : cid.x < 2 ^ 32 := lt_trans hcx_lt (lt_trans hC.2.1 (by decide))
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
          sreg64 := fun sr hw _ _ _ hz => by
            cases sr <;> simp [env, SReg.width] at hw hz
          param := fun off w v hv z hz => by
            rw [hcta_param] at hv
            change MemRead.load L.param off w = some v at hv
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
        have mk_p : ∀ nm off ty w,
            binding nm = some (.param (params[0]'(by decide)).name off ty) →
            ty.ptxWidth = some w → (∀ fmt, ty ≠ .float fmt) →
            env (.param off w) = some (paramInt L off w) := by
          intro nm off ty w hb hw hnf
          have hf := cuda_param_facts hC nm off ty w hb hw hnf
          dsimp only [env]; rw [hf.1]; simp [hf.2.2.1, hf.2.2.2]
        have hp96  := mk_p "params.h" 96 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp112 := mk_p "params.o_ptr" 112 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
        have hp128 := mk_p "params.o_batch_stride" 128 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
        have hp136 := mk_p "params.o_row_stride" 136 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
        have hp144 := mk_p "params.o_head_stride" 144 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
        have hp160 := mk_p "params.softmax_lse_ptr" 160 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
        have hp180 := mk_p "params.seqlen_q" 180 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp464 : env (.param 464 .w8) = some 0 := by dsimp only [env]; rw [hSafe₀.1]; simp [Width.bits]
        have hp465 : env (.param 465 .w8) = some 0 := by dsimp only [env]; rw [hSafe₀.2.1]; simp [Width.bits]
        have hevO₀ := eval_o_op (M₀ := M₀) F₀ hSafe₀ cid tid.val hcx_lt htid_lt env
          rfl rfl hp96 hp112 hp128 hp136 hp144 hp180 hp464 hp465
        refine ⟨env, hok, hevO₀.2.1, ?_, by rw [hloops_eq]; intro vc hvc; cases hvc⟩
        intro op hop
        rcases hops_mem op hop with ⟨site, g0, pcRest, rfl⟩ | ⟨site, pcRest, rfl⟩
        · intro hpc
          have hlseRow_lt4 : tid.val / 2 ^ 1 < 4 :=
            lseRow_lt4_of_guard (M₀ := M₀) htid_lt env rfl (hpc lseGuard (List.Mem.tail _ (List.Mem.head _)))
          have hevL₀ := eval_lse_op (M₀ := M₀) F₀ hSafe₀ cid tid.val hcx_lt htid_lt hlseRow_lt4 env rfl rfl hp160
          refine ⟨by decide, _, hevL₀.2, fun j hj => ?_⟩
          have hj0 : j = 0 := by omega
          subst hj0
          refine ⟨rfl, fun sz s i hpre => ?_⟩
          obtain ⟨hSafe, hvim⟩ := hpre_all sz s i hpre
          have F := extract_pre_facts hC hSafe.1 hSafe.2.1 hpre
          have hevL := eval_lse_op (M₀ := M₀) F hSafe cid tid.val hcx_lt htid_lt hlseRow_lt4 env rfl rfl hp160
          have hidx_lt := hevL.1
          have hH_pos : 0 < sz.H := by
            by_contra h0; have hz : sz.H = 0 := by omega
            rw [hz] at hidx_lt; simp at hidx_lt
          have hLq_pos : 0 < sz.Lq := by
            by_contra h0; have hz : sz.Lq = 0 := by omega
            rw [hz] at hidx_lt; simp at hidx_lt
          have hhl_pos : 0 < sz.H * sz.Lq := Nat.mul_pos hH_pos hLq_pos
          let lseIdx := cid.x * 4 + tid.val / 2 ^ 1
          have hb_lt : lseIdx / (sz.H * sz.Lq) < sz.B :=
            (Nat.div_lt_iff_lt_mul hhl_pos).mpr (by dsimp only [lseIdx]; simpa [Nat.mul_assoc] using hidx_lt)
          have hh_lt : (lseIdx % (sz.H * sz.Lq)) / sz.Lq < sz.H :=
            (Nat.div_lt_iff_lt_mul hLq_pos).mpr (by simpa [Nat.mul_comm] using Nat.mod_lt lseIdx hhl_pos)
          have hs_lt : lseIdx % sz.Lq < sz.Lq := Nat.mod_lt lseIdx hLq_pos
          have hoc := outputCell_lse (M₀ := M₀) F (lseIdx / (sz.H * sz.Lq))
            ((lseIdx % (sz.H * sz.Lq)) / sz.Lq) (lseIdx % sz.Lq) hb_lt hh_lt hs_lt
          have hmem := outputCell_inMem hvim hoc
          have hdecomp : (((lseIdx / (sz.H * sz.Lq) : ℕ) : ℤ) * (sz.H : ℤ) + (((lseIdx % (sz.H * sz.Lq)) / sz.Lq : ℕ) : ℤ)) *
              (sz.Lq : ℤ) + ((lseIdx % sz.Lq : ℕ) : ℤ) = (lseIdx : ℤ) := by
            have h1 := Nat.div_add_mod lseIdx (sz.H * sz.Lq)
            have h2 := Nat.div_add_mod (lseIdx % (sz.H * sz.Lq)) sz.Lq
            have h3 : (lseIdx % (sz.H * sz.Lq)) % sz.Lq = lseIdx % sz.Lq := Nat.mod_mul_left_mod lseIdx sz.H sz.Lq
            have hN : (lseIdx / (sz.H * sz.Lq) * sz.H + (lseIdx % (sz.H * sz.Lq)) / sz.Lq) * sz.Lq + lseIdx % sz.Lq = lseIdx := by
              rw [← h3]; nlinarith
            exact_mod_cast hN
          have hmod : (paramInt L 160 .w64 + ((lseIdx : ℤ) * 4) % 2 ^ 64) % 2 ^ 64 =
              paramInt L 160 .w64 + ((((lseIdx / (sz.H * sz.Lq) : ℕ) : ℤ) * (sz.H : ℤ) +
                (((lseIdx % (sz.H * sz.Lq)) / sz.Lq : ℕ) : ℤ)) * (sz.Lq : ℤ) + ((lseIdx % sz.Lq : ℕ) : ℤ)) * 4 := by
            rw [hdecomp]
            have hw : Width.w32.bytes = 4 := rfl
            rw [hw, hdecomp] at hmem
            rw [emod_add_r]
            exact Int.emod_eq_of_lt hmem.1 (by omega)
          have hpZ_eq : ((((paramInt L 160 .w64 + ((lseIdx : ℤ) * 4) % 2 ^ 64) % 2 ^ 64).toNat + 0 * Width.w32.bytes : ℕ) : ℤ) =
              paramInt L 160 .w64 + ((((lseIdx / (sz.H * sz.Lq) : ℕ) : ℤ) * (sz.H : ℤ) +
                (((lseIdx % (sz.H * sz.Lq)) / sz.Lq : ℕ) : ℤ)) * (sz.Lq : ℤ) + ((lseIdx % sz.Lq : ℕ) : ℤ)) * 4 := by
            simp only [Nat.zero_mul, Nat.add_zero]
            rw [hmod, Int.toNat_of_nonneg hmem.1]
          exact Or.inl (hpZ_eq ▸ hoc)
        · intro _hpc
          refine ⟨by decide, _, hevO₀.2.2, fun j hj => ?_⟩
          refine ⟨rfl, fun sz s i hpre => ?_⟩
          obtain ⟨hSafe, hvim⟩ := hpre_all sz s i hpre
          have F := extract_pre_facts hC hSafe.1 hSafe.2.1 hpre
          have hevO := eval_o_op (M₀ := M₀) F hSafe cid tid.val hcx_lt htid_lt env
            rfl rfl hp96 hp112 hp128 hp136 hp144 hp180 hp464 hp465
          have hidx_lt := hevO.1
          have hH_pos : 0 < sz.H := by
            by_contra h0; have hz : sz.H = 0 := by omega
            rw [hz] at hidx_lt; simp at hidx_lt
          have hLq_pos : 0 < sz.Lq := by
            by_contra h0; have hz : sz.Lq = 0 := by omega
            rw [hz] at hidx_lt; simp at hidx_lt
          have hhl_pos : 0 < sz.H * sz.Lq := Nat.mul_pos hH_pos hLq_pos
          let idx := cid.x * 4 + tid.val / 32
          have hb_lt : idx / (sz.H * sz.Lq) < sz.B :=
            (Nat.div_lt_iff_lt_mul hhl_pos).mpr (by simpa [Nat.mul_assoc] using hidx_lt)
          have hh_lt : (idx % (sz.H * sz.Lq)) / sz.Lq < sz.H :=
            (Nat.div_lt_iff_lt_mul hLq_pos).mpr (by simpa [Nat.mul_comm] using Nat.mod_lt idx hhl_pos)
          have hs_lt : idx % sz.Lq < sz.Lq := Nat.mod_lt idx hLq_pos
          have hd0_lt : (tid.val % 32) * 4 < sz.D := by rw [F.hD_eq]; omega
          refine Or.inr (fun k hk => ?_)
          have hd_lt : (tid.val % 32) * 4 + 2 * j + k < sz.D := by rw [F.hD_eq]; omega
          have hoc0 := outputCell_o (M₀ := M₀) F (idx / (sz.H * sz.Lq)) (idx % sz.Lq)
            ((idx % (sz.H * sz.Lq)) / sz.Lq) ((tid.val % 32) * 4) hb_lt hs_lt hh_lt hd0_lt
          have hoc := outputCell_o (M₀ := M₀) F (idx / (sz.H * sz.Lq)) (idx % sz.Lq)
            ((idx % (sz.H * sz.Lq)) / sz.Lq) ((tid.val % 32) * 4 + 2 * j + k) hb_lt hs_lt hh_lt hd_lt
          have hmem0 := outputCell_inMem hvim hoc0
          have heq := Option.some.inj (hevO₀.2.2.symm.trans hevO.2.2)
          have hmod : (paramInt L 112 .w64 +
              (((idx / (sz.H * sz.Lq) : ℕ) : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
               ((idx % sz.Lq : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
               (((idx % (sz.H * sz.Lq)) / sz.Lq : ℕ) : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
               (((tid.val % 32) * 4 : ℕ) : ℤ)) * 2) % 2 ^ 64 =
              paramInt L 112 .w64 +
              (((idx / (sz.H * sz.Lq) : ℕ) : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
               ((idx % sz.Lq : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
               (((idx % (sz.H * sz.Lq)) / sz.Lq : ℕ) : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
               (((tid.val % 32) * 4 : ℕ) : ℤ)) * 2 := by
            have hw : Width.w16.bytes = 2 := rfl
            rw [hw] at hmem0
            exact Int.emod_eq_of_lt hmem0.1 (by omega)
          have hpZ_eq : ((((paramInt L 112 .w64 +
              (((idx / (sz₀.H * sz₀.Lq) : ℕ) : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
               ((idx % sz₀.Lq : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
               (((idx % (sz₀.H * sz₀.Lq)) / sz₀.Lq : ℕ) : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
               (((tid.val % 32) * 4 : ℕ) : ℤ)) * 2) % 2 ^ 64).toNat + j * Width.w32.bytes + 2 * k : ℕ) : ℤ) =
              paramInt L 112 .w64 +
              (((idx / (sz.H * sz.Lq) : ℕ) : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
               ((idx % sz.Lq : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
               (((idx % (sz.H * sz.Lq)) / sz.Lq : ℕ) : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
               (((tid.val % 32) * 4 + 2 * j + k : ℕ) : ℤ)) * 2 := by
            have hw32 : Width.w32.bytes = 4 := rfl
            rw [hw32, Nat.cast_add, Nat.cast_add, heq, hmod, Int.toNat_of_nonneg hmem0.1]
            push_cast; ring
          rwa [hpZ_eq])
      hm8
      ⟨2 ^ 64 + 16,
        fun b w haw => by
          rcases haw with ⟨rfl, hcell⟩
          rcases hcell sz₀ s₀ i₀ hpre₀ with hlse | ho
          · have hm := outputCell_inMem hvim₀ hlse
            have hw : Width.w32.bytes = 4 := rfl
            rw [hw] at hm
            have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
            left; exact Nat.le_trans hm2 (Nat.le_add_right _ _)
          · have hm := outputCell_inMem hvim₀ (ho 1 (by decide))
            have hw : Width.w16.bytes = 2 := rfl
            rw [hw] at hm
            have hm2 : b + 4 ≤ 2 ^ 64 := by
              have h' : b + 2 * 1 + 2 ≤ 2 ^ 64 := by exact_mod_cast hm.2
              omega
            left; exact Nat.le_trans hm2 (Nat.le_add_right _ _),
        fun b w d haw _ _ _ => by
          rcases haw with ⟨rfl, hcell⟩
          rcases hcell sz₀ s₀ i₀ hpre₀ with hlse | ho
          · have hm := outputCell_inMem hvim₀ hlse
            have hw : Width.w32.bytes = 4 := rfl
            rw [hw] at hm
            have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
            exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hm2 (Nat.lt_add_of_pos_right (by decide)))
          · have hm := outputCell_inMem hvim₀ (ho 1 (by decide))
            have hw : Width.w16.bytes = 2 := rfl
            rw [hw] at hm
            have hm2 : b + 4 ≤ 2 ^ 64 := by
              have h' : b + 2 * 1 + 2 ≤ 2 ^ 64 := by exact_mod_cast hm.2
              omega
            exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hm2 (Nat.lt_add_of_pos_right (by decide)))⟩
      hsteps
  refine ⟨?_, hmain.2⟩
  intro a ha
  have hfar : ∀ b w, AllowedWrite L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
    intro b w haw
    rcases haw with ⟨rfl, hcell⟩
    have hw32 : Width.w32.bytes = 4 := rfl
    rw [hw32]
    rcases hcell sz₀ s₀ i₀ hpre₀ with hlse | ho
    · have hdisj := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (Or.inl hlse)
      rw [hw32] at hdisj
      rcases hdisj with h1 | h2
      · right; exact_mod_cast h1
      · left; exact_mod_cast h2
    · have hk := fun k (h : k < 2) => ha sz₀ s₀ i₀ hpre₀ ((b + 2 * k : ℕ) : ℤ) .w16 (Or.inl (ho k h))
      have h0 := hk 0 (by decide)
      have h1 := hk 1 (by decide)
      have hw16 : Width.w16.bytes = 2 := rfl
      rw [hw16] at h0 h1
      push_cast at h0 h1
      rcases h0 with h0 | h0
      · right; exact_mod_cast h0
      · rcases h1 with h1 | h1
        · exfalso; omega
        · left; exact_mod_cast (show (b : ℤ) + 4 ≤ (a : ℤ) by omega)
  exact hmain.1 a hfar (hnp a)

#print axioms sgrid_frame_and_footprint

end ConcreteProof

end FA_2.flash_fwd_splitkv_combine_kernel.sm100_d489e9421d.Concrete
