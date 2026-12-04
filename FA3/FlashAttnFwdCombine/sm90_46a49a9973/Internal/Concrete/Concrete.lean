import Lowered.CUDA.flash_attention_3.src.hopper.flash_fwd_combine.sm90.flash_fwd_combine
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.FootprintCertT
import Reconstruct.SummaryTactic
import Reconstruct.StructuralReplay

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for FA-3 `FlashAttnFwdCombine` (`46a49a9973`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled PTX
of `cutlass::device_kernel<flash::FlashAttnFwdCombine<(16,64), kLogMaxSplits=5, 256, 1, Is_even_K=0, Varlen=0, bf16, fp32, Sm90>>`
directly to:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)`
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`

for standard non-dynamic launches (`params.num_splits_dynamic_ptr = 0`,
`params.varlen_batch_idx_ptr = 0`, `params.semaphore_to_reset = 0`). Uses `fpExecStmtA`
to prune the unreachable dynamic-splits and varlen-batch-idx `ld.global` branches cleanly.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 400000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.FootprintCert
open PtxSem.Symbolic.Reconstruct.FootprintCertT
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralReplay
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi5ELi256ELi1ELb0ELb0ENS_10bfloat16_tEfNS_4arch4Sm90EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)

namespace FA_3.FlashAttnFwdCombine.«46a49a9973».Concrete

/-! ## 1. Compiled PTX & Kernel-Checked `fpExecStmtA` -/

def ptx : String :=
  include_str "../../kernel.ptx"

def body : Stmt :=
  stmt_of% ptx "_ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi5ELi256ELi1ELb0ELb0ENS_10bfloat16_tEfNS_4arch4Sm90EEEEEvNT_6ParamsE"

private def t216Eq0 : SymTerm := .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 216 .w64)) (.const 0)
private def t224Eq0 : SymTerm := .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0)

private def fixedAssumes : List (SymTerm × Bool) :=
  [(t216Eq0, true), (t224Eq0, true)]

private def tRowDiv : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .tidX))
    (.app2 (.shr ⟨.u, .w32⟩)
      (.app2 (.shr ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 31))
      (.const 28))

private def tRow : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩)
    (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 4))
    (.app2 (.shr ⟨.s, .w32⟩) tRowDiv (.const 4))

private def tColMod : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.sreg .tidX))
    (.app2 (.ibin .and ⟨.b, .w32⟩) tRowDiv (.const 4294967280))

private def tCol4 : SymTerm :=
  .app2 (.shl ⟨.b, .w32⟩) tColMod (.const 2)

private def tLimit : SymTerm :=
  .app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 88 .w32)) (.var (.param 80 .w32))

private def tHead : SymTerm :=
  .app3 .selp
    (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param 176 .w32)) (.const 1))
    tRow
    (.app2 (.shr ⟨.u, .w32⟩)
      (.app2 (.ibin .mulHi ⟨.u, .w32⟩) tRow (.var (.param 180 .w32)))
      (.var (.param 184 .w32)))

private def tSeq : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) tRow
    (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 176 .w32)) tHead)

private def tHeadG : SymTerm :=
  .app3 .selp
    (.app2 (.setp .lt ⟨.s, .w32⟩) tRow tLimit)
    tHead
    (.const 4294967295)

private def semGuard : SymTerm :=
  .app1 .pnot
    (.app2 (.pbin .or)
      (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.sreg .ctaidZ))
        (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .nctaidZ)) (.const 4294967295)))
      (.app2 (.pbin .or)
        (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.sreg .ctaidY))
          (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .nctaidY)) (.const 4294967295)))
        (.app2 (.pbin .or)
          (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.sreg .ctaidX))
            (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .nctaidX)) (.const 4294967295)))
          (.app2 (.pbin .or)
            (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 0))
            (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 232 .w64)) (.const 0))))))

private def lseGuard : SymTerm :=
  .app1 .pnot
    (.app2 (.pbin .or)
      (.app2 (.setp .ne ⟨.s, .w32⟩) tColMod (.const 0))
      (.app2 (.setp .ge ⟨.s, .w32⟩) tRow tLimit))

private def lseAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 152 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 160 .w64))
            (.app1 (.cvt true .w32 true .w64 .w64) tHead))
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 168 .w64))
            (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidZ)))))
        (.app1 (.cvt true .w32 true .w64 .w64) tSeq))
      (.const 2))

private def oGuard : SymTerm :=
  .app1 .pnot
    (.app2 (.pbin .or)
      (.app2 (.setp .lt ⟨.s, .w32⟩) tHeadG (.const 0))
      (.app2 (.setp .ge ⟨.s, .w32⟩) tCol4
        (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 20 .w32))
          (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const 6)))))

private def oAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 120 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩)
            (.app2 (.ibin .add ⟨.s, .w64⟩)
              (.app1 (.cvt true .w32 true .w64 .w64) tCol4)
              (.app1 (.cvt true .w32 true .w64 .w64)
                (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const 6))))
            (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 128 .w64))
              (.app1 (.cvt true .w32 true .w64 .w64) tSeq)))
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 136 .w64))
            (.app1 (.cvt true .w32 true .w64 .w64) tHeadG)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 144 .w64))
          (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidZ)))))
      (.const 1))

private def checkOp (op : SymTmaOp) : Bool :=
  match op with
  | .memStore _ (g0 :: _) addr .w32 1 =>
    (symTermEq g0 semGuard && symTermEq addr (.var (.param 232 .w64))) ||
    (symTermEq g0 lseGuard && symTermEq addr lseAddr)
  | .memStore _ (g0 :: _) addr .w32 2 =>
    symTermEq g0 oGuard && symTermEq addr oAddr
  | _ => false

private def checkFp : Bool :=
  match fpExecStmtT (stmtAsyncDsts body) [] fixedAssumes .empty [] body with
  | none => false
  | some out => out.loops.isEmpty && out.ops.all checkOp

set_option maxHeartbeats 16000000 in
private theorem checkFp_eq : checkFp = true := rfl

private theorem fpExec_spec :
    ∃ out, fpExecStmtT (stmtAsyncDsts body) [] fixedAssumes .empty [] body = some out ∧
      out.loops = [] ∧
      ∀ op ∈ out.ops,
        (∃ site pcRest, op = .memStore site (semGuard :: pcRest) (.var (.param 232 .w64)) .w32 1) ∨
        (∃ site pcRest, op = .memStore site (lseGuard :: pcRest) lseAddr .w32 1) ∨
        (∃ site pcRest, op = .memStore site (oGuard :: pcRest) oAddr .w32 2) := by
  have h := checkFp_eq
  unfold checkFp at h
  cases hfp : fpExecStmtT (stmtAsyncDsts body) [] fixedAssumes .empty [] body with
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
      cases pc with
      | nil => simp [checkOp] at hc
      | cons g0 pcRest =>
        cases w with
        | w32 =>
          match cnt with
          | 1 =>
            simp only [checkOp, Bool.or_eq_true, Bool.and_eq_true, symTermEq_iff] at hc
            rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨site, pcRest, rfl⟩
            · exact Or.inr (Or.inl ⟨site, pcRest, rfl⟩)
          | 2 =>
            simp only [checkOp, Bool.and_eq_true, symTermEq_iff] at hc
            exact Or.inr (Or.inr ⟨site, pcRest, by rw [hc.1, hc.2]⟩)
          | 0 | _ + 3 => simp [checkOp] at hc
        | _ => cases hc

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

private theorem nat_and_mask_low4_lt256 : ∀ n : Nat, n < 256 → (n &&& 4294967280) = (n / 16) * 16 := by
  intro n hn
  have : ∀ k : Fin 256, (k.val &&& 4294967280) = (k.val / 16) * 16 := by decide
  exact this ⟨n, hn⟩

private theorem emod_add_l (a b m : ℤ) : (a % m + b) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem emod_add_r (a b m : ℤ) : (a + b % m) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem mod64_lse (base s1 s2 h b seq : ℤ) :
    (base + (((s1 * h % 2 ^ 64 + s2 * b % 2 ^ 64) % 2 ^ 64 + seq) % 2 ^ 64 * 4 % 2 ^ 64)) % 2 ^ 64 =
    (base + (b * signedBits .w64 s2 + seq + h * signedBits .w64 s1) * 4) % 2 ^ 64 := by
  have hs : ∀ u : ℤ, signedBits .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
    intro u; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hs1 : (h * signedBits .w64 s1) % 2 ^ 64 = (h * s1) % 2 ^ 64 := by
    rw [Int.mul_emod, hs s1, ← Int.mul_emod]
  have hs2 : (b * signedBits .w64 s2) % 2 ^ 64 = (b * s2) % 2 ^ 64 := by
    rw [Int.mul_emod, hs s2, ← Int.mul_emod]
  have hL : (((s1 * h % 2 ^ 64 + s2 * b % 2 ^ 64) % 2 ^ 64 + seq) % 2 ^ 64) =
      (s1 * h + s2 * b + seq) % 2 ^ 64 := by
    simp only [emod_add_l, emod_add_r]
  have hR : (b * signedBits .w64 s2 + seq + h * signedBits .w64 s1) % 2 ^ 64 =
      (b * s2 + seq + h * s1) % 2 ^ 64 := by
    rw [Int.add_emod _ (h * signedBits .w64 s1), Int.add_emod (b * signedBits .w64 s2) seq,
      hs2, hs1, ← Int.add_emod (b * s2) seq, ← Int.add_emod _ (h * s1)]
  have hL2 : (base + ((s1 * h + s2 * b + seq) % 2 ^ 64 * 4 % 2 ^ 64)) % 2 ^ 64 =
      (base + (s1 * h + s2 * b + seq) * 4) % 2 ^ 64 := by
    rw [emod_add_r, Int.add_emod base, Int.mul_emod _ 4, Int.emod_emod, ← Int.mul_emod _ 4, ← Int.add_emod base]
  have hR2 : (base + (b * signedBits .w64 s2 + seq + h * signedBits .w64 s1) * 4) % 2 ^ 64 =
      (base + (b * s2 + seq + h * s1) * 4) % 2 ^ 64 := by
    rw [Int.add_emod base, Int.mul_emod _ 4, hR, ← Int.mul_emod _ 4, ← Int.add_emod base]
  rw [hL, hL2, hR2]
  congr 1; congr 1; ring

private theorem mod64_o (base s0 s2 s3 col cy64 seq h b : ℤ) :
    (base + (((((col + cy64) % 2 ^ 64 + s0 * seq % 2 ^ 64) % 2 ^ 64 +
      s2 * h % 2 ^ 64) % 2 ^ 64 + s3 * b % 2 ^ 64) % 2 ^ 64 * 2 % 2 ^ 64)) % 2 ^ 64 =
    (base + (b * signedBits .w64 s3 + seq * signedBits .w64 s0 +
      h * signedBits .w64 s2 + (cy64 + col)) * 2) % 2 ^ 64 := by
  have hs : ∀ u : ℤ, signedBits .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
    intro u; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hs0 : (seq * signedBits .w64 s0) % 2 ^ 64 = (seq * s0) % 2 ^ 64 := by
    rw [Int.mul_emod, hs s0, ← Int.mul_emod]
  have hs2 : (h * signedBits .w64 s2) % 2 ^ 64 = (h * s2) % 2 ^ 64 := by
    rw [Int.mul_emod, hs s2, ← Int.mul_emod]
  have hs3 : (b * signedBits .w64 s3) % 2 ^ 64 = (b * s3) % 2 ^ 64 := by
    rw [Int.mul_emod, hs s3, ← Int.mul_emod]
  have hL : (((((col + cy64) % 2 ^ 64 + s0 * seq % 2 ^ 64) % 2 ^ 64 +
      s2 * h % 2 ^ 64) % 2 ^ 64 + s3 * b % 2 ^ 64) % 2 ^ 64) =
      (col + cy64 + s0 * seq + s2 * h + s3 * b) % 2 ^ 64 := by
    simp only [emod_add_l, emod_add_r]
  have hR : (b * signedBits .w64 s3 + seq * signedBits .w64 s0 +
      h * signedBits .w64 s2 + (cy64 + col)) % 2 ^ 64 =
      (b * s3 + seq * s0 + h * s2 + (cy64 + col)) % 2 ^ 64 := by
    rw [Int.add_emod _ (cy64 + col), Int.add_emod _ (h * signedBits .w64 s2),
      Int.add_emod (b * signedBits .w64 s3), hs3, hs0, hs2,
      ← Int.add_emod (b * s3), ← Int.add_emod _ (h * s2), ← Int.add_emod _ (cy64 + col)]
  have hL2 : (base + ((col + cy64 + s0 * seq + s2 * h + s3 * b) % 2 ^ 64 * 2 % 2 ^ 64)) % 2 ^ 64 =
      (base + (col + cy64 + s0 * seq + s2 * h + s3 * b) * 2) % 2 ^ 64 := by
    rw [emod_add_r, Int.add_emod base, Int.mul_emod _ 2, Int.emod_emod, ← Int.mul_emod _ 2, ← Int.add_emod base]
  have hR2 : (base + (b * signedBits .w64 s3 + seq * signedBits .w64 s0 +
      h * signedBits .w64 s2 + (cy64 + col)) * 2) % 2 ^ 64 =
      (base + (b * s3 + seq * s0 + h * s2 + (cy64 + col)) * 2) % 2 ^ 64 := by
    rw [Int.add_emod base, Int.mul_emod _ 2, hR, ← Int.mul_emod _ 2, ← Int.add_emod base]
  rw [hL, hL2, hR2]
  congr 1; congr 1; ring

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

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

private theorem evalInt_mulLo64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .mulLo ⟨.s, .w64⟩) a b) = some ((x * y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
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
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Option.map_some, Option.some.injEq]
  have sx : toSigned .w32 x = x := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have sy : toSigned .w32 y = y := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  rw [sx, sy]
  exact Int.emod_eq_of_lt (mul_nonneg hx0 hy0) (by simp [Width.bits]; omega)

private theorem evalInt_mulHi_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .mulHi ⟨.u, .w32⟩) a b) = some (x * y / 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Width.bits, Option.map_some, Option.some.injEq]
  have h1 : 0 ≤ x * y / 2 ^ 32 := Int.ediv_nonneg (mul_nonneg hx0 hy0) (by decide)
  have h2 : x * y / 2 ^ 32 < 2 ^ 32 := Int.ediv_lt_of_lt_mul (by decide) (by nlinarith)
  exact Int.emod_eq_of_lt h1 h2

private theorem evalInt_shr_u32_any {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x s : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some s)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) (hs0 : 0 ≤ s) (hs1 : s < 32) :
    evalInt env M (.app2 (.shr ⟨.u, .w32⟩) a b) = some (x / 2 ^ s.toNat) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  rw [Nat.min_eq_left (by omega)]
  have hpos : (0 : ℤ) < 2 ^ s.toNat := by positivity
  have hge1 : (1 : ℤ) ≤ 2 ^ s.toNat := by omega
  have hlo : 0 ≤ x / 2 ^ s.toNat := Int.ediv_nonneg hx0 (le_of_lt hpos)
  have hhi : x / 2 ^ s.toNat < 2 ^ 32 :=
    Int.ediv_lt_of_lt_mul hpos (by nlinarith)
  exact Int.emod_eq_of_lt hlo hhi

private theorem evalInt_shl64_2 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shl ⟨.b, .w64⟩) a (.const 2)) = some ((x * 4) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  rfl

private theorem evalInt_shl64_1 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shl ⟨.b, .w64⟩) a (.const 1)) = some ((x * 2) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  rfl

private theorem evalInt_shr32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (bas : Basic) {k : ℕ} (hk : k < 32) (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shr ⟨bas, .w32⟩) a (.const (k : ℤ))) =
      some (((if bas = .s then toSigned .w32 x else x) / 2 ^ k) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.toNat_natCast, Nat.min_eq_left (by omega)]

private theorem evalInt_cvt_s32_s64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M (.app1 (.cvt true .w32 true .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    ne_eq, not_true_eq_false, and_false, Width.bits, Option.map_some, Option.some.injEq]
  have hx32 : x < 2 ^ 32 := by omega
  have hx64 : x < 2 ^ 64 := lt_trans hx32 (by decide)
  have hs : toSigned .w32 (x % 2 ^ 32) = x := by
    rw [Int.emod_eq_of_lt hx0 hx32]; dsimp [toSigned, Width.bits]; split_ifs <;> omega
  rw [hs, Int.emod_eq_of_lt hx0 hx64, Int.emod_eq_of_lt hx0 hx64]

private theorem evalInt_setp_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (c : Cmp) (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.setp c ⟨.s, .w32⟩) a b) =
      some (if c.eval (toSigned .w32 x) (toSigned .w32 y) then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Option.map_some, Option.some.injEq]

private theorem evalInt_setp_s64_zero {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm}
    (ha : evalInt env M a = some 0) :
    evalInt env M (.app2 (.setp .eq ⟨.s, .w64⟩) a (.const 0)) = some 1 := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Option.map_some, Option.some.injEq]
  have s0 : toSigned .w64 0 = 0 := by decide
  rw [s0]; rfl

private theorem evalInt_selp_true {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a b : SymTerm} {x : ℤ}
    (hc : evalInt env M c = some 1) (ha : evalInt env M a = some x) :
    evalInt env M (.app3 .selp c a b) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt hc, Option.bind_some, ↓reduceIte]
  exact ha

private theorem evalInt_selp_false {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a b : SymTerm} {y : ℤ}
    (hc : evalInt env M c = some 0) (hb : evalInt env M b = some y) :
    evalInt env M (.app3 .selp c a b) = some y := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt hc, Option.bind_some,
    Val.int.injEq, zero_ne_one, ↓reduceIte]
  exact hb

private theorem evalInt_and_mask_low4 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {t : Nat}
    (ha : evalInt env M a = some (t : ℤ)) (ht : t < 256) :
    evalInt env M (.app2 (.ibin .and ⟨.b, .w32⟩) a (.const 4294967280)) = some (((t / 16) * 16 : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, bitsOf,
    reduceCtorEq, ↓reduceIte, Width.bits, Option.map_some, Option.some.injEq]
  have h1 : ((t : ℤ) % 2 ^ 32).toNat = t := by
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg t) (by omega)]; exact Int.toNat_natCast t
  have h2 : ((4294967280 : ℤ) % 2 ^ 32).toNat = 4294967280 := by decide
  rw [h1, h2, nat_and_mask_low4_lt256 t ht]
  exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem evalInt_fastDivmod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {dTerm mTerm sTerm nTerm : SymTerm} {d m s n : ℤ}
    (hd : evalInt env M dTerm = some d)
    (hm : evalInt env M mTerm = some m)
    (hs : evalInt env M sTerm = some s)
    (hn : evalInt env M nTerm = some n)
    (hfdm : 0 < d ∧ d < 2 ^ 31 ∧ 0 ≤ m ∧ m < 2 ^ 32 ∧ 0 ≤ s ∧ s < 32 ∧
      (d = 1 ∨ (d ≤ 2 ^ (s.toNat + 1) ∧ (2 ^ (32 + s.toNat) + d - 1) / d = m)))
    (hn0 : 0 ≤ n) (hnl : n < 2 ^ 31) :
    evalInt env M
      (.app3 .selp (.app2 (.setp .eq ⟨.s, .w32⟩) dTerm (.const 1))
        nTerm
        (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .mulHi ⟨.u, .w32⟩) nTerm mTerm) sTerm)) =
      some (n / d) := by
  obtain ⟨hd0, hdl, hm0, hml, hs0, hsl, hdiv⟩ := hfdm
  have hcmp := evalInt_setp_s32 .eq hd (evalInt_const env M 1)
  have sd : toSigned .w32 d = d := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have s1 : toSigned .w32 1 = 1 := by decide
  rw [sd, s1] at hcmp
  by_cases hd1 : d = 1
  · have hcmp1 : evalInt env M (.app2 (.setp .eq ⟨.s, .w32⟩) dTerm (.const 1)) = some 1 := by
      simpa [Cmp.eval, hd1] using hcmp
    rw [evalInt_selp_true hcmp1 hn, hd1, Int.ediv_one]
  · have hcmp0 : evalInt env M (.app2 (.setp .eq ⟨.s, .w32⟩) dTerm (.const 1)) = some 0 := by
      simpa [Cmp.eval, hd1] using hcmp
    obtain ⟨hd_le, hm_eq⟩ := hdiv.resolve_left hd1
    have hmul := evalInt_mulHi_u32 hn hm hn0 (by omega) hm0 hml
    have hmul_lt : n * m / 2 ^ 32 < 2 ^ 32 := Int.ediv_lt_of_lt_mul (by decide) (by nlinarith)
    have hshr := evalInt_shr_u32_any hmul hs
      (Int.ediv_nonneg (mul_nonneg hn0 hm0) (by decide)) hmul_lt hs0 hsl
    have hlo : (2 : ℤ) ^ (32 + s.toNat) ≤ d * m := by
      rw [← hm_eq]
      have hr := Int.emod_add_mul_ediv (2 ^ (32 + s.toNat) + d - 1) d
      have hr_lt := Int.emod_lt_of_pos (2 ^ (32 + s.toNat) + d - 1) hd0
      linarith
    have hhi : d * m < (2 : ℤ) ^ (32 + s.toNat) + (2 : ℤ) ^ (s.toNat + 1) := by
      rw [← hm_eq]
      have hr := Int.emod_add_mul_ediv (2 ^ (32 + s.toNat) + d - 1) d
      have hr_nn := Int.emod_nonneg (2 ^ (32 + s.toNat) + d - 1) (ne_of_gt hd0)
      linarith
    have hquot : n * m / 2 ^ 32 / 2 ^ s.toNat = n / d :=
      fastDivmod_umulhi_shr_eq_div hn0 hnl hd0 hlo hhi
    rw [evalInt_selp_false hcmp0 hshr, hquot]

/-! ## 3. Launch Precondition Extraction & Output-Cell Bridge -/

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hgx_of_b  : ∀ _ : Fin sz.B, (L.nctaid.x : ℤ) = (paramInt L 80 .w32 * (sz.H : ℤ) + 15) / 16
  hgy       : (L.nctaid.y : ℤ) = ((sz.Dv : ℤ) + 63) / 64
  hgz       : L.nctaid.z = sz.B
  hB_eq     : paramInt L 0 .w32 = (sz.B : ℤ)
  hB_lt     : (sz.B : ℤ) < 2 ^ 31
  hH_eq     : paramInt L 88 .w32 = (sz.H : ℤ)
  hH_lt     : (sz.H : ℤ) < 2 ^ 31
  hDv_eq    : paramInt L 20 .w32 = (sz.Dv : ℤ)
  hDv_lt    : (sz.Dv : ℤ) < 2 ^ 31
  hDv_mod4  : sz.Dv % 4 = 0
  hseq_eq   : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 80 .w32 ∧ paramInt L 80 .w32 < 2 ^ 31
  h176_of_b : ∀ _ : Fin sz.B, paramInt L 176 .w32 = paramInt L 80 .w32
  hml_of_b  : ∀ _ : Fin sz.B, paramInt L 80 .w32 * (sz.H : ℤ) < 2 ^ 31
  hfdm_of_b : ∀ b : Fin sz.B, 0 < (sz.seqlen_q b : ℤ) →
    0 < paramInt L 176 .w32 ∧ paramInt L 176 .w32 < 2 ^ 31 ∧
    0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 32 ∧
    0 ≤ paramInt L 184 .w32 ∧ paramInt L 184 .w32 < 32 ∧
    (paramInt L 176 .w32 = 1 ∨
      (paramInt L 176 .w32 ≤ 2 ^ ((paramInt L 184 .w32).toNat + 1) ∧
        (2 ^ (32 + (paramInt L 184 .w32).toNat) + paramInt L 176 .w32 - 1) / paramInt L 176 .w32 =
          paramInt L 180 .w32))
  hload_120 : MemRead.load L.param 120 .w64 = some (.int (paramInt L 120 .w64))
  hload_128 : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hload_136 : MemRead.load L.param 136 .w64 = some (.int (paramInt L 136 .w64))
  hload_144 : MemRead.load L.param 144 .w64 = some (.int (paramInt L 144 .w64))
  hload_152 : MemRead.load L.param 152 .w64 = some (.int (paramInt L 152 .w64))
  hload_160 : MemRead.load L.param 160 .w64 = some (.int (paramInt L 160 .w64))
  hload_168 : MemRead.load L.param 168 .w64 = some (.int (paramInt L 168 .w64))
  hload_224 : MemRead.load L.param 224 .w64 = some (.int 0)

private theorem cuda_param_facts {L : Launch 𝕜}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (nm : String) (off : Nat) (ty : SrcType) (w : Width)
    (hb : binding nm = some (.param (params[0]'(by decide)).name off ty))
    (hw : ty.ptxWidth = some w) (hnf : ∀ fmt, ty ≠ .float fmt) :
    MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
    MemRead.intAt? L.param off w = some (paramInt L off w) ∧
    0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  have hp0 : params[0]'(by decide) ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.head _
  have h := hC.2.2.2.2 nm _ off ty hb (params[0]'(by decide)) hp0 rfl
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

private theorem lit0_toString : (Layout.Expr.lit 0).toString = "0" := by decide
private theorem lit1_toString : (Layout.Expr.lit 1).toString = "1" := by decide
private theorem lit2_toString : (Layout.Expr.lit 2).toString = "2" := by decide
private theorem lit3_toString : (Layout.Expr.lit 3).toString = "3" := by decide
private theorem expr_get_lit0 (s : String) : (Layout.Expr.get (.var s) (.lit 0)).toString = s ++ "[0]" := by
  rw [expr_get_var_toString, lit0_toString]; simp [String.append_assoc]
private theorem expr_get_lit1 (s : String) : (Layout.Expr.get (.var s) (.lit 1)).toString = s ++ "[1]" := by
  rw [expr_get_var_toString, lit1_toString]; simp [String.append_assoc]
private theorem expr_get_lit2 (s : String) : (Layout.Expr.get (.var s) (.lit 2)).toString = s ++ "[2]" := by
  rw [expr_get_var_toString, lit2_toString]; simp [String.append_assoc]
private theorem expr_get_lit3 (s : String) : (Layout.Expr.get (.var s) (.lit 3)).toString = s ++ "[3]" := by
  rw [expr_get_var_toString, lit3_toString]; simp [String.append_assoc]

set_option maxHeartbeats 4000000 in
private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (h224 : MemRead.load L.param 224 .w64 = some (.int 0))
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  have hp0   := cuda_param_facts hC "params.b" 0 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp20  := cuda_param_facts hC "params.shape_O_partial[1]" 20 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp80  := cuda_param_facts hC "params.shape_LSE_partial[0]" 80 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp88  := cuda_param_facts hC "params.shape_LSE_partial[2]" 88 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp120 := cuda_param_facts hC "params.ptr_O" 120 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp128 := cuda_param_facts hC "params.stride_O[0]" 128 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp136 := cuda_param_facts hC "params.stride_O[2]" 136 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp144 := cuda_param_facts hC "params.stride_O[3]" 144 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp152 := cuda_param_facts hC "params.ptr_LSE" 152 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp160 := cuda_param_facts hC "params.stride_LSE[1]" 160 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp168 := cuda_param_facts hC "params.stride_LSE[2]" 168 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp176 := cuda_param_facts hC "params.seqlen_divmod.divisor" 176 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp180 := cuda_param_facts hC "params.seqlen_divmod.multiplier" 180 (.int .w32 false) .w32 rfl rfl (fun _ h => nomatch h)
  have hp184 := cuda_param_facts hC "params.seqlen_divmod.shift_right" 184 (.int .w32 false) .w32 rfl rfl (fun _ h => nomatch h)
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, FlashAttnFwdCombine_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨hspec_pre, hlower⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hlower
  rcases hlower with ⟨_, _, hv_seq, _, hv_B, hv_H, hv_Dv, hv_d4, _, _, _,
    _, _, _, _, _, _, _, _, _, _,
    _, _, _, hv_div, hv_fdm, hv_ml, _, _, hv_g, _, _, _⟩
  have hB_sb : signedBits .w32 (paramInt L 0 .w32) = (sz.B : ℤ) := by
    have h := hv_B ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp0.2.1] at h
    exact h
  have hB_lt : (sz.B : ℤ) < 2 ^ 31 := by have := hspec_pre.1; omega
  have hB_eq : paramInt L 0 .w32 = (sz.B : ℤ) := by
    have h1 := hp0.2.2.1; have h2 := hp0.2.2.2
    dsimp [signedBits, Width.bits] at hB_sb h2; split_ifs at hB_sb <;> omega
  have hH_sb : signedBits .w32 (paramInt L 88 .w32) = (sz.H : ℤ) := by
    have h := hv_H ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp88.2.1] at h
    exact h
  have hH_eq_lt : paramInt L 88 .w32 = (sz.H : ℤ) ∧ (sz.H : ℤ) < 2 ^ 31 := by
    have h1 := hp88.2.2.1; have h2 := hp88.2.2.2
    dsimp [signedBits, Width.bits] at hH_sb h2; split_ifs at hH_sb <;> omega
  have hDv_sb : signedBits .w32 (paramInt L 20 .w32) = (sz.Dv : ℤ) := by
    have h := hv_Dv ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp20.2.1] at h
    exact h
  have hDv_eq_lt : paramInt L 20 .w32 = (sz.Dv : ℤ) ∧ (sz.Dv : ℤ) < 2 ^ 31 := by
    have h1 := hp20.2.2.1; have h2 := hp20.2.2.2
    dsimp [signedBits, Width.bits] at hDv_sb h2; split_ifs at hDv_sb <;> omega
  have hDv_mod4 : sz.Dv % 4 = 0 := by
    have h := hv_d4 ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp20.2.1, hDv_sb] at h
    omega
  have hdiv_s : signedBits .w32 (paramInt L 176 .w32) = signedBits .w32 (paramInt L 80 .w32) := by
    have h := hv_div ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp80.2.1, hp176.2.1] at h
    exact h
  have hml_s : signedBits .w32 (paramInt L 80 .w32) * (sz.H : ℤ) < 2 ^ 31 := by
    have h := hv_ml ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp80.2.1, hp88.2.1, hH_sb] at h
    exact h
  have hseq_eq : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 80 .w32 ∧ paramInt L 80 .w32 < 2 ^ 31 := by
    intro b
    have h := hv_seq ⟨b, ()⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp80.2.1] at h
    have h1 := hp80.2.2.1; have h2 := hp80.2.2.2
    dsimp [signedBits, Width.bits] at h h2; split_ifs at h <;> omega
  have h176_of_b : ∀ _ : Fin sz.B, paramInt L 176 .w32 = paramInt L 80 .w32 := by
    intro b
    have h80_lt := (hseq_eq b).2
    have h80_sb : signedBits .w32 (paramInt L 80 .w32) = paramInt L 80 .w32 := by
      have h1 := hp80.2.2.1; dsimp [signedBits, Width.bits]; split_ifs <;> omega
    have h176_sb : signedBits .w32 (paramInt L 176 .w32) = paramInt L 80 .w32 := by rw [hdiv_s, h80_sb]
    have h1 := hp176.2.2.1; have h2 := hp176.2.2.2; have h80_0 := hp80.2.2.1
    dsimp [signedBits, Width.bits] at h176_sb h2; split_ifs at h176_sb <;> omega
  have hml_of_b : ∀ _ : Fin sz.B, paramInt L 80 .w32 * (sz.H : ℤ) < 2 ^ 31 := by
    intro b
    have h80_lt := (hseq_eq b).2
    have h80_sb : signedBits .w32 (paramInt L 80 .w32) = paramInt L 80 .w32 := by
      have h1 := hp80.2.2.1; dsimp [signedBits, Width.bits]; split_ifs <;> omega
    rwa [h80_sb] at hml_s
  have hgx_raw : (L.nctaid.x : ℤ) = (signedBits .w32 (paramInt L 80 .w32) * (sz.H : ℤ) + 16 - 1).tdiv 16 := by
    have hx := hv_g ⟨⟨0, by decide⟩, ()⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp80.2.1, hp88.2.1, hH_sb] at hx
    exact hx
  have hgy : (L.nctaid.y : ℤ) = ((sz.Dv : ℤ) + 63) / 64 := by
    have hy := hv_g ⟨⟨1, by decide⟩, ()⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp20.2.1, hDv_sb] at hy
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at hy
    omega
  have hgz : L.nctaid.z = sz.B := by
    have hz := hv_g ⟨⟨2, by decide⟩, ()⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp0.2.1, hB_sb] at hz
    omega
  have hgx_of_b : ∀ _ : Fin sz.B, (L.nctaid.x : ℤ) = (paramInt L 80 .w32 * (sz.H : ℤ) + 15) / 16 := by
    intro b
    have h80_lt := (hseq_eq b).2
    have h80_0 := hp80.2.2.1
    have h80_sb : signedBits .w32 (paramInt L 80 .w32) = paramInt L 80 .w32 := by
      dsimp [signedBits, Width.bits]; split_ifs <;> omega
    have h := hgx_raw
    rw [h80_sb] at h
    have hnn : 0 ≤ paramInt L 80 .w32 * (sz.H : ℤ) + 16 - 1 := by nlinarith
    rw [Int.tdiv_eq_ediv_of_nonneg hnn] at h
    omega
  have hfdm_of_b : ∀ b : Fin sz.B, 0 < (sz.seqlen_q b : ℤ) →
      0 < paramInt L 176 .w32 ∧ paramInt L 176 .w32 < 2 ^ 31 ∧
      0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 32 ∧
      0 ≤ paramInt L 184 .w32 ∧ paramInt L 184 .w32 < 32 ∧
      (paramInt L 176 .w32 = 1 ∨
        (paramInt L 176 .w32 ≤ 2 ^ ((paramInt L 184 .w32).toNat + 1) ∧
          (2 ^ (32 + (paramInt L 184 .w32).toNat) + paramInt L 176 .w32 - 1) / paramInt L 176 .w32 =
            paramInt L 180 .w32)) := by
    intro b hpos
    have h176_eq := h176_of_b b
    have h80_eq := (hseq_eq b).1
    have h80_lt := (hseq_eq b).2
    have h176_lt : paramInt L 176 .w32 < 2 ^ 31 := by omega
    have h176_pos : 0 < paramInt L 176 .w32 := by omega
    have hsb176 : signedBits .w32 (paramInt L 176 .w32) = paramInt L 176 .w32 := by
      dsimp [signedBits, Width.bits]; split_ifs <;> omega
    have hfdm := hv_fdm ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, Layout.Expr.fastDivmod,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp176.2.1, hp180.2.1, hp184.2.1, hsb176] at hfdm
    by_cases h1 : paramInt L 176 .w32 = 1
    · have hle1 : paramInt L 176 .w32 ≤ 1 := by omega
      simp only [hle1, ↓reduceIte] at hfdm
      rcases hfdm with hfdm | ⟨_, hc, _⟩
      · have hs0_eq : paramInt L 184 .w32 = 0 := by
          split_ifs at hfdm <;>
            first | omega | (injection hfdm with h; injection h with h; exact absurd h (by decide))
        exact ⟨h176_pos, h176_lt, hp180.2.2.1, hp180.2.2.2, hp184.2.2.1, by omega, Or.inl h1⟩
      · split_ifs at hc <;> cases hc
    · have hnle1 : ¬ (paramInt L 176 .w32 ≤ 1) := by omega
      have hs0 := hp184.2.2.1
      have hnn1 : 0 ≤ paramInt L 184 .w32 + 1 := by omega
      have hnn32 : 0 ≤ 32 + paramInt L 184 .w32 := by omega
      have hto1 : (paramInt L 184 .w32 + 1).toNat = (paramInt L 184 .w32).toNat + 1 := by omega
      have hto32 : (32 + paramInt L 184 .w32).toNat = 32 + (paramInt L 184 .w32).toNat := by omega
      have h176_ne0 : paramInt L 176 .w32 ≠ 0 := by omega
      simp only [hnle1, ↓reduceIte, hs0, hnn1, hnn32, hto1, hto32, h176_ne0, Option.bind_some] at hfdm
      rcases hfdm with hfdm | ⟨_, hc, _⟩
      swap
      · split_ifs at hc <;> simp only [Option.bind_some, Option.some.injEq, one_ne_zero, zero_ne_one, ↓reduceIte, reduceCtorEq] at hc
      have hall : (2 : ℤ) ^ (paramInt L 184 .w32).toNat < paramInt L 176 .w32 ∧
          paramInt L 176 .w32 ≤ 2 ^ ((paramInt L 184 .w32).toNat + 1) ∧
          paramInt L 180 .w32 =
            ((2 : ℤ) ^ (32 + (paramInt L 184 .w32).toNat) + paramInt L 176 .w32 - 1).tdiv (paramInt L 176 .w32) := by
        by_cases hlt1 : (2 : ℤ) ^ (paramInt L 184 .w32).toNat < paramInt L 176 .w32
        · simp only [hlt1, ↓reduceIte, one_ne_zero, not_false_eq_true, Option.bind_some] at hfdm
          by_cases hle2 : paramInt L 176 .w32 ≤ 2 ^ ((paramInt L 184 .w32).toNat + 1)
          · simp only [hle2, ↓reduceIte, one_ne_zero, not_false_eq_true, Option.bind_some] at hfdm
            by_cases heq3 : paramInt L 180 .w32 =
                ((2 : ℤ) ^ (32 + (paramInt L 184 .w32).toNat) + paramInt L 176 .w32 - 1).tdiv (paramInt L 176 .w32)
            · exact ⟨hlt1, hle2, heq3⟩
            · simp [heq3] at hfdm
          · simp [hle2] at hfdm
        · simp [hlt1] at hfdm
      have hs_lt32 : paramInt L 184 .w32 < 32 := by
        by_contra hge
        have hge31 : 31 ≤ (paramInt L 184 .w32).toNat := by omega
        have hpow : (2 : ℤ) ^ 31 ≤ (2 : ℤ) ^ (paramInt L 184 .w32).toNat := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hge31
        omega
      have hdiv_eq : ((2 : ℤ) ^ (32 + (paramInt L 184 .w32).toNat) + paramInt L 176 .w32 - 1) / paramInt L 176 .w32 =
          paramInt L 180 .w32 := by
        have hnum_nn : 0 ≤ (2 : ℤ) ^ (32 + (paramInt L 184 .w32).toNat) + paramInt L 176 .w32 - 1 := by
          have : (0 : ℤ) < 2 ^ (32 + (paramInt L 184 .w32).toNat) := by positivity
          omega
        rw [← Int.tdiv_eq_ediv_of_nonneg hnum_nn]
        exact hall.2.2.symm
      exact ⟨h176_pos, h176_lt, hp180.2.2.1, hp180.2.2.2, hp184.2.2.1, hs_lt32, Or.inr ⟨hall.2.1, hdiv_eq⟩⟩
  exact ⟨hgx_of_b, hgy, hgz, hB_eq, hB_lt, hH_eq_lt.1, hH_eq_lt.2, hDv_eq_lt.1, hDv_eq_lt.2,
    hDv_mod4, hseq_eq, h176_of_b, hml_of_b, hfdm_of_b,
    hp120.1, hp128.1, hp136.1, hp144.1, hp152.1, hp160.1, hp168.1, h224⟩

private theorem outputCell_lse {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (b h row : ℕ) (hb : b < sz.B) (hh : h < sz.H) (hrow : row < sz.seqlen_q ⟨b, hb⟩) :
    let aZ : ℤ := paramInt L 152 .w64 +
      ((b : ℤ) * signedBits .w64 (paramInt L 168 .w64) +
       (row : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 160 .w64)) * 4
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ aZ .w32 := by
  intro aZ
  have hint152 : MemRead.intAt? L.param 152 .w64 = some (paramInt L 152 .w64) := by simp [MemRead.intAt?, F.hload_152]
  have hint160 : MemRead.intAt? L.param 160 .w64 = some (paramInt L 160 .w64) := by simp [MemRead.intAt?, F.hload_160]
  have hint168 : MemRead.intAt? L.param 168 .w64 = some (paramInt L 168 .w64) := by simp [MemRead.intAt?, F.hload_168]
  have hint224 : MemRead.intAt? L.param 224 .w64 = some 0 := by simp [MemRead.intAt?, F.hload_224]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.head _), _, rfl,
    ⟨⟨b, hb⟩, ⟨h, hh⟩, ⟨row, hrow⟩, ()⟩, .float .fp32, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, FlashAttnFwdCombine_spec, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Option.isSome_some, beq_self_eq_true, params, binding,
    hint152, hint160, hint168, hint224]

private theorem outputCell_o {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (b row h d : ℕ) (hb : b < sz.B) (hrow : row < sz.seqlen_q ⟨b, hb⟩) (hh : h < sz.H) (hd : d < sz.Dv) :
    let aZ : ℤ := paramInt L 120 .w64 +
      ((b : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
       (row : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
       (h : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (d : ℤ)) * 2
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ aZ .w16 := by
  intro aZ
  have hint120 : MemRead.intAt? L.param 120 .w64 = some (paramInt L 120 .w64) := by simp [MemRead.intAt?, F.hload_120]
  have hint128 : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64) := by simp [MemRead.intAt?, F.hload_128]
  have hint136 : MemRead.intAt? L.param 136 .w64 = some (paramInt L 136 .w64) := by simp [MemRead.intAt?, F.hload_136]
  have hint144 : MemRead.intAt? L.param 144 .w64 = some (paramInt L 144 .w64) := by simp [MemRead.intAt?, F.hload_144]
  have hint224 : MemRead.intAt? L.param 224 .w64 = some 0 := by simp [MemRead.intAt?, F.hload_224]
  refine ⟨_, rfl, _, List.Mem.head _, _, rfl,
    ⟨⟨b, hb⟩, ⟨row, hrow⟩, ⟨h, hh⟩, ⟨d, hd⟩, ()⟩, .float .bf16, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, FlashAttnFwdCombine_spec, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Option.isSome_some, beq_self_eq_true, params, binding,
    hint120, hint128, hint136, hint144, hint224]

private theorem outputCell_inMem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hvim : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    {a : ℤ} {w : Width}
    (hoc : OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ a w) :
    0 ≤ a ∧ a + (w.bytes : ℤ) ≤ 2 ^ 64 := by
  rcases hoc with ⟨layout, hlay, view, hv, fl, hfl, idx, target, hev, htw⟩
  exact (hvim layout hlay).2 view hv fl hfl idx a target w hev htw

/-- Every global write in `FlashAttnFwdCombine` (`46a49a9973`) is a 32-bit write landing
inside either an `fp32` `LSE` `OutputCell` or two adjacent `bf16` `O` `OutputCell`s. -/
private def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  w = .w32 ∧
  ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (b : ℤ) .w32 ∨
    (OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (b : ℤ) .w16 ∧
     OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ((b : ℤ) + 2) .w16)

/-! ## 4. Exact Evaluation of Static Assumptions & All 3 Store Sites -/

private theorem eval_all_ops {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (cid : Dim3) (t : ℕ)
    (hcx_lt : cid.x < L.nctaid.x) (hcy_lt : cid.y < L.nctaid.y) (hcz_lt : cid.z < L.nctaid.z)
    (ht : t < 256)
    (env : Var → Option ℤ)
    (htx : env (.sreg .tidX) = some (t : ℤ))
    (hcx : env (.sreg .ctaidX) = some (cid.x : ℤ))
    (hcy : env (.sreg .ctaidY) = some (cid.y : ℤ))
    (hcz : env (.sreg .ctaidZ) = some (cid.z : ℤ))
    (hnx : env (.sreg .nctaidX) = some (L.nctaid.x : ℤ))
    (hny : env (.sreg .nctaidY) = some (L.nctaid.y : ℤ))
    (hnz : env (.sreg .nctaidZ) = some (L.nctaid.z : ℤ))
    (hp20  : env (.param 20 .w32)  = some (paramInt L 20 .w32))
    (hp80  : env (.param 80 .w32)  = some (paramInt L 80 .w32))
    (hp88  : env (.param 88 .w32)  = some (paramInt L 88 .w32))
    (hp120 : env (.param 120 .w64) = some (paramInt L 120 .w64))
    (hp128 : env (.param 128 .w64) = some (paramInt L 128 .w64))
    (hp136 : env (.param 136 .w64) = some (paramInt L 136 .w64))
    (hp144 : env (.param 144 .w64) = some (paramInt L 144 .w64))
    (hp152 : env (.param 152 .w64) = some (paramInt L 152 .w64))
    (hp160 : env (.param 160 .w64) = some (paramInt L 160 .w64))
    (hp168 : env (.param 168 .w64) = some (paramInt L 168 .w64))
    (hp176 : env (.param 176 .w32) = some (paramInt L 176 .w32))
    (hp180 : env (.param 180 .w32) = some (paramInt L 180 .w32))
    (hp184 : env (.param 184 .w32) = some (paramInt L 184 .w32))
    (hp216 : env (.param 216 .w64) = some 0)
    (hp224 : env (.param 224 .w64) = some 0)
    (hp232 : env (.param 232 .w64) = some 0) :
    let bF : Fin sz.B := ⟨cid.z, F.hgz ▸ hcz_lt⟩
    let row : ℕ := cid.x * 16 + t / 16
    let col : ℕ := (t % 16) * 4
    let seq : ℕ := sz.seqlen_q bF
    (∀ p ∈ fixedAssumes, p.1.eval env = some (if p.2 then 1 else 0)) ∧
    semGuard.eval env = some 0 ∧
    lseGuard.eval env = some (if t % 16 = 0 ∧ row < sz.H * seq then 1 else 0) ∧
    (row < sz.H * seq →
      lseAddr.eval env =
        some ((paramInt L 152 .w64 +
          ((cid.z : ℤ) * signedBits .w64 (paramInt L 168 .w64) +
           ((row % seq : ℕ) : ℤ) +
           ((row / seq : ℕ) : ℤ) * signedBits .w64 (paramInt L 160 .w64)) * 4) % 2 ^ 64)) ∧
    oGuard.eval env = some (if row < sz.H * seq ∧ cid.y * 64 + col < sz.Dv then 1 else 0) ∧
    (row < sz.H * seq →
      oAddr.eval env =
        some ((paramInt L 120 .w64 +
          ((cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
           ((row % seq : ℕ) : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
           ((row / seq : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
           ((cid.y * 64 + col : ℕ) : ℤ)) * 2) % 2 ^ 64)) := by
  intro bF row col seq
  let venv : Var → Option (Val 𝕜) := fun v => (env v).map Val.int
  have hcz_b : cid.z < sz.B := F.hgz ▸ hcz_lt
  have hseq_eq : (seq : ℤ) = paramInt L 80 .w32 := (F.hseq_eq bF).1
  have hseq_lt : (seq : ℤ) < 2 ^ 31 := hseq_eq ▸ (F.hseq_eq bF).2
  have h176_eq : paramInt L 176 .w32 = (seq : ℤ) := by rw [F.h176_of_b bF, hseq_eq]
  have hml_lt : (sz.H : ℤ) * (seq : ℤ) < 2 ^ 31 := by
    have := F.hml_of_b bF; rw [← hseq_eq] at this; linarith
  have hgx_eq : (L.nctaid.x : ℤ) = ((sz.H : ℤ) * (seq : ℤ) + 15) / 16 := by
    have := F.hgx_of_b bF; rw [← hseq_eq] at this; rw [this]; congr 1; ring
  have hcx_b : (cid.x : ℤ) * 16 < (sz.H : ℤ) * (seq : ℤ) := by
    have hlt : (cid.x : ℤ) < ((sz.H : ℤ) * (seq : ℤ) + 15) / 16 := by rw [← hgx_eq]; exact_mod_cast hcx_lt
    omega
  have hrow_lt31 : (row : ℤ) < 2 ^ 31 := by
    dsimp only [row]; push_cast; omega
  have hcy_b : cid.y * 64 < sz.Dv := by
    have hlt : (cid.y : ℤ) < ((sz.Dv : ℤ) + 63) / 64 := by rw [← F.hgy]; exact_mod_cast hcy_lt
    omega
  have hH_lt := F.hH_lt
  have hDv_lt := F.hDv_lt
  have hB_lt := F.hB_lt
  have htid_ev : evalInt venv M₀ (.var (.sreg .tidX)) = some (t : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, htx]
  have hcx_ev  : evalInt venv M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hcx]
  have hcy_ev  : evalInt venv M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hcy]
  have hcz_ev  : evalInt venv M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hcz]
  have hnx_ev  : evalInt venv M₀ (.var (.sreg .nctaidX)) = some (L.nctaid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hnx]
  have hny_ev  : evalInt venv M₀ (.var (.sreg .nctaidY)) = some (L.nctaid.y : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hny]
  have hnz_ev  : evalInt venv M₀ (.var (.sreg .nctaidZ)) = some (L.nctaid.z : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hnz]
  have hp20_ev  : evalInt venv M₀ (.var (.param 20 .w32))  = some (sz.Dv : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hp20, F.hDv_eq]
  have hp80_ev  : evalInt venv M₀ (.var (.param 80 .w32))  = some (seq : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hp80, ← hseq_eq]
  have hp88_ev  : evalInt venv M₀ (.var (.param 88 .w32))  = some (sz.H : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hp88, F.hH_eq]
  have hp120_ev : evalInt venv M₀ (.var (.param 120 .w64)) = some (paramInt L 120 .w64) := by simp [evalInt, SymTerm.evalVal, venv, hp120]
  have hp128_ev : evalInt venv M₀ (.var (.param 128 .w64)) = some (paramInt L 128 .w64) := by simp [evalInt, SymTerm.evalVal, venv, hp128]
  have hp136_ev : evalInt venv M₀ (.var (.param 136 .w64)) = some (paramInt L 136 .w64) := by simp [evalInt, SymTerm.evalVal, venv, hp136]
  have hp144_ev : evalInt venv M₀ (.var (.param 144 .w64)) = some (paramInt L 144 .w64) := by simp [evalInt, SymTerm.evalVal, venv, hp144]
  have hp152_ev : evalInt venv M₀ (.var (.param 152 .w64)) = some (paramInt L 152 .w64) := by simp [evalInt, SymTerm.evalVal, venv, hp152]
  have hp160_ev : evalInt venv M₀ (.var (.param 160 .w64)) = some (paramInt L 160 .w64) := by simp [evalInt, SymTerm.evalVal, venv, hp160]
  have hp168_ev : evalInt venv M₀ (.var (.param 168 .w64)) = some (paramInt L 168 .w64) := by simp [evalInt, SymTerm.evalVal, venv, hp168]
  have hp176_ev : evalInt venv M₀ (.var (.param 176 .w32)) = some (seq : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hp176, h176_eq]
  have hp180_ev : evalInt venv M₀ (.var (.param 180 .w32)) = some (paramInt L 180 .w32) := by simp [evalInt, SymTerm.evalVal, venv, hp180]
  have hp184_ev : evalInt venv M₀ (.var (.param 184 .w32)) = some (paramInt L 184 .w32) := by simp [evalInt, SymTerm.evalVal, venv, hp184]
  have hp216_ev : evalInt venv M₀ (.var (.param 216 .w64)) = some 0 := by simp [evalInt, SymTerm.evalVal, venv, hp216]
  have hp224_ev : evalInt venv M₀ (.var (.param 224 .w64)) = some 0 := by simp [evalInt, SymTerm.evalVal, venv, hp224]
  have hp232_ev : evalInt venv M₀ (.var (.param 232 .w64)) = some 0 := by simp [evalInt, SymTerm.evalVal, venv, hp232]
  have htRowDiv_ev : evalInt venv M₀ tRowDiv = some (t : ℤ) := by
    unfold tRowDiv
    have h1 : evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 31)) = some 0 := by
      change evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const ((31 : ℕ) : ℤ))) = some 0
      rw [evalInt_shr32 (bas := .s) (k := 31) (by decide) htid_ev]
      congr 1; dsimp [toSigned, Width.bits]; split_ifs <;> omega
    have h2 : evalInt venv M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 31)) (.const 28)) = some 0 := by
      change evalInt venv M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 31)) (.const ((28 : ℕ) : ℤ))) = some 0
      rw [evalInt_shr32 (bas := .u) (k := 28) (by decide) h1]; rfl
    rw [evalInt_add32 htid_ev h2]; congr 1; omega
  have htRow_ev : evalInt venv M₀ tRow = some (row : ℤ) := by
    unfold tRow
    have hsh : evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 4)) = some ((cid.x * 16 : ℕ) : ℤ) := by
      change evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const ((4 : ℕ) : ℤ))) = _
      rw [evalInt_shl32 (bas := .b) (k := 4) (by decide) hcx_ev]; congr 1; push_cast; omega
    have hshr : evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) tRowDiv (.const 4)) = some ((t / 16 : ℕ) : ℤ) := by
      change evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) tRowDiv (.const ((4 : ℕ) : ℤ))) = _
      rw [evalInt_shr32 (bas := .s) (k := 4) (by decide) htRowDiv_ev]
      congr 1; dsimp [toSigned, Width.bits]; split_ifs <;> omega
    rw [evalInt_add32 hsh hshr]; congr 1; dsimp only [row]; push_cast; omega
  have htColMod_ev : evalInt venv M₀ tColMod = some ((t % 16 : ℕ) : ℤ) := by
    unfold tColMod
    have hand := evalInt_and_mask_low4 htRowDiv_ev ht
    rw [evalInt_sub32 htid_ev hand]; congr 1; push_cast; omega
  have htCol4_ev : evalInt venv M₀ tCol4 = some (col : ℤ) := by
    unfold tCol4
    change evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) tColMod (.const ((2 : ℕ) : ℤ))) = _
    rw [evalInt_shl32 (bas := .b) (k := 2) (by decide) htColMod_ev]
    congr 1; dsimp only [col]; push_cast; omega
  have htLimit_ev : evalInt venv M₀ tLimit = some ((sz.H * seq : ℕ) : ℤ) := by
    unfold tLimit
    rw [evalInt_mulLo32 hp88_ev hp80_ev (by omega) (by omega) (by omega) (by omega) (by omega)]
    push_cast; rfl
  have hHead_ev : row < sz.H * seq → evalInt venv M₀ tHead = some ((row / seq : ℕ) : ℤ) := by
    intro hlt
    have hseq_pos : 0 < (seq : ℤ) := by
      have : seq ≠ 0 := fun h0 => by rw [h0] at hlt; simp at hlt
      omega
    have hfdm := F.hfdm_of_b bF hseq_pos
    rw [h176_eq] at hfdm
    unfold tHead
    rw [evalInt_fastDivmod hp176_ev hp180_ev hp184_ev htRow_ev hfdm (by omega) hrow_lt31]
    exact congrArg some (Int.natCast_ediv row seq).symm
  have hSeq_ev : row < sz.H * seq → evalInt venv M₀ tSeq = some ((row % seq : ℕ) : ℤ) := by
    intro hlt
    have hh_ev := hHead_ev hlt
    have hseq_pos : 0 < seq := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hlt; simp at hlt
    have hq_lt : row / seq < sz.H := (Nat.div_lt_iff_lt_mul hseq_pos).mpr (by simpa [Nat.mul_comm] using hlt)
    have hmul_le : (seq : ℤ) * ((row / seq : ℕ) : ℤ) ≤ (row : ℤ) := by exact_mod_cast Nat.mul_div_le row seq
    have hmul_lt : (seq : ℤ) * ((row / seq : ℕ) : ℤ) < 2 ^ 31 := by omega
    unfold tSeq
    have hmul := evalInt_mulLo32 hp176_ev hh_ev (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by omega) hmul_lt
    rw [evalInt_sub32 htRow_ev hmul]
    congr 1
    have hdm : seq * (row / seq) + row % seq = row := Nat.div_add_mod row seq
    have hrem_lt : row % seq < seq := Nat.mod_lt row hseq_pos
    have : (row : ℤ) - (seq : ℤ) * ((row / seq : ℕ) : ℤ) = ((row % seq : ℕ) : ℤ) := by
      have hdmZ : ((seq * (row / seq) + row % seq : ℕ) : ℤ) = (row : ℤ) := by exact_mod_cast hdm
      push_cast at hdmZ; omega
    rw [this]; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  have hHeadG_ev : evalInt venv M₀ tHeadG =
      some (if row < sz.H * seq then ((row / seq : ℕ) : ℤ) else 4294967295) := by
    unfold tHeadG
    have hcmp := evalInt_setp_s32 .lt htRow_ev htLimit_ev
    have sr : toSigned .w32 (row : ℤ) = (row : ℤ) := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
    have sl : toSigned .w32 ((sz.H * seq : ℕ) : ℤ) = ((sz.H * seq : ℕ) : ℤ) := by
      dsimp [toSigned, Width.bits]; push_cast at *; split_ifs <;> omega
    rw [sr, sl] at hcmp
    by_cases hlt : row < sz.H * seq
    · have hltZ : (row : ℤ) < (sz.H : ℤ) * (seq : ℤ) := by exact_mod_cast hlt
      have hcmp1 : evalInt venv M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) tRow tLimit) = some 1 := by
        rw [hcmp]; simp [Cmp.eval, hltZ]
      rw [evalInt_selp_true hcmp1 (hHead_ev hlt), ite_eq_left hlt]
    · have hltZ : ¬((row : ℤ) < (sz.H : ℤ) * (seq : ℤ)) := by exact_mod_cast hlt
      have hcmp0 : evalInt venv M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) tRow tLimit) = some 0 := by
        rw [hcmp]; simp [Cmp.eval, hltZ]
      rw [evalInt_selp_false hcmp0 (evalInt_const venv M₀ 4294967295), ite_eq_right hlt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    dsimp only [fixedAssumes] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact eval_of_evalInt_pure (M₀ := M₀) (by rfl) (evalInt_setp_s64_zero hp216_ev)
    · exact eval_of_evalInt_pure (M₀ := M₀) (by rfl) (evalInt_setp_s64_zero hp224_ev)
  · apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
    unfold semGuard
    have h0 := evalInt_setp_s64_zero hp232_ev
    have h1 := evalInt_setp_s32 .ne htid_ev (evalInt_const venv M₀ 0)
    have h2 := evalInt_setp_s32 .ne hcx_ev (evalInt_add32 (bas := .s) hnx_ev (evalInt_const venv M₀ 4294967295))
    have h3 := evalInt_setp_s32 .ne hcy_ev (evalInt_add32 (bas := .s) hny_ev (evalInt_const venv M₀ 4294967295))
    have h4 := evalInt_setp_s32 .ne hcz_ev (evalInt_add32 (bas := .s) hnz_ev (evalInt_const venv M₀ 4294967295))
    have ho1 := evalInt_pbin_or h1 h0
    have ho2 := evalInt_pbin_or h2 ho1
    have ho3 := evalInt_pbin_or h3 ho2
    have ho4 := evalInt_pbin_or h4 ho3
    rw [evalInt_pnot ho4]
    congr 1; simp
  · apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
    unfold lseGuard
    have h1 := evalInt_setp_s32 .ne htColMod_ev (evalInt_const venv M₀ 0)
    have h2 := evalInt_setp_s32 .ge htRow_ev htLimit_ev
    have sc : toSigned .w32 ((t % 16 : ℕ) : ℤ) = ((t % 16 : ℕ) : ℤ) := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
    have s0 : toSigned .w32 0 = 0 := by decide
    have sr : toSigned .w32 (row : ℤ) = (row : ℤ) := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
    have sl : toSigned .w32 ((sz.H * seq : ℕ) : ℤ) = ((sz.H * seq : ℕ) : ℤ) := by
      dsimp [toSigned, Width.bits]; push_cast at *; split_ifs <;> omega
    rw [sc, s0] at h1; rw [sr, sl] at h2
    rw [evalInt_pnot (evalInt_pbin_or h1 h2)]
    congr 1
    by_cases hm : t % 16 = 0 <;> by_cases hr : row < sz.H * seq
    · have hrZ : (row : ℤ) < ((sz.H * seq : ℕ) : ℤ) := by exact_mod_cast hr
      have hgeF : ¬(((sz.H * seq : ℕ) : ℤ) ≤ (row : ℤ)) := by omega
      simp only [Cmp.eval, hm, hr, and_self, ↓reduceIte, Nat.cast_zero, ne_eq, not_true_eq_false,
        decide_false, hgeF]; decide
    · have hrZ : ((sz.H * seq : ℕ) : ℤ) ≤ (row : ℤ) := by exact_mod_cast Nat.le_of_not_lt hr
      simp only [Cmp.eval, hm, hr, and_false, ↓reduceIte, Nat.cast_zero, ne_eq, not_true_eq_false,
        decide_false, hrZ, decide_true]; decide
    · have hne1 : decide (((t % 16 : ℕ) : ℤ) ≠ 0) = true := decide_eq_true (by exact_mod_cast hm)
      simp only [Cmp.eval, hm, hr, false_and, ↓reduceIte, hne1, beq_self_eq_true, Bool.true_or]; decide
    · have hne1 : decide (((t % 16 : ℕ) : ℤ) ≠ 0) = true := decide_eq_true (by exact_mod_cast hm)
      simp only [Cmp.eval, hm, hr, false_and, ↓reduceIte, hne1, beq_self_eq_true, Bool.true_or]; decide
  · intro hlt
    apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
    unfold lseAddr
    have hseq_pos : 0 < seq := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hlt; simp at hlt
    have hq_lt : row / seq < sz.H := (Nat.div_lt_iff_lt_mul hseq_pos).mpr (by simpa [Nat.mul_comm] using hlt)
    have hr_lt : row % seq < seq := Nat.mod_lt row hseq_pos
    have hc_h := evalInt_cvt_s32_s64 (hHead_ev hlt) (Int.natCast_nonneg _) (by omega)
    have hc_z := evalInt_cvt_s32_s64 hcz_ev (Int.natCast_nonneg _) (by omega)
    have hc_s := evalInt_cvt_s32_s64 (hSeq_ev hlt) (Int.natCast_nonneg _) (by omega)
    have hm1 := evalInt_mulLo64 hp160_ev hc_h
    have hm2 := evalInt_mulLo64 hp168_ev hc_z
    have ha1 := evalInt_add64 hm1 hm2
    have ha2 := evalInt_add64 ha1 hc_s
    have hsh := evalInt_shl64_2 ha2
    rw [evalInt_add64 hp152_ev hsh]
    congr 1
    exact mod64_lse (paramInt L 152 .w64) (paramInt L 160 .w64) (paramInt L 168 .w64)
      ((row / seq : ℕ) : ℤ) (cid.z : ℤ) ((row % seq : ℕ) : ℤ)
  · apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
    unfold oGuard
    have h1 := evalInt_setp_s32 .lt hHeadG_ev (evalInt_const venv M₀ 0)
    have hcy64 : evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const 6)) =
        some ((cid.y * 64 : ℕ) : ℤ) := by
      change evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const ((6 : ℕ) : ℤ))) = _
      rw [evalInt_shl32 (bas := .b) (k := 6) (by decide) hcy_ev]; congr 1; push_cast; omega
    have hsub : evalInt venv M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 20 .w32))
        (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const 6))) = some ((sz.Dv - cid.y * 64 : ℕ) : ℤ) := by
      rw [evalInt_sub32 hp20_ev hcy64]; congr 1; omega
    have h2 := evalInt_setp_s32 .ge htCol4_ev hsub
    have s0 : toSigned .w32 0 = 0 := by decide
    have sc4 : toSigned .w32 (col : ℤ) = (col : ℤ) := by
      dsimp [toSigned, Width.bits, col]; split_ifs <;> omega
    have ssub : toSigned .w32 ((sz.Dv - cid.y * 64 : ℕ) : ℤ) = ((sz.Dv - cid.y * 64 : ℕ) : ℤ) := by
      dsimp [toSigned, Width.bits]; split_ifs <;> omega
    have shg : toSigned .w32 (if row < sz.H * seq then ((row / seq : ℕ) : ℤ) else 4294967295) =
        if row < sz.H * seq then ((row / seq : ℕ) : ℤ) else -1 := by
      split_ifs with hr
      · have hseq_pos : 0 < seq := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hr; simp at hr
        have hq_lt : row / seq < sz.H := (Nat.div_lt_iff_lt_mul hseq_pos).mpr (by simpa [Nat.mul_comm] using hr)
        dsimp [toSigned, Width.bits]; split_ifs <;> omega
      · decide
    rw [shg, s0] at h1; rw [sc4, ssub] at h2
    rw [evalInt_pnot (evalInt_pbin_or h1 h2)]
    congr 1
    by_cases hr : row < sz.H * seq <;> by_cases hc : cid.y * 64 + col < sz.Dv
    · have h1f : ¬(((row / seq : ℕ) : ℤ) < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
      have h2f : ¬(((sz.Dv - cid.y * 64 : ℕ) : ℤ) ≤ (col : ℤ)) := by omega
      simp only [Cmp.eval, hr, hc, and_self, ↓reduceIte, h1f, decide_false, h2f]; decide
    · have h2t : ((sz.Dv - cid.y * 64 : ℕ) : ℤ) ≤ (col : ℤ) := by omega
      simp only [Cmp.eval, hr, hc, and_false, ↓reduceIte, h2t, decide_true, beq_self_eq_true,
        Bool.or_true]; decide
    · simp only [Cmp.eval, hr, hc, false_and, ↓reduceIte, show (-1 : ℤ) < 0 by decide, decide_true,
        beq_self_eq_true, Bool.true_or]; decide
    · simp only [Cmp.eval, hr, hc, false_and, ↓reduceIte, show (-1 : ℤ) < 0 by decide, decide_true,
        beq_self_eq_true, Bool.true_or]; decide
  · intro hlt
    apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
    unfold oAddr
    have hseq_pos : 0 < seq := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hlt; simp at hlt
    have hq_lt : row / seq < sz.H := (Nat.div_lt_iff_lt_mul hseq_pos).mpr (by simpa [Nat.mul_comm] using hlt)
    have hr_lt : row % seq < seq := Nat.mod_lt row hseq_pos
    have hcy64 : evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const 6)) =
        some ((cid.y * 64 : ℕ) : ℤ) := by
      change evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const ((6 : ℕ) : ℤ))) = _
      rw [evalInt_shl32 (bas := .b) (k := 6) (by decide) hcy_ev]; congr 1; push_cast; omega
    have hc_c4 := evalInt_cvt_s32_s64 htCol4_ev (Int.natCast_nonneg _) (by dsimp only [col]; omega)
    have hc_y64 := evalInt_cvt_s32_s64 hcy64 (Int.natCast_nonneg _) (by omega)
    have hc_s := evalInt_cvt_s32_s64 (hSeq_ev hlt) (Int.natCast_nonneg _) (by omega)
    have hhg_pos : evalInt venv M₀ tHeadG = some ((row / seq : ℕ) : ℤ) := by rwa [ite_eq_left hlt] at hHeadG_ev
    have hc_h := evalInt_cvt_s32_s64 hhg_pos (Int.natCast_nonneg _) (by omega)
    have hc_z := evalInt_cvt_s32_s64 hcz_ev (Int.natCast_nonneg _) (by omega)
    have ha1 := evalInt_add64 hc_c4 hc_y64
    have hm0 := evalInt_mulLo64 hp128_ev hc_s
    have ha2 := evalInt_add64 ha1 hm0
    have hm2 := evalInt_mulLo64 hp136_ev hc_h
    have ha3 := evalInt_add64 ha2 hm2
    have hm3 := evalInt_mulLo64 hp144_ev hc_z
    have ha4 := evalInt_add64 ha3 hm3
    have hsh := evalInt_shl64_1 ha4
    rw [evalInt_add64 hp120_ev hsh]
    congr 1
    rw [mod64_o (paramInt L 120 .w64) (paramInt L 128 .w64) (paramInt L 136 .w64) (paramInt L 144 .w64)
      (col : ℤ) ((cid.y * 64 : ℕ) : ℤ) ((row % seq : ℕ) : ℤ) ((row / seq : ℕ) : ℤ) (cid.z : ℤ)]
    push_cast; rfl

/-! ## 5. Top-Level Concrete Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

/-- **Main Concrete Theorem** for FA-3 `FlashAttnFwdCombine` (`46a49a9973`):
For ANY non-dynamic launch `L` (`num_splits_dynamic_ptr = 0`, `varlen_batch_idx_ptr = 0`,
`semaphore_to_reset = 0`) satisfying `CudaLaunchFits memSpec L` and any initial global memory `M₀`
with `M₀.CellsLe8` and no `.pair` cell strictly straddling a non-output address, EVERY multi-CTA
`SGridStep*` reachable state `g` from `SGridConfig.init body L regs M₀` satisfies:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (global memory frame), AND
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`. -/
theorem sgrid_frame_and_footprint
    {m n : Nat} {L : Launch 𝕜} {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hm : m ≤ L.nctaid.x * L.nctaid.y * L.nctaid.z)
    (hn : n = 256)
    (h216 : MemRead.load L.param 216 .w64 = some (.int 0))
    (h224 : MemRead.load L.param 224 .w64 = some (.int 0))
    (h232 : MemRead.load L.param 232 .w64 = some (.int 0))
    (hm8 : M₀.CellsLe8)
    (hnp : ∀ a : Addr, ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hpre_ex : ∃ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hpre_all : ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op) := by
  obtain ⟨out, hfp, hloops_eq, hops_mem⟩ := fpExec_spec
  obtain ⟨sz₀, s₀, i₀, hpre₀⟩ := hpre_ex
  have F₀ := extract_pre_facts hC h224 hpre₀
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
          | .sreg .tidX    => some (tid.val : ℤ)
          | .sreg .ctaidX  => some (cid.x : ℤ)
          | .sreg .ctaidY  => some (cid.y : ℤ)
          | .sreg .ctaidZ  => some (cid.z : ℤ)
          | .sreg .nctaidX => some (L.nctaid.x : ℤ)
          | .sreg .nctaidY => some (L.nctaid.y : ℤ)
          | .sreg .nctaidZ => some (L.nctaid.z : ℤ)
          | .param off w   =>
            match MemRead.load L.param off w with
            | some (.int z) => if 0 ≤ z ∧ z < 2 ^ w.bits then some z else none
            | _ => none
          | _ => none
        obtain ⟨hcx_lt, hcy_lt, hcz_lt⟩ := hcta_bounds c
        have htid_lt : tid.val < 256 := hn ▸ tid.isLt
        have hcta_param : (L.cta c.val).param = L.param := by
          unfold Launch.cta; simp [hcluster, Dim3.size]
        have hntid_eq : L.ntid = some ⟨256, 1, 1⟩ := by
          have := hC.1; dsimp only [memSpec, MemSpec.of] at this; exact this
        have hcta_ntid : (L.cta c.val).ntid = some ⟨256, 1, 1⟩ := by
          unfold Launch.cta; simp [hcluster, Dim3.size, hntid_eq]
        have hcta_nctaid : (L.cta c.val).nctaid = L.nctaid := by
          unfold Launch.cta; simp [hcluster, Dim3.size]
        have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by
          unfold Launch.cta; simp [hcluster, Dim3.size]
        have hnx_lt32 : L.nctaid.x < 2 ^ 32 := lt_trans hC.2.1 (by decide)
        have hny_lt32 : L.nctaid.y < 2 ^ 32 := lt_trans hC.2.2.1 (by decide)
        have hnz_lt32 : L.nctaid.z < 2 ^ 32 := lt_trans hC.2.2.2.1 (by decide)
        have hcx_lt32 : cid.x < 2 ^ 32 := lt_trans hcx_lt hnx_lt32
        have hcy_lt32 : cid.y < 2 ^ 32 := lt_trans hcy_lt hny_lt32
        have hcz_lt32 : cid.z < 2 ^ 32 := lt_trans hcz_lt hnz_lt32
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
            · subst hz
              simp [Launch.sreg, hcta_nctaid] at hv
              subst hv; exact ⟨rfl, by omega⟩
            · subst hz
              simp [Launch.sreg, hcta_nctaid] at hv
              subst hv; exact ⟨rfl, by omega⟩
            · subst hz
              simp [Launch.sreg, hcta_nctaid] at hv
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
        have hp20  := mk_p "params.shape_O_partial[1]" 20 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp80  := mk_p "params.shape_LSE_partial[0]" 80 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp88  := mk_p "params.shape_LSE_partial[2]" 88 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp120 := mk_p "params.ptr_O" 120 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
        have hp128 := mk_p "params.stride_O[0]" 128 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
        have hp136 := mk_p "params.stride_O[2]" 136 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
        have hp144 := mk_p "params.stride_O[3]" 144 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
        have hp152 := mk_p "params.ptr_LSE" 152 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
        have hp160 := mk_p "params.stride_LSE[1]" 160 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
        have hp168 := mk_p "params.stride_LSE[2]" 168 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
        have hp176 := mk_p "params.seqlen_divmod.divisor" 176 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp180 := mk_p "params.seqlen_divmod.multiplier" 180 (.int .w32 false) .w32 rfl rfl (fun _ h => nomatch h)
        have hp184 := mk_p "params.seqlen_divmod.shift_right" 184 (.int .w32 false) .w32 rfl rfl (fun _ h => nomatch h)
        have hp216 : env (.param 216 .w64) = some 0 := by dsimp only [env]; rw [h216]; simp [Width.bits]
        have hp224 : env (.param 224 .w64) = some 0 := by dsimp only [env]; rw [h224]; simp [Width.bits]
        have hp232 : env (.param 232 .w64) = some 0 := by dsimp only [env]; rw [h232]; simp [Width.bits]
        have hev₀ := eval_all_ops (M₀ := M₀) F₀ cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
          rfl rfl rfl rfl rfl rfl rfl
          hp20 hp80 hp88 hp120 hp128 hp136 hp144 hp152 hp160 hp168 hp176 hp180 hp184 hp216 hp224 hp232
        refine ⟨env, hok, hev₀.1, ?_, by rw [hloops_eq]; intro vc hvc; cases hvc⟩
        intro op hop
        rcases hops_mem op hop with ⟨site, pcRest, rfl⟩ | ⟨site, pcRest, rfl⟩ | ⟨site, pcRest, rfl⟩
        · intro hpc
          exact absurd hev₀.2.1 (hpc semGuard List.mem_cons_self)
        · intro hpc
          have hgd_ne := hpc lseGuard List.mem_cons_self
          rw [hev₀.2.2.1] at hgd_ne
          have hcond₀ : tid.val % 16 = 0 ∧ cid.x * 16 + tid.val / 16 < sz₀.H * sz₀.seqlen_q ⟨cid.z, F₀.hgz ▸ hcz_lt⟩ := by
            split_ifs at hgd_ne with h
            · exact h
            · exact absurd rfl hgd_ne
          have haddr₀ := hev₀.2.2.2.1 hcond₀.2
          refine ⟨by decide, _, haddr₀, fun j hj => ?_⟩
          have hj0 : j = 0 := by omega
          subst hj0
          refine ⟨rfl, fun sz s i hpre => ?_⟩
          have F := extract_pre_facts hC h224 hpre
          have hvim := hpre_all sz s i hpre
          have hev := eval_all_ops (M₀ := M₀) F cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
            rfl rfl rfl rfl rfl rfl rfl
            hp20 hp80 hp88 hp120 hp128 hp136 hp144 hp152 hp160 hp168 hp176 hp180 hp184 hp216 hp224 hp232
          have hgd_ne' := hpc lseGuard List.mem_cons_self
          rw [hev.2.2.1] at hgd_ne'
          have hcond : tid.val % 16 = 0 ∧ cid.x * 16 + tid.val / 16 < sz.H * sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ := by
            split_ifs at hgd_ne' with h
            · exact h
            · exact absurd rfl hgd_ne'
          have hseq_pos : 0 < sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ := by
            by_contra h0; have : sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ = 0 := by omega
            have hc2 := hcond.2; rw [this] at hc2; omega
          have hh_lt : (cid.x * 16 + tid.val / 16) / sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ < sz.H :=
            (Nat.div_lt_iff_lt_mul hseq_pos).mpr (by simpa [Nat.mul_comm] using hcond.2)
          have hr_lt : (cid.x * 16 + tid.val / 16) % sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ < sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ :=
            Nat.mod_lt _ hseq_pos
          have hoc := outputCell_lse (M₀ := M₀) F cid.z
            ((cid.x * 16 + tid.val / 16) / sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩)
            ((cid.x * 16 + tid.val / 16) % sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩)
            (F.hgz ▸ hcz_lt) hh_lt hr_lt
          have hmem := outputCell_inMem hvim hoc
          have heq := Option.some.inj (haddr₀.symm.trans (hev.2.2.2.1 hcond.2))
          have hmod : (paramInt L 152 .w64 +
              ((cid.z : ℤ) * signedBits .w64 (paramInt L 168 .w64) +
               (((cid.x * 16 + tid.val / 16) % sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ : ℕ) : ℤ) +
               (((cid.x * 16 + tid.val / 16) / sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ : ℕ) : ℤ) *
                 signedBits .w64 (paramInt L 160 .w64)) * 4) % 2 ^ 64 =
              paramInt L 152 .w64 +
              ((cid.z : ℤ) * signedBits .w64 (paramInt L 168 .w64) +
               (((cid.x * 16 + tid.val / 16) % sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ : ℕ) : ℤ) +
               (((cid.x * 16 + tid.val / 16) / sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ : ℕ) : ℤ) *
                 signedBits .w64 (paramInt L 160 .w64)) * 4 := by
            have hw : Width.w32.bytes = 4 := rfl
            rw [hw] at hmem
            exact Int.emod_eq_of_lt hmem.1 (by omega)
          have hpZ_eq : ((((paramInt L 152 .w64 +
              ((cid.z : ℤ) * signedBits .w64 (paramInt L 168 .w64) +
               (((cid.x * 16 + tid.val / 16) % sz₀.seqlen_q ⟨cid.z, F₀.hgz ▸ hcz_lt⟩ : ℕ) : ℤ) +
               (((cid.x * 16 + tid.val / 16) / sz₀.seqlen_q ⟨cid.z, F₀.hgz ▸ hcz_lt⟩ : ℕ) : ℤ) *
                 signedBits .w64 (paramInt L 160 .w64)) * 4) % 2 ^ 64).toNat + 0 * Width.w32.bytes : ℕ) : ℤ) =
              paramInt L 152 .w64 +
              ((cid.z : ℤ) * signedBits .w64 (paramInt L 168 .w64) +
               (((cid.x * 16 + tid.val / 16) % sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ : ℕ) : ℤ) +
               (((cid.x * 16 + tid.val / 16) / sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ : ℕ) : ℤ) *
                 signedBits .w64 (paramInt L 160 .w64)) * 4 := by
            simp only [Nat.zero_mul, Nat.add_zero]
            rw [heq, hmod, Int.toNat_of_nonneg hmem.1]
          exact Or.inl (by rwa [hpZ_eq])
        · intro hpc
          have hgd_ne := hpc oGuard List.mem_cons_self
          rw [hev₀.2.2.2.2.1] at hgd_ne
          have hcond₀ : cid.x * 16 + tid.val / 16 < sz₀.H * sz₀.seqlen_q ⟨cid.z, F₀.hgz ▸ hcz_lt⟩ ∧
              cid.y * 64 + (tid.val % 16) * 4 < sz₀.Dv := by
            split_ifs at hgd_ne with h
            · exact h
            · exact absurd rfl hgd_ne
          have haddr₀ := hev₀.2.2.2.2.2 hcond₀.1
          refine ⟨by decide, _, haddr₀, fun j hj => ?_⟩
          refine ⟨rfl, fun sz s i hpre => ?_⟩
          have F := extract_pre_facts hC h224 hpre
          have hvim := hpre_all sz s i hpre
          have hev := eval_all_ops (M₀ := M₀) F cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
            rfl rfl rfl rfl rfl rfl rfl
            hp20 hp80 hp88 hp120 hp128 hp136 hp144 hp152 hp160 hp168 hp176 hp180 hp184 hp216 hp224 hp232
          have hgd_ne' := hpc oGuard List.mem_cons_self
          rw [hev.2.2.2.2.1] at hgd_ne'
          have hcond : cid.x * 16 + tid.val / 16 < sz.H * sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ ∧
              cid.y * 64 + (tid.val % 16) * 4 < sz.Dv := by
            split_ifs at hgd_ne' with h
            · exact h
            · exact absurd rfl hgd_ne'
          have hseq_pos : 0 < sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ := by
            by_contra h0; have : sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ = 0 := by omega
            have hc1 := hcond.1; rw [this] at hc1; omega
          have hh_lt : (cid.x * 16 + tid.val / 16) / sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ < sz.H :=
            (Nat.div_lt_iff_lt_mul hseq_pos).mpr (by simpa [Nat.mul_comm] using hcond.1)
          have hr_lt : (cid.x * 16 + tid.val / 16) % sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ < sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ :=
            Nat.mod_lt _ hseq_pos
          have hd_lt0 : cid.y * 64 + (tid.val % 16) * 4 + 2 * j < sz.Dv := by
            have hd4 := F.hDv_mod4; omega
          have hd_lt1 : cid.y * 64 + (tid.val % 16) * 4 + (2 * j + 1) < sz.Dv := by
            have hd4 := F.hDv_mod4; omega
          have hoc0 := outputCell_o (M₀ := M₀) F cid.z
            ((cid.x * 16 + tid.val / 16) % sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩)
            ((cid.x * 16 + tid.val / 16) / sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩)
            (cid.y * 64 + (tid.val % 16) * 4)
            (F.hgz ▸ hcz_lt) hr_lt hh_lt hcond.2
          have hocA := outputCell_o (M₀ := M₀) F cid.z
            ((cid.x * 16 + tid.val / 16) % sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩)
            ((cid.x * 16 + tid.val / 16) / sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩)
            (cid.y * 64 + (tid.val % 16) * 4 + 2 * j)
            (F.hgz ▸ hcz_lt) hr_lt hh_lt hd_lt0
          have hocB := outputCell_o (M₀ := M₀) F cid.z
            ((cid.x * 16 + tid.val / 16) % sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩)
            ((cid.x * 16 + tid.val / 16) / sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩)
            (cid.y * 64 + (tid.val % 16) * 4 + (2 * j + 1))
            (F.hgz ▸ hcz_lt) hr_lt hh_lt hd_lt1
          have hmem0 := outputCell_inMem hvim hoc0
          have heq := Option.some.inj (haddr₀.symm.trans (hev.2.2.2.2.2 hcond.1))
          have hmod : (paramInt L 120 .w64 +
              ((cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
               (((cid.x * 16 + tid.val / 16) % sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ : ℕ) : ℤ) *
                 signedBits .w64 (paramInt L 128 .w64) +
               (((cid.x * 16 + tid.val / 16) / sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ : ℕ) : ℤ) *
                 signedBits .w64 (paramInt L 136 .w64) +
               ((cid.y * 64 + (tid.val % 16) * 4 : ℕ) : ℤ)) * 2) % 2 ^ 64 =
              paramInt L 120 .w64 +
              ((cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
               (((cid.x * 16 + tid.val / 16) % sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ : ℕ) : ℤ) *
                 signedBits .w64 (paramInt L 128 .w64) +
               (((cid.x * 16 + tid.val / 16) / sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ : ℕ) : ℤ) *
                 signedBits .w64 (paramInt L 136 .w64) +
               ((cid.y * 64 + (tid.val % 16) * 4 : ℕ) : ℤ)) * 2 := by
            have hw : Width.w16.bytes = 2 := rfl
            rw [hw] at hmem0
            exact Int.emod_eq_of_lt hmem0.1 (by omega)
          have hpZ_eq0 : ((((paramInt L 120 .w64 +
              ((cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
               (((cid.x * 16 + tid.val / 16) % sz₀.seqlen_q ⟨cid.z, F₀.hgz ▸ hcz_lt⟩ : ℕ) : ℤ) *
                 signedBits .w64 (paramInt L 128 .w64) +
               (((cid.x * 16 + tid.val / 16) / sz₀.seqlen_q ⟨cid.z, F₀.hgz ▸ hcz_lt⟩ : ℕ) : ℤ) *
                 signedBits .w64 (paramInt L 136 .w64) +
               ((cid.y * 64 + (tid.val % 16) * 4 : ℕ) : ℤ)) * 2) % 2 ^ 64).toNat + j * Width.w32.bytes : ℕ) : ℤ) =
              paramInt L 120 .w64 +
              ((cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
               (((cid.x * 16 + tid.val / 16) % sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ : ℕ) : ℤ) *
                 signedBits .w64 (paramInt L 128 .w64) +
               (((cid.x * 16 + tid.val / 16) / sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ : ℕ) : ℤ) *
                 signedBits .w64 (paramInt L 136 .w64) +
               ((cid.y * 64 + (tid.val % 16) * 4 + 2 * j : ℕ) : ℤ)) * 2 := by
            have hw32 : Width.w32.bytes = 4 := rfl
            rw [hw32, Nat.cast_add, heq, hmod, Int.toNat_of_nonneg hmem0.1]
            push_cast; ring
          have hpZ_eq1 : ((((paramInt L 120 .w64 +
              ((cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
               (((cid.x * 16 + tid.val / 16) % sz₀.seqlen_q ⟨cid.z, F₀.hgz ▸ hcz_lt⟩ : ℕ) : ℤ) *
                 signedBits .w64 (paramInt L 128 .w64) +
               (((cid.x * 16 + tid.val / 16) / sz₀.seqlen_q ⟨cid.z, F₀.hgz ▸ hcz_lt⟩ : ℕ) : ℤ) *
                 signedBits .w64 (paramInt L 136 .w64) +
               ((cid.y * 64 + (tid.val % 16) * 4 : ℕ) : ℤ)) * 2) % 2 ^ 64).toNat + j * Width.w32.bytes : ℕ) : ℤ) + 2 =
              paramInt L 120 .w64 +
              ((cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
               (((cid.x * 16 + tid.val / 16) % sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ : ℕ) : ℤ) *
                 signedBits .w64 (paramInt L 128 .w64) +
               (((cid.x * 16 + tid.val / 16) / sz.seqlen_q ⟨cid.z, F.hgz ▸ hcz_lt⟩ : ℕ) : ℤ) *
                 signedBits .w64 (paramInt L 136 .w64) +
               ((cid.y * 64 + (tid.val % 16) * 4 + (2 * j + 1) : ℕ) : ℤ)) * 2 := by
            rw [hpZ_eq0]; push_cast; ring
          exact Or.inr ⟨by rwa [hpZ_eq0], by rwa [hpZ_eq1]⟩)
      hm8
      ⟨2 ^ 64 + 16,
        fun b w haw => by
          have hvim₀ := hpre_all sz₀ s₀ i₀ hpre₀
          rcases haw with ⟨rfl, hoc⟩
          rcases hoc sz₀ s₀ i₀ hpre₀ with h32 | ⟨_, h16b⟩
          · have hm := outputCell_inMem hvim₀ h32
            have hw : Width.w32.bytes = 4 := rfl
            rw [hw] at hm
            have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
            left; exact Nat.le_trans hm2 (Nat.le_add_right _ _)
          · have hm := outputCell_inMem hvim₀ h16b
            have hw : Width.w16.bytes = 2 := rfl
            rw [hw] at hm
            have h2 : (b : ℤ) + 4 ≤ 2 ^ 64 := by have := hm.2; push_cast at this; omega
            have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast h2
            left; exact Nat.le_trans hm2 (Nat.le_add_right _ _),
        fun b w d haw _ _ _ => by
          have hvim₀ := hpre_all sz₀ s₀ i₀ hpre₀
          rcases haw with ⟨rfl, hoc⟩
          rcases hoc sz₀ s₀ i₀ hpre₀ with h32 | ⟨_, h16b⟩
          · have hm := outputCell_inMem hvim₀ h32
            have hw : Width.w32.bytes = 4 := rfl
            rw [hw] at hm
            have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
            exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hm2 (Nat.lt_add_of_pos_right (by decide)))
          · have hm := outputCell_inMem hvim₀ h16b
            have hw : Width.w16.bytes = 2 := rfl
            rw [hw] at hm
            have h2 : (b : ℤ) + 4 ≤ 2 ^ 64 := by have := hm.2; push_cast at this; omega
            have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast h2
            exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hm2 (Nat.lt_add_of_pos_right (by decide)))⟩
      hsteps
  refine ⟨?_, hmain.2⟩
  intro a ha
  have hfar : ∀ b w, AllowedWrite L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
    intro b w haw
    rcases haw with ⟨rfl, hoc⟩
    rcases hoc sz₀ s₀ i₀ hpre₀ with h32 | ⟨h16a, h16b⟩
    · have hdisj := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (Or.inl h32)
      have hw : Width.w32.bytes = 4 := rfl
      rw [hw] at hdisj ⊢
      rcases hdisj with h1 | h2
      · right; exact_mod_cast h1
      · left; exact_mod_cast h2
    · have hda := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w16 (Or.inl h16a)
      have hdb := ha sz₀ s₀ i₀ hpre₀ ((b : ℤ) + 2) .w16 (Or.inl h16b)
      have hw16 : Width.w16.bytes = 2 := rfl
      have hw32 : Width.w32.bytes = 4 := rfl
      rw [hw16] at hda hdb; rw [hw32]
      rcases hda with h1 | h2
      · right; exact_mod_cast h1
      · rcases hdb with h3 | h4
        · omega
        · have hle : (b : ℤ) + 4 ≤ (a : ℤ) := by push_cast at h4; omega
          left; exact_mod_cast hle
  exact hmain.1 a hfar (hnp a)

#print axioms sgrid_frame_and_footprint

end ConcreteProof

end FA_3.FlashAttnFwdCombine.«46a49a9973».Concrete
