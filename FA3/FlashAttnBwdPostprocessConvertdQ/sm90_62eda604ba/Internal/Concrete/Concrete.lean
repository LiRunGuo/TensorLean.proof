import Lowered.CUDA.flash_attention_3.src.hopper.instantiations.flash_bwd_hdim128_bf16_sm90.sm90.flash_bwd_hdim128_bf16_sm90
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for FA-3 `FlashAttnBwdPostprocessConvertdQ` (`62eda604ba`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled PTX
of `FlashAttnBwdPostprocessConvertdQ` (`kBlockM=128, kHeadDim=128, bf16, sm90`) directly to:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)`
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`

for fixed-length (non-varlen) launches (`cu_seqlens = 0 ∧ seqused = 0`), using `fpExecStmtA`
to prune the unreachable varlen `ld.global` branches cleanly.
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
open _ZN7cutlass13device_kernelIN5flash32FlashAttnBwdPostprocessConvertdQIN4cute5tupleIJNS3_1CILi128EEES6_EEENS_10bfloat16_tEfNS_4arch4Sm90ELi256ENS3_8TiledMMAINS3_8MMA_AtomIJNS3_4SM904GMMA28MMA_64x128x16_F32BF16BF16_RSILNSE_5MajorE0ELSG_1ELNSE_7ScaleInE1ELSH_1EEEEEENS3_6LayoutINS4_IJNS5_ILi2EEENS5_ILi1EEESM_EEENS4_IJSM_NS5_ILi0EEESO_EEEEENS4_IJNS3_10UnderscoreESR_SR_EEEEELb0EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_postprocess_kernel
  (FlashAttnBwdPostprocessConvertdQ_spec FlashAttnBwdPostprocessConvertdQ_In FlashAttnBwdPostprocessConvertdQ_State)

namespace FA_3.FlashAttnBwdPostprocessConvertdQ.«62eda604ba».Concrete

/-! ## 1. Compiled PTX & Kernel-Checked `fpExecStmtA` -/

def ptx : String :=
  include_str "../../kernel.ptx"

def body : Stmt :=
  stmt_of% ptx "_ZN7cutlass13device_kernelIN5flash32FlashAttnBwdPostprocessConvertdQIN4cute5tupleIJNS3_1CILi128EEES6_EEENS_10bfloat16_tEfNS_4arch4Sm90ELi256ENS3_8TiledMMAINS3_8MMA_AtomIJNS3_4SM904GMMA28MMA_64x128x16_F32BF16BF16_RSILNSE_5MajorE0ELSG_1ELNSE_7ScaleInE1ELSH_1EEEEEENS3_6LayoutINS4_IJNS5_ILi2EEENS5_ILi1EEESM_EEENS4_IJSM_NS5_ILi0EEESO_EEEEENS4_IJNS3_10UnderscoreESR_SR_EEEEELb0EEEEEvNT_6ParamsE"

private def t0 : SymTerm := .app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidY))
private def t1 : SymTerm := .app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 72 .w64)) t0
private def t2 : SymTerm := .app2 (.shr ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 31)
private def t3 : SymTerm := .app2 (.shr ⟨.u, .w32⟩) t2 (.const 28)
private def t4 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .tidX)) t3
private def t5 : SymTerm := .app2 (.ibin .and ⟨.b, .w32⟩) t4 (.const 4294967280)
private def t6 : SymTerm := .app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.sreg .tidX)) t5
private def t7 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) t6 (.const 3)
private def t8 : SymTerm := .app1 (.cvt true .w32 true .w64 .w64) t7
private def t9 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) t1 t8
private def t10 : SymTerm := .app2 (.setp .ne ⟨.s, .w64⟩) (.var (.param 96 .w64)) (.const 0)
private def t11 : SymTerm := .app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidZ))
private def t12 : SymTerm := .app3 .selp t10 (.const 0) t11
private def t13 : SymTerm := .app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 80 .w64)) t12
private def t14 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) t9 t13
private def t15 : SymTerm := .app2 (.shr ⟨.s, .w32⟩) t4 (.const 4)
private def t16 : SymTerm := .app1 (.cvt true .w32 true .w64 .w64) t15
private def t17 : SymTerm := .app2 (.mulWide ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 128)
private def t18 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) t16 t17
private def t23 : SymTerm := .app2 (.setp .ge ⟨.s, .w32⟩) t7 (.var (.param 52 .w32))
private def t24 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 7)
private def t25 : SymTerm := .app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 48 .w32)) t24
private def t26 : SymTerm := .app2 (.ibin .min ⟨.s, .w32⟩) t25 (.const 128)
private def t30 : SymTerm := .app2 (.setp .le ⟨.s, .w32⟩) (.var (.param 48 .w32)) t24
private def t31 : SymTerm := .app2 (.pbin .and) t30 t10
private def t32 : SymTerm := .app1 .pnot t31
private def t33 : SymTerm := .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 96 .w64)) (.const 0)
private def t34 : SymTerm := .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 104 .w64)) (.const 0)

private def row64 (off : ℤ) : SymTerm :=
  if off = 0 then t18 else .app2 (.ibin .add ⟨.s, .w64⟩) t18 (.const off)

private def row32 (off : ℤ) : SymTerm :=
  if off = 0 then t15 else .app2 (.ibin .add ⟨.s, .w32⟩) t15 (.const off)

private def dqAddr (off : ℤ) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 40 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩) t14
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (row64 off) (.var (.param 64 .w64))))
      (.const 1))

private def dqGuard (off : ℤ) : SymTerm :=
  .app1 .pnot (.app2 (.pbin .or) t23 (.app2 (.setp .ge ⟨.s, .w32⟩) (row32 off) t26))

private def fixedAssumes : List (SymTerm × Bool) :=
  [(t33, true), (t34, true), (t10, false)]

private def matchOp (k : ℕ) (op : SymTmaOp) : Bool :=
  match op with
  | .memStore _ (g :: _) addr .w64 2 =>
    symTermEq g (dqGuard ((16 * k : ℕ) : ℤ)) && symTermEq addr (dqAddr ((16 * k : ℕ) : ℤ))
  | _ => false

private def checkOps : ℕ → List SymTmaOp → Bool
  | k, [] => decide (k = 8)
  | k, op :: rest => decide (k < 8) && matchOp k op && checkOps (k + 1) rest

private def checkFp : Option FpExecOut → Bool
  | some out => out.loops.isEmpty && checkOps 0 out.ops
  | none => false

set_option maxHeartbeats 4000000 in
private theorem checkFp_eq :
    checkFp (fpExecStmtA (stmtAsyncDsts body) [] fixedAssumes [] [] body) = true := by rfl

private theorem mem_of_checkOps {ops : List SymTmaOp} :
    ∀ {k : ℕ}, checkOps k ops = true →
      ∀ op ∈ ops, ∃ r < 8, ∃ site pcRest,
        op = .memStore site (dqGuard ((16 * r : ℕ) : ℤ) :: pcRest) (dqAddr ((16 * r : ℕ) : ℤ)) .w64 2 := by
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
          by_cases hc2 : cnt = 2
          · subst hc2
            simp only [matchOp, Bool.and_eq_true] at hchk
            have hk : (16 * (k : ℤ)) = ((16 * k : ℕ) : ℤ) := by push_cast; ring
            exact ⟨k, hchk.1.1, site, pcRest, by
              rw [(symTermEq_iff _ _).mp hchk.1.2.1, (symTermEq_iff _ _).mp hchk.1.2.2, hk]⟩
          · exfalso
            have hm := hchk.1.2
            split at hm <;> simp_all
    · exact ih hchk.2 op' hmem

private theorem fpExec_spec :
    ∃ out : FpExecOut,
      fpExecStmtA (stmtAsyncDsts body) [] fixedAssumes [] [] body = some out ∧
      out.loops = [] ∧
      ∀ op ∈ out.ops, ∃ r < 8, ∃ site pcRest,
        op = .memStore site (dqGuard ((16 * r : ℕ) : ℤ) :: pcRest) (dqAddr ((16 * r : ℕ) : ℤ)) .w64 2 := by
  have hc := checkFp_eq
  cases h : fpExecStmtA (stmtAsyncDsts body) [] fixedAssumes [] [] body with
  | none => simp [h, checkFp] at hc
  | some out =>
    simp only [h, checkFp, Bool.and_eq_true, List.isEmpty_iff] at hc
    exact ⟨out, rfl, hc.1, mem_of_checkOps hc.2⟩

/-! ## 2. Pure `SymTerm` & Modular-64 Arithmetic Helpers -/

private def isPureInt : SymTerm → Bool
  | .const _ | .var _ => true
  | .unknown => false
  | .app1 f a => !f.isData && isPureInt a
  | .app2 f a b =>
    !f.isData && (match f with | .cutValue _ _ => false | _ => true) && isPureInt a && isPureInt b
  | .app3 f a b c =>
    (match f with | .selp | .madLo _ | .madWide _ | .bfe _ | .prmt => true | _ => false) &&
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
  | some z' => rw [he'] at hv; simp only [Option.map_some, Option.some.injEq, Val.int.injEq] at hv; exact congrArg some hv

private theorem nat_and_mask_low4_lt256 (t : Nat) (ht : t < 256) :
    t &&& 4294967280 = (t / 16) * 16 := by
  have hc : (List.range 256).all (fun k => (k &&& 4294967280) == (k / 16) * 16) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hc t (List.mem_range.mpr ht))

private theorem emod_add_l (a b m : ℤ) : (a % m + b) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
private theorem emod_add_r (a b m : ℤ) : (a + b % m) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
private theorem emod_mul_l (a b m : ℤ) : (a % m * b) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem mod64_dq (base s2 s3 s0 cy cz col row : ℤ) :
    (base +
      ((((s2 * cy % 2 ^ 64 + col) % 2 ^ 64 + s3 * cz % 2 ^ 64) % 2 ^ 64 +
        row * s0 % 2 ^ 64) % 2 ^ 64 * 2 % 2 ^ 64)) % 2 ^ 64 =
    (base + (cz * signedBits .w64 s3 + row * signedBits .w64 s0 + cy * signedBits .w64 s2 + col) * 2) % 2 ^ 64 := by
  have hs : ∀ u : ℤ, signedBits .w64 u % 2 ^ 64 = u % 2 ^ 64 := by
    intro u; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hs3 : (cz * signedBits .w64 s3) % 2 ^ 64 = (cz * s3) % 2 ^ 64 := by
    rw [Int.mul_emod, hs s3, ← Int.mul_emod]
  have hs0 : (row * signedBits .w64 s0) % 2 ^ 64 = (row * s0) % 2 ^ 64 := by
    rw [Int.mul_emod, hs s0, ← Int.mul_emod]
  have hs2 : (cy * signedBits .w64 s2) % 2 ^ 64 = (cy * s2) % 2 ^ 64 := by
    rw [Int.mul_emod, hs s2, ← Int.mul_emod]
  have hL :
      ((((s2 * cy % 2 ^ 64 + col) % 2 ^ 64 + s3 * cz % 2 ^ 64) % 2 ^ 64 +
        row * s0 % 2 ^ 64) % 2 ^ 64) =
      (s2 * cy + col + s3 * cz + row * s0) % 2 ^ 64 := by
    simp only [emod_add_l, emod_add_r]
  have hR :
      (cz * signedBits .w64 s3 + row * signedBits .w64 s0 + cy * signedBits .w64 s2 + col) % 2 ^ 64 =
      (cz * s3 + row * s0 + cy * s2 + col) % 2 ^ 64 := by
    rw [Int.add_emod _ col, Int.add_emod _ (cy * signedBits .w64 s2),
      Int.add_emod (cz * signedBits .w64 s3), hs3, hs0, hs2,
      ← Int.add_emod (cz * s3), ← Int.add_emod _ (cy * s2), ← Int.add_emod _ col]
  have hL2 : (base + ((s2 * cy + col + s3 * cz + row * s0) % 2 ^ 64 * 2 % 2 ^ 64)) % 2 ^ 64 =
      (base + (s2 * cy + col + s3 * cz + row * s0) * 2) % 2 ^ 64 := by
    rw [emod_add_r, Int.add_emod base, Int.mul_emod _ 2, Int.emod_emod, ← Int.mul_emod _ 2, ← Int.add_emod base]
  have hR2 : (base + (cz * signedBits .w64 s3 + row * signedBits .w64 s0 + cy * signedBits .w64 s2 + col) * 2) % 2 ^ 64 =
      (base + (cz * s3 + row * s0 + cy * s2 + col) * 2) % 2 ^ 64 := by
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

private theorem evalInt_shl64_1 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 64) :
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

private theorem evalInt_mulWide_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31) :
    evalInt env M (.app2 (.mulWide ⟨.s, .w32⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, reduceCtorEq, Width.dbl, Width.bits, Option.map_some, Option.some.injEq]
  have sx : toSigned .w32 x = x := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have sy : toSigned .w32 y = y := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  rw [sx, sy]
  have hhi : x * y < 2 ^ 64 := by nlinarith
  exact Int.emod_eq_of_lt (mul_nonneg hx0 hy0) hhi

private theorem evalInt_setp_s32_ge {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31) :
    evalInt env M (.app2 (.setp .ge ⟨.s, .w32⟩) a b) = some (if y ≤ x then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Cmp.eval, Option.map_some, Option.some.injEq]
  have sx : toSigned .w32 x = x := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have sy : toSigned .w32 y = y := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  simp only [sx, sy, decide_eq_true_eq]

private theorem evalInt_min_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .min ⟨.s, .w32⟩) a b) = some (min x y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read,
    Option.map_some, Option.some.injEq]
  have sx : toSigned .w32 x = x := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have sy : toSigned .w32 y = y := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  rw [sx, sy]
  exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)

private theorem evalInt_setp_s64_zero {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {c : Cmp}
    (ha : evalInt env M a = some 0) :
    evalInt env M (.app2 (.setp c ⟨.s, .w64⟩) a (.const 0)) =
      some (if c.eval (0 : ℤ) 0 then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Option.map_some, Option.some.injEq]
  have s0 : toSigned .w64 0 = 0 := by decide
  rw [s0]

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

/-! ## 3. Launch Precondition Extraction & Output-Cell Bridge -/

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hgx      : (L.nctaid.x : ℤ) = ((sz.L : ℤ) + 127) / 128
  hgy      : L.nctaid.y = sz.H
  hgz      : L.nctaid.z = sz.B
  hL_lt    : (sz.L : ℤ) < 2 ^ 31
  hD_pos   : 0 < sz.D
  hD_le    : sz.D ≤ 128
  hD_mod8  : sz.D % 8 = 0
  hB_lt    : (sz.B : ℤ) < 2 ^ 31
  hH_lt    : (sz.H : ℤ) < 2 ^ 31
  hD_eq    : paramInt L 52 .w32 = (sz.D : ℤ)
  hL_eq    : paramInt L 48 .w32 = (sz.L : ℤ)
  hseq_eq  : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = (sz.L : ℤ)
  hload_40 : L.param.load 40 .w64 = some (.int (paramInt L 40 .w64))
  hload_48 : L.param.load 48 .w32 = some (.int (paramInt L 48 .w32))
  hload_52 : L.param.load 52 .w32 = some (.int (paramInt L 52 .w32))
  hload_64 : L.param.load 64 .w64 = some (.int (paramInt L 64 .w64))
  hload_72 : L.param.load 72 .w64 = some (.int (paramInt L 72 .w64))
  hload_80 : L.param.load 80 .w64 = some (.int (paramInt L 80 .w64))
  hload_96 : L.param.load 96 .w64 = some (.int 0)
  hload_104 : L.param.load 104 .w64 = some (.int 0)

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

private theorem cuda_param_facts {L : Launch 𝕜} (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (nm : String) (off : Nat) (ty : SrcType) (w : Width)
    (hbind : binding nm = some (.param (params[0]'(by decide)).name off ty))
    (hpw : ty.ptxWidth = some w) (hnotf : ∀ fmt, ty ≠ .float fmt) :
    MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
    MemRead.intAt? L.param off w = some (paramInt L off w) ∧
    0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  have h := hC.2.2.2.2 nm _ off ty hbind (params[0]'(by decide)) (List.Mem.head _) rfl
  cases ty with
  | float fmt => exact absurd rfl (hnotf fmt)
  | int _ _ | bool | pointer _ =>
    obtain ⟨z, hc, h0, hlt⟩ := h w hpw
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

set_option maxHeartbeats 2000000 in
private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hcu0 : MemRead.load L.param 96 .w64 = some (.int 0))
    (hsu0 : MemRead.load L.param 104 .w64 = some (.int 0))
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  have hp0   := cuda_param_facts hC "mdQaccum" 0 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp40  := cuda_param_facts hC "mdQ" 40 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp48  := cuda_param_facts hC "mdQ.shape[0]" 48 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp52  := cuda_param_facts hC "mdQ.shape[1]" 52 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp56  := cuda_param_facts hC "mdQ.shape[2]" 56 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp64  := cuda_param_facts hC "mdQ.stride[0]" 64 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp72  := cuda_param_facts hC "mdQ.stride[2]" 72 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp80  := cuda_param_facts hC "mdQ.stride[3]" 80 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hint96 : MemRead.intAt? L.param 96 .w64 = some 0 := by simp [MemRead.intAt?, hcu0]
  have hint104 : MemRead.intAt? L.param 104 .w64 = some 0 := by simp [MemRead.intAt?, hsu0]
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, FlashAttnBwdPostprocessConvertdQ_spec,
    Spec.TensorLayout.withAllocation, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, h_align, h_dpos, h_dle, _, _, _, _, _, _, _, _, _, _, _, h_Lnovar, h_Llt,
    _, h_seq, _, h_H, h_D, h_grid, _⟩
  have hD_sb : signedBits .w32 (paramInt L 52 .w32) = (sz.D : ℤ) := by
    have hd := h_D ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp52.2.1] at hd
    omega
  have hD_pos : 0 < sz.D := by
    have := h_dpos ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp52.2.1, hD_sb] at this
    omega
  have hD_le : sz.D ≤ 128 := by
    have := h_dle ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp52.2.1, hD_sb] at this
    omega
  have hD_eq : paramInt L 52 .w32 = (sz.D : ℤ) := by
    have h1 := hp52.2.2.1; have h2 := hp52.2.2.2
    dsimp [signedBits, Width.bits] at hD_sb h2
    split_ifs at hD_sb <;> omega
  have hD_mod8 : sz.D % 8 = 0 := by
    have := h_align ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hp0.2.1, hp40.2.1, hp52.2.1, hD_sb] at this
    omega
  have hL_lt : (sz.L : ℤ) < 2 ^ 31 := by
    have := h_Llt ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding] at this
    omega
  have hL_sb : signedBits .w32 (paramInt L 48 .w32) = (sz.L : ℤ) := by
    have := h_Lnovar ()
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hint96, hp48.2.1] at this
    omega
  have hL_eq : paramInt L 48 .w32 = (sz.L : ℤ) := by
    have h1 := hp48.2.2.1; have h2 := hp48.2.2.2
    dsimp [signedBits, Width.bits] at hL_sb h2
    split_ifs at hL_sb <;> omega
  have hseq_eq : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = (sz.L : ℤ) := by
    intro b
    have := h_seq ⟨b, ()⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding, hint96, hint104, hp48.2.1, hL_sb] at this
    omega
  have hgrid : (L.nctaid.x : ℤ) = ((sz.L : ℤ) + 127) / 128 ∧ L.nctaid.y = sz.H ∧ L.nctaid.z = sz.B := by
    have hx := h_grid ⟨⟨0, by decide⟩, ()⟩
    have hy := h_grid ⟨⟨1, by decide⟩, ()⟩
    have hz := h_grid ⟨⟨2, by decide⟩, ()⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
      expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
      Option.isSome_some, params, binding] at hx hy hz
    have hnn : (0 : ℤ) ≤ (sz.L : ℤ) + 128 - 1 := by omega
    rw [Int.tdiv_eq_ediv_of_nonneg hnn] at hx
    exact ⟨by omega, by omega, by omega⟩
  have hB_lt : (sz.B : ℤ) < 2 ^ 31 := by
    have := hC.2.2.2.1; rw [hgrid.2.2] at this; omega
  have hH_lt : (sz.H : ℤ) < 2 ^ 31 := by
    have := hC.2.2.1; rw [hgrid.2.1] at this; omega
  exact ⟨hgrid.1, hgrid.2.1, hgrid.2.2, hL_lt, hD_pos, hD_le, hD_mod8, hB_lt, hH_lt,
    hD_eq, hL_eq, hseq_eq, hp40.1, hp48.1, hp52.1, hp64.1, hp72.1, hp80.1, hcu0, hsu0⟩

private theorem outputCell_dq {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (b row h d : ℕ) (hb : b < sz.B) (hrow : row < sz.L) (hh : h < sz.H) (hd : d < sz.D) :
    let aZ : ℤ := paramInt L 40 .w64 +
      ((b : ℤ) * signedBits .w64 (paramInt L 80 .w64) +
       (row : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
       (h : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (d : ℤ)) * 2
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ aZ .w16 := by
  intro aZ
  have hint40 : MemRead.intAt? L.param 40 .w64 = some (paramInt L 40 .w64) := by
    simp [MemRead.intAt?, F.hload_40]
  have hint64 : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64) := by
    simp [MemRead.intAt?, F.hload_64]
  have hint72 : MemRead.intAt? L.param 72 .w64 = some (paramInt L 72 .w64) := by
    simp [MemRead.intAt?, F.hload_72]
  have hint80 : MemRead.intAt? L.param 80 .w64 = some (paramInt L 80 .w64) := by
    simp [MemRead.intAt?, F.hload_80]
  have hint96 : MemRead.intAt? L.param 96 .w64 = some 0 := by
    simp [MemRead.intAt?, F.hload_96]
  have hsq : row < sz.seqlen_q ⟨b, hb⟩ := by
    have := F.hseq_eq ⟨b, hb⟩; omega
  refine ⟨_, rfl, _, List.Mem.head _, _, rfl,
    ⟨⟨b, hb⟩, ⟨row, hsq⟩, ⟨h, hh⟩, ⟨d, hd⟩, ()⟩, .float .bf16, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdPostprocessConvertdQ_spec]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Option.isSome_some, params, binding, hint40, hint64, hint72, hint80, hint96]

private theorem outputCell_inMem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hvim : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    {a : ℤ} {w : Width}
    (hoc : OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ a w) :
    0 ≤ a ∧ a + (w.bytes : ℤ) ≤ 2 ^ 64 := by
  rcases hoc with ⟨layout, hlay, view, hv, fl, hfl, idx, target, hev, htw⟩
  exact (hvim layout hlay).2 view hv fl hfl idx a target w hev htw

/-- Each `st.global.v2.b64` emits two 64-bit stores, each covering 4 adjacent 16-bit (`bf16`) `OutputCell`s. -/
private def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  w = .w64 ∧
  ∀ k < 4, ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ((b + 2 * k : ℕ) : ℤ) .w16

/-! ## 4. Exact Evaluation of Static Assumptions & All 8 Stores -/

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
    (hp40 : env (.param 40 .w64) = some (paramInt L 40 .w64))
    (hp48 : env (.param 48 .w32) = some (paramInt L 48 .w32))
    (hp52 : env (.param 52 .w32) = some (paramInt L 52 .w32))
    (hp64 : env (.param 64 .w64) = some (paramInt L 64 .w64))
    (hp72 : env (.param 72 .w64) = some (paramInt L 72 .w64))
    (hp80 : env (.param 80 .w64) = some (paramInt L 80 .w64))
    (hp96 : env (.param 96 .w64) = some 0)
    (hp104 : env (.param 104 .w64) = some 0) :
    (∀ p ∈ fixedAssumes, p.1.eval env = some (if p.2 then 1 else 0)) ∧
    ∀ r : ℕ, r < 8 →
      let off : ℤ := (r : ℤ) * 16
      let row : ℕ := cid.x * 128 + t / 16 + r * 16
      let col : ℕ := (t % 16) * 8
      (dqGuard off).eval env = some (if col < sz.D ∧ t / 16 + r * 16 < min (sz.L - cid.x * 128) 128 then 1 else 0) ∧
      (dqAddr off).eval env =
        some ((paramInt L 40 .w64 +
          ((cid.z : ℤ) * signedBits .w64 (paramInt L 80 .w64) +
           (row : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
           (cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) + (col : ℤ)) * 2) % 2 ^ 64) := by
  let venv : Var → Option (Val 𝕜) := fun v => (env v).map Val.int
  have hcx_b : cid.x * 128 < sz.L := by
    have : (cid.x : ℤ) < ((sz.L : ℤ) + 127) / 128 := by rw [← F.hgx]; exact_mod_cast hcx_lt
    omega
  have hcy_b : cid.y < sz.H := F.hgy ▸ hcy_lt
  have hcz_b : cid.z < sz.B := F.hgz ▸ hcz_lt
  have hL_lt := F.hL_lt
  have hD_le := F.hD_le
  have hB_lt := F.hB_lt
  have hH_lt := F.hH_lt
  have htid_ev : evalInt venv M₀ (.var (.sreg .tidX)) = some (t : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, htx]
  have hcx_ev : evalInt venv M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, hcx]
  have hcy_ev : evalInt venv M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, hcy]
  have hcz_ev : evalInt venv M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, hcz]
  have hp40_ev : evalInt venv M₀ (.var (.param 40 .w64)) = some (paramInt L 40 .w64) := by
    simp [evalInt, SymTerm.evalVal, venv, hp40]
  have hp48_ev : evalInt venv M₀ (.var (.param 48 .w32)) = some (sz.L : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, hp48, F.hL_eq]
  have hp52_ev : evalInt venv M₀ (.var (.param 52 .w32)) = some (sz.D : ℤ) := by
    simp [evalInt, SymTerm.evalVal, venv, hp52, F.hD_eq]
  have hp64_ev : evalInt venv M₀ (.var (.param 64 .w64)) = some (paramInt L 64 .w64) := by
    simp [evalInt, SymTerm.evalVal, venv, hp64]
  have hp72_ev : evalInt venv M₀ (.var (.param 72 .w64)) = some (paramInt L 72 .w64) := by
    simp [evalInt, SymTerm.evalVal, venv, hp72]
  have hp80_ev : evalInt venv M₀ (.var (.param 80 .w64)) = some (paramInt L 80 .w64) := by
    simp [evalInt, SymTerm.evalVal, venv, hp80]
  have hp96_ev : evalInt venv M₀ (.var (.param 96 .w64)) = some 0 := by
    simp [evalInt, SymTerm.evalVal, venv, hp96]
  have hp104_ev : evalInt venv M₀ (.var (.param 104 .w64)) = some 0 := by
    simp [evalInt, SymTerm.evalVal, venv, hp104]
  have ht10_ev : evalInt venv M₀ t10 = some 0 := by
    unfold t10; rw [evalInt_setp_s64_zero hp96_ev]; rfl
  have ht33_ev : evalInt venv M₀ t33 = some 1 := by
    unfold t33; rw [evalInt_setp_s64_zero hp96_ev]; rfl
  have ht34_ev : evalInt venv M₀ t34 = some 1 := by
    unfold t34; rw [evalInt_setp_s64_zero hp104_ev]; rfl
  constructor
  · intro p hp
    dsimp only [fixedAssumes] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact eval_of_evalInt_pure (M₀ := M₀) (by rfl) ht33_ev
    · exact eval_of_evalInt_pure (M₀ := M₀) (by rfl) ht34_ev
    · exact eval_of_evalInt_pure (M₀ := M₀) (by rfl) ht10_ev
  · have ht0_ev : evalInt venv M₀ t0 = some (cid.y : ℤ) :=
      evalInt_cvt_s32_s64 hcy_ev (by omega) (by omega)
    have ht1_ev : evalInt venv M₀ t1 = some ((paramInt L 72 .w64 * (cid.y : ℤ)) % 2 ^ 64) :=
      evalInt_mulLo64 hp72_ev ht0_ev
    have ht2_ev : evalInt venv M₀ t2 = some 0 := by
      unfold t2
      change evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const ((31 : ℕ) : ℤ))) = _
      rw [evalInt_shr32 (bas := .s) (k := 31) (by decide) htid_ev]
      congr 1; simp [toSigned, Width.bits]; omega
    have ht3_ev : evalInt venv M₀ t3 = some 0 := by
      unfold t3
      change evalInt venv M₀ (.app2 (.shr ⟨.u, .w32⟩) t2 (.const ((28 : ℕ) : ℤ))) = _
      rw [evalInt_shr32 (bas := .u) (k := 28) (by decide) ht2_ev]; rfl
    have ht4_ev : evalInt venv M₀ t4 = some (t : ℤ) := by
      unfold t4; rw [evalInt_add32 htid_ev ht3_ev]; congr 1; omega
    have ht5_ev : evalInt venv M₀ t5 = some (((t / 16) * 16 : ℕ) : ℤ) := by
      unfold t5; exact evalInt_and_mask_low4 ht4_ev ht
    have ht6_ev : evalInt venv M₀ t6 = some ((t % 16 : ℕ) : ℤ) := by
      unfold t6; rw [evalInt_sub32 htid_ev ht5_ev]
      congr 1; push_cast; omega
    have ht7_ev : evalInt venv M₀ t7 = some (((t % 16) * 8 : ℕ) : ℤ) := by
      unfold t7
      change evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) t6 (.const ((3 : ℕ) : ℤ))) = _
      rw [evalInt_shl32 (bas := .b) (k := 3) (by decide) ht6_ev]
      congr 1; push_cast; omega
    have ht8_ev : evalInt venv M₀ t8 = some (((t % 16) * 8 : ℕ) : ℤ) :=
      evalInt_cvt_s32_s64 ht7_ev (by omega) (by omega)
    have ht9_ev : evalInt venv M₀ t9 = some (((paramInt L 72 .w64 * (cid.y : ℤ)) % 2 ^ 64 + (((t % 16) * 8 : ℕ) : ℤ)) % 2 ^ 64) :=
      evalInt_add64 ht1_ev ht8_ev
    have ht11_ev : evalInt venv M₀ t11 = some (cid.z : ℤ) :=
      evalInt_cvt_s32_s64 hcz_ev (by omega) (by omega)
    have ht12_ev : evalInt venv M₀ t12 = some (cid.z : ℤ) := by
      unfold t12; rw [evalInt_selp ht10_ev (evalInt_const venv M₀ 0) ht11_ev]; rfl
    have ht13_ev : evalInt venv M₀ t13 = some ((paramInt L 80 .w64 * (cid.z : ℤ)) % 2 ^ 64) :=
      evalInt_mulLo64 hp80_ev ht12_ev
    have ht14_ev : evalInt venv M₀ t14 =
        some ((((paramInt L 72 .w64 * (cid.y : ℤ)) % 2 ^ 64 + (((t % 16) * 8 : ℕ) : ℤ)) % 2 ^ 64 +
          (paramInt L 80 .w64 * (cid.z : ℤ)) % 2 ^ 64) % 2 ^ 64) :=
      evalInt_add64 ht9_ev ht13_ev
    have ht15_ev : evalInt venv M₀ t15 = some ((t / 16 : ℕ) : ℤ) := by
      unfold t15
      change evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) t4 (.const ((4 : ℕ) : ℤ))) = _
      rw [evalInt_shr32 (bas := .s) (k := 4) (by decide) ht4_ev]
      congr 1; dsimp [toSigned, Width.bits]; split_ifs <;> omega
    have ht16_ev : evalInt venv M₀ t16 = some ((t / 16 : ℕ) : ℤ) :=
      evalInt_cvt_s32_s64 ht15_ev (by omega) (by omega)
    have ht17_ev : evalInt venv M₀ t17 = some ((cid.x * 128 : ℕ) : ℤ) := by
      unfold t17
      rw [evalInt_mulWide_s32 hcx_ev (evalInt_const venv M₀ 128) (by omega) (by omega) (by omega) (by omega)]
      congr 1
    have ht18_ev : evalInt venv M₀ t18 = some ((cid.x * 128 + t / 16 : ℕ) : ℤ) := by
      unfold t18; rw [evalInt_add64 ht16_ev ht17_ev]
      congr 1; push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]; ring
    have ht23_ev : evalInt venv M₀ t23 = some (if sz.D ≤ (t % 16) * 8 then 1 else 0) := by
      unfold t23
      rw [evalInt_setp_s32_ge ht7_ev hp52_ev (by omega) (by omega) (by omega) (by omega)]
      congr 1; split_ifs <;> omega
    have ht24_ev : evalInt venv M₀ t24 = some ((cid.x * 128 : ℕ) : ℤ) := by
      unfold t24
      change evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const ((7 : ℕ) : ℤ))) = _
      rw [evalInt_shl32 (bas := .b) (k := 7) (by decide) hcx_ev]
      congr 1; push_cast; omega
    have ht25_ev : evalInt venv M₀ t25 = some ((sz.L - cid.x * 128 : ℕ) : ℤ) := by
      unfold t25; rw [evalInt_sub32 hp48_ev ht24_ev]; congr 1; omega
    have ht26_ev : evalInt venv M₀ t26 = some ((min (sz.L - cid.x * 128) 128 : ℕ) : ℤ) := by
      unfold t26
      rw [evalInt_min_s32 ht25_ev (evalInt_const venv M₀ 128) (by omega) (by omega) (by omega) (by omega)]
      congr 1; omega
    intro r hr
    have hrow32_ev : evalInt venv M₀ (row32 ((r : ℤ) * 16)) = some ((t / 16 + r * 16 : ℕ) : ℤ) := by
      unfold row32
      split_ifs with h0
      · have hr0 : r = 0 := by omega
        subst hr0; simpa using ht15_ev
      · rw [evalInt_add32 ht15_ev (evalInt_const venv M₀ ((r : ℤ) * 16))]
        congr 1; push_cast; omega
    have hrow64_ev : evalInt venv M₀ (row64 ((r : ℤ) * 16)) = some ((cid.x * 128 + t / 16 + r * 16 : ℕ) : ℤ) := by
      unfold row64
      split_ifs with h0
      · have hr0 : r = 0 := by omega
        subst hr0; simpa using ht18_ev
      · rw [evalInt_add64 ht18_ev (evalInt_const venv M₀ ((r : ℤ) * 16))]
        congr 1; push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    constructor
    · have hpure : isPureInt (dqGuard ((r : ℤ) * 16)) = true := by
        unfold dqGuard row32 t26 t25 t24 t23 t15 t7 t6 t5 t4 t3 t2; split_ifs <;> rfl
      apply eval_of_evalInt_pure (M₀ := M₀) hpure
      unfold dqGuard
      have hge := evalInt_setp_s32_ge hrow32_ev ht26_ev (by omega) (by omega) (by omega) (by omega)
      rw [evalInt_pnot (evalInt_pbin_or ht23_ev hge)]
      congr 1
      by_cases h1 : sz.D ≤ (t % 16) * 8 <;>
        by_cases h2 : ((min (sz.L - cid.x * 128) 128 : ℕ) : ℤ) ≤ ((t / 16 + r * 16 : ℕ) : ℤ) <;>
        simp [h1, h2] <;>
        (try split_ifs <;> omega)
    · have hpure : isPureInt (dqAddr ((r : ℤ) * 16)) = true := by
        unfold dqAddr row64 t18 t17 t16 t15 t14 t13 t12 t11 t10 t9 t8 t7 t6 t5 t4 t3 t2 t1 t0
        split_ifs <;> rfl
      apply eval_of_evalInt_pure (M₀ := M₀) hpure
      unfold dqAddr
      have hmul := evalInt_mulLo64 hrow64_ev hp64_ev
      have hsum := evalInt_add64 ht14_ev hmul
      have hsh := evalInt_shl64_1 hsum (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
      rw [evalInt_add64 hp40_ev hsh]
      congr 1
      exact mod64_dq (paramInt L 40 .w64) (paramInt L 72 .w64) (paramInt L 80 .w64)
        (paramInt L 64 .w64) (cid.y : ℤ) (cid.z : ℤ) (((t % 16) * 8 : ℕ) : ℤ)
        ((cid.x * 128 + t / 16 + r * 16 : ℕ) : ℤ)

/-! ## 5. Top-Level Concrete Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

/-- **Main Concrete Theorem** for FA-3 `FlashAttnBwdPostprocessConvertdQ` (`62eda604ba`):
For ANY fixed-length (non-varlen: `cu_seqlens = 0 ∧ seqused = 0`) launch `L` satisfying
`CudaLaunchFits memSpec L` and any initial global memory `M₀` with `M₀.CellsLe8` and no `.pair`
cell strictly straddling a non-output address, EVERY multi-CTA `SGridStep*` reachable state `g`
from `SGridConfig.init body L regs M₀` satisfies:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (global memory frame), AND
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`. -/
theorem sgrid_frame_and_footprint
    {m n : Nat} {L : Launch 𝕜} {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hm : m ≤ L.nctaid.x * L.nctaid.y * L.nctaid.z)
    (hn : n = 256)
    (hcu0 : MemRead.load L.param 96 .w64 = some (.int 0))
    (hsu0 : MemRead.load L.param 104 .w64 = some (.int 0))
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
  have F₀ := extract_pre_facts hC hcu0 hsu0 hpre₀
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
    sgrid_footprint_of_fpExecA_noPairStraddle (𝕜 := 𝕜) (L := L) (body := body) (regs := regs) (M₀ := M₀)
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
        have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by
          unfold Launch.cta; simp [hcluster, Dim3.size]
        have hcx_lt32 : cid.x < 2 ^ 32 := by dsimp only [cid]; have := F₀.hgx; have := F₀.hL_lt; omega
        have hcy_lt32 : cid.y < 2 ^ 32 := by dsimp only [cid]; have := F₀.hgy; have := F₀.hH_lt; omega
        have hcz_lt32 : cid.z < 2 ^ 32 := by dsimp only [cid]; have := F₀.hgz; have := F₀.hB_lt; omega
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
        have hp40 := mk_p "mdQ" 40 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
        have hp48 := mk_p "mdQ.shape[0]" 48 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp52 := mk_p "mdQ.shape[1]" 52 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp64 := mk_p "mdQ.stride[0]" 64 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
        have hp72 := mk_p "mdQ.stride[2]" 72 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
        have hp80 := mk_p "mdQ.stride[3]" 80 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
        have hp96 : env (.param 96 .w64) = some 0 := by
          dsimp only [env]; rw [hcu0]; simp [Width.bits]
        have hp104 : env (.param 104 .w64) = some 0 := by
          dsimp only [env]; rw [hsu0]; simp [Width.bits]
        have hev₀ := eval_all_ops (M₀ := M₀) F₀ cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
          rfl rfl rfl rfl hp40 hp48 hp52 hp64 hp72 hp80 hp96 hp104
        refine ⟨env, hok, hev₀.1, ?_, by rw [hloops_eq]; intro vc hvc; cases hvc⟩
        intro op hop
        obtain ⟨r, hr, site, pcRest, rfl⟩ := hops_mem op hop
        have hoff_eq : ((16 * r : ℕ) : ℤ) = (r : ℤ) * 16 := by push_cast; ring
        rw [hoff_eq]
        intro hpc
        have hgd_ne := hpc (dqGuard ((r : ℤ) * 16)) List.mem_cons_self
        have hr₀ := hev₀.2 r hr
        rw [hr₀.1] at hgd_ne
        have hcond₀ : (tid.val % 16) * 8 < sz₀.D ∧ tid.val / 16 + r * 16 < min (sz₀.L - cid.x * 128) 128 := by
          split_ifs at hgd_ne with h
          · exact h
          · exact absurd rfl hgd_ne
        refine ⟨by decide, _, hr₀.2, fun j hj => ?_⟩
        refine ⟨rfl, fun k hk sz s i hpre => ?_⟩
        have F := extract_pre_facts hC hcu0 hsu0 hpre
        have hvim := hpre_all sz s i hpre
        have hev := eval_all_ops (M₀ := M₀) F cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
          rfl rfl rfl rfl hp40 hp48 hp52 hp64 hp72 hp80 hp96 hp104
        have hgd_ne' := hpc (dqGuard ((r : ℤ) * 16)) List.mem_cons_self
        rw [(hev.2 r hr).1] at hgd_ne'
        have hcond : (tid.val % 16) * 8 < sz.D ∧ tid.val / 16 + r * 16 < min (sz.L - cid.x * 128) 128 := by
          split_ifs at hgd_ne' with h
          · exact h
          · exact absurd rfl hgd_ne'
        have hrow_lt : cid.x * 128 + tid.val / 16 + r * 16 < sz.L := by omega
        have hcol_lt : (tid.val % 16) * 8 + 4 * j + k < sz.D := by
          have hd8 := F.hD_mod8; omega
        have hoc0 := outputCell_dq (M₀ := M₀) F cid.z
          (cid.x * 128 + tid.val / 16 + r * 16) cid.y ((tid.val % 16) * 8)
          (F.hgz ▸ hcz_lt) hrow_lt (F.hgy ▸ hcy_lt) hcond.1
        have hoc := outputCell_dq (M₀ := M₀) F cid.z
          (cid.x * 128 + tid.val / 16 + r * 16) cid.y ((tid.val % 16) * 8 + 4 * j + k)
          (F.hgz ▸ hcz_lt) hrow_lt (F.hgy ▸ hcy_lt) hcol_lt
        have hmem0 := outputCell_inMem hvim hoc0
        have heq := Option.some.inj (hr₀.2.symm.trans (hev.2 r hr).2)
        have hmod : (paramInt L 40 .w64 +
            ((cid.z : ℤ) * signedBits .w64 (paramInt L 80 .w64) +
             ((cid.x * 128 + tid.val / 16 + r * 16 : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
             (cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
             (((tid.val % 16) * 8 : ℕ) : ℤ)) * 2) % 2 ^ 64 =
            paramInt L 40 .w64 +
            ((cid.z : ℤ) * signedBits .w64 (paramInt L 80 .w64) +
             ((cid.x * 128 + tid.val / 16 + r * 16 : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
             (cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
             (((tid.val % 16) * 8 : ℕ) : ℤ)) * 2 := by
          have hw : Width.w16.bytes = 2 := rfl
          rw [hw] at hmem0
          exact Int.emod_eq_of_lt hmem0.1 (by omega)
        have hpZ_eq : ((((paramInt L 40 .w64 +
            ((cid.z : ℤ) * signedBits .w64 (paramInt L 80 .w64) +
             ((cid.x * 128 + tid.val / 16 + r * 16 : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
             (cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
             (((tid.val % 16) * 8 : ℕ) : ℤ)) * 2) % 2 ^ 64).toNat + j * Width.w64.bytes + 2 * k : ℕ) : ℤ) =
            paramInt L 40 .w64 +
            ((cid.z : ℤ) * signedBits .w64 (paramInt L 80 .w64) +
             ((cid.x * 128 + tid.val / 16 + r * 16 : ℕ) : ℤ) * signedBits .w64 (paramInt L 64 .w64) +
             (cid.y : ℤ) * signedBits .w64 (paramInt L 72 .w64) +
             (((tid.val % 16) * 8 + 4 * j + k : ℕ) : ℤ)) * 2 := by
          have hw64 : Width.w64.bytes = 8 := rfl
          rw [hw64, Nat.cast_add, Nat.cast_add, heq, hmod, Int.toNat_of_nonneg hmem0.1]
          push_cast; ring
        rwa [hpZ_eq])
      hm8
      ⟨2 ^ 64 + 16,
        fun b w haw => by
          have hvim₀ := hpre_all sz₀ s₀ i₀ hpre₀
          rcases haw with ⟨rfl, hoc⟩
          have hm := outputCell_inMem hvim₀ (hoc 3 (by decide) sz₀ s₀ i₀ hpre₀)
          have hw : Width.w16.bytes = 2 := rfl
          rw [hw] at hm
          have hm2 : b + 8 ≤ 2 ^ 64 := by
            have h' : b + 2 * 3 + 2 ≤ 2 ^ 64 := by exact_mod_cast hm.2
            omega
          left; exact Nat.le_trans hm2 (Nat.le_add_right _ _),
        fun b w d haw _ _ _ => by
          have hvim₀ := hpre_all sz₀ s₀ i₀ hpre₀
          rcases haw with ⟨rfl, hoc⟩
          have hm := outputCell_inMem hvim₀ (hoc 3 (by decide) sz₀ s₀ i₀ hpre₀)
          have hw : Width.w16.bytes = 2 := rfl
          rw [hw] at hm
          have hm2 : b + 8 ≤ 2 ^ 64 := by
            have h' : b + 2 * 3 + 2 ≤ 2 ^ 64 := by exact_mod_cast hm.2
            omega
          exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hm2 (Nat.lt_add_of_pos_right (by decide)))⟩
      hsteps
  refine ⟨?_, hmain.2⟩
  intro a ha
  have hfar : ∀ b w, AllowedWrite L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
    intro b w haw
    rcases haw with ⟨rfl, hoc⟩
    have hk := fun k (h : k < 4) => ha sz₀ s₀ i₀ hpre₀ ((b + 2 * k : ℕ) : ℤ) .w16 (Or.inl (hoc k h sz₀ s₀ i₀ hpre₀))
    have h0 := hk 0 (by decide)
    have h1 := hk 1 (by decide)
    have h2 := hk 2 (by decide)
    have h3 := hk 3 (by decide)
    have hw16 : Width.w16.bytes = 2 := rfl
    have hw64 : Width.w64.bytes = 8 := rfl
    rw [hw16] at h0 h1 h2 h3
    rw [hw64]
    push_cast at h0 h1 h2 h3
    rcases h0 with h0 | h0
    · right; exact_mod_cast h0
    · rcases h1 with h1 | h1
      · exfalso; omega
      · rcases h2 with h2 | h2
        · exfalso; omega
        · rcases h3 with h3 | h3
          · exfalso; omega
          · left; exact_mod_cast (show (b : ℤ) + 8 ≤ (a : ℤ) by omega)
  exact hmain.1 a hfar (hnp a)

#print axioms sgrid_frame_and_footprint

end ConcreteProof

end FA_3.FlashAttnBwdPostprocessConvertdQ.«62eda604ba».Concrete
