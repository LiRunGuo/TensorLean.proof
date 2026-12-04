import Lowered.CUDA.flash_attention_3.src.hopper.instantiations.flash_bwd_hdim128_bf16_sm90.sm90.flash_bwd_hdim128_bf16_sm90
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.SummaryTactic

/-! Concrete multi-CTA `SGridStep*` global frame & footprint soundness proof for FlashAttention-3
`FlashAttnBwdPreprocess` (`86c56b7081`, `kBlockM=80`, `kHeadDim=128`, `sm90`), connecting the
compiled PTX directly (`stmt_of% ptx` → `fpExecStmt` → `SGridStep*`) to
`(memSpec).frame L M₀ (CellFnMem.of g.global)` and `AsyncOpAllowed`:
all 17 global stores (5 scalar `dsoftmax_sum` writes, 1 scalar `softmax_lse_log2` write,
10 `v2.b64` `dq_accum` clearing writes covering 2 adjacent `fp32` `OutputCell`s per lane,
and 1 guarded `dq_semaphore` write) land strictly inside `OutputCell`s of `memSpec`.

100% release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT/cvc5,
zero `sorryAx`, zero `native_decide` / `Lean.ofReduceBool`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.GridBridge
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.FootprintCert
open _ZN7cutlass13device_kernelIN5flash22FlashAttnBwdPreprocessIN4cute5tupleIJNS3_1CILi80EEENS5_ILi128EEEEEENS_10bfloat16_tEfNS_4arch4Sm90ELb1ELb0EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_preprocess_kernel
  (FlashAttnBwdPreprocess_spec FlashAttnBwdPreprocess_In FlashAttnBwdPreprocess_State)

namespace FA_3.FlashAttnBwdPreprocess.«86c56b7081».Concrete

def ptx : String :=
  include_str "../../kernel.ptx"

/-- Concrete compiled PTX `Stmt` of `FlashAttnBwdPreprocess` (`86c56b7081`, `kBlockM=80`, `kHeadDim=128`, `sm90`). -/
def body : Stmt :=
  stmt_of% ptx "_ZN7cutlass13device_kernelIN5flash22FlashAttnBwdPreprocessIN4cute5tupleIJNS3_1CILi80EEENS5_ILi128EEEEEENS_10bfloat16_tEfNS_4arch4Sm90ELb1ELb0EEEEEvNT_6ParamsE"

/-! ## 1. Single-`rfl` Concrete PTX Footprint Certificate (All 17 Global Stores) -/

private def t0 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .tidX))
    (.app2 (.shr ⟨.u, .w32⟩)
      (.app2 (.shr ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 31))
      (.const 28))

private def t1 : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.sreg .tidX))
    (.app2 (.ibin .and ⟨.b, .w32⟩) t0 (.const 4294967280))

private def t2 : SymTerm :=
  .app1 .pnot (.app2 (.setp .ne ⟨.s, .w32⟩) t1 (.const 0))

private def t3 : SymTerm := .app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidY))
private def t4 : SymTerm :=
  .app1 (.cvt true .w32 true .w64 .w64)
    (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 80))
private def t5 : SymTerm := .app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidZ))
private def t6 : SymTerm := .app2 (.shr ⟨.s, .w32⟩) t0 (.const 4)
private def t7 : SymTerm := .app1 (.cvt true .w32 true .w64 .w64) t6

private def t8 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 80 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩)
            (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 104 .w64)) t3)
            t4)
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 112 .w64)) t5))
        t7)
      (.const 2))

private def pdpAddr (r : ℕ) : SymTerm :=
  if r = 0 then t8 else .app2 (.ibin .add ⟨.b, .w64⟩) t8 (.const ((64 * r : ℕ) : ℤ))

private def t33 : SymTerm := .app2 (.setp .gt ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 79)
private def t34 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.const 79)
private def t35 : SymTerm := .app2 (.ibin .mulHi ⟨.s, .w32⟩) t34 (.const 1717986919)

private def lseGuard : SymTerm :=
  .app1 .pnot (.app2 (.pbin .or) t33
    (.app2 (.setp .ge ⟨.s, .w32⟩) (.var (.sreg .tidX))
      (.app2 (.ibin .add ⟨.s, .w32⟩)
        (.app3 (.madLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 4294967216) t34)
        (.app2 (.ibin .sub ⟨.s, .w32⟩)
          (.app2 (.ibin .mulLo ⟨.s, .w32⟩)
            (.app2 (.ibin .add ⟨.s, .w32⟩)
              (.app2 (.shr ⟨.s, .w32⟩) t35 (.const 5))
              (.app2 (.shr ⟨.u, .w32⟩) t35 (.const 31)))
            (.const 80))
          t34))))

private def t36 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) t4
    (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .tidX)))

private def lseAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 144 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩) t36
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 152 .w64)) t3))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 160 .w64)) t5))
      (.const 2))

private def t40 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 168 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩)
            (.app1 (.cvt true .w32 true .w64 .w64)
              (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 2)))
            (.app1 (.cvt true .w32 true .w64 .w64)
              (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 10240))))
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 192 .w64)) t3))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 200 .w64)) t5))
      (.const 2))

private def dqaAddr (g : ℕ) : SymTerm :=
  if g = 0 then t40 else .app2 (.ibin .add ⟨.b, .w64⟩) t40 (.const ((4096 * g : ℕ) : ℤ))

private def semGuard : SymTerm :=
  .app1 .pnot (.app2 (.pbin .or)
    (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 0))
    (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 216 .w64)) (.const 0)))

private def semAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 216 .w64))
    (.app2 (.mulWide ⟨.s, .w32⟩)
      (.app3 (.madLo ⟨.s, .w32⟩)
        (.app3 (.madLo ⟨.s, .w32⟩) (.var (.param 208 .w32)) (.var (.sreg .ctaidX)) (.var (.sreg .ctaidZ)))
        (.var (.param 16 .w32)) (.var (.sreg .ctaidY)))
      (.const 4))

private def matchOp (k : ℕ) (op : SymTmaOp) : Bool :=
  if k < 5 then
    match op with
    | .memStore _ [g] addr .w32 1 => symTermEq g t2 && symTermEq addr (pdpAddr k)
    | _ => false
  else if k = 5 then
    match op with
    | .memStore _ [g] addr .w32 1 => symTermEq g lseGuard && symTermEq addr lseAddr
    | _ => false
  else if k < 16 then
    match op with
    | .memStore _ [] addr .w64 2 => symTermEq addr (dqaAddr (k - 6))
    | _ => false
  else if k = 16 then
    match op with
    | .memStore _ [g] addr .w32 1 => symTermEq g semGuard && symTermEq addr semAddr
    | _ => false
  else false

private def checkOps : ℕ → List SymTmaOp → Bool
  | k, [] => decide (k = 17)
  | k, op :: rest => decide (k < 17) && matchOp k op && checkOps (k + 1) rest

private def checkFp : Option FpExecOut → Bool
  | some out => out.loops.isEmpty && checkOps 0 out.ops
  | none => false

set_option maxHeartbeats 8000000 in
/-- Kernel-verified single-`rfl` footprint extraction over `body` (`stmt_of% ptx`):
zero loops, 5 scalar `dsoftmax_sum` stores, 1 scalar `softmax_lse_log2` store,
10 `st.global.v2.b64` `dq_accum` stores, and 1 guarded `dq_semaphore` store. -/
private theorem checkFp_eq :
    checkFp (fpExecStmt (stmtAsyncDsts body) [] [] [] body) = true := by
  rfl

private theorem mem_of_checkOps {ops : List SymTmaOp} :
    ∀ {k : ℕ}, checkOps k ops = true →
      ∀ op ∈ ops,
        (∃ r, r < 5 ∧ ∃ site, op = .memStore site [t2] (pdpAddr r) .w32 1) ∨
        (∃ site, op = .memStore site [lseGuard] lseAddr .w32 1) ∨
        (∃ g, g < 10 ∧ ∃ site, op = .memStore site [] (dqaAddr g) .w64 2) ∨
        (∃ site, op = .memStore site [semGuard] semAddr .w32 1) := by
  induction ops with
  | nil => intro _ _ _ h; cases h
  | cons op rest ih =>
    intro k hchk op' hop'
    simp only [checkOps, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hk, hm⟩, hrest_chk⟩ := hchk
    rcases List.mem_cons.mp hop' with rfl | hrest
    · unfold matchOp at hm
      split_ifs at hm with h5 he5 h16 he16
      · cases op' with
        | store _ _ _ _ _ | load _ _ _ _ => cases hm
        | memStore site pc addr w cnt =>
          cases pc with
          | nil => cases hm
          | cons g pc1 =>
            cases pc1 with
            | cons _ _ => cases hm
            | nil =>
              cases w <;> try cases hm
              by_cases hc1 : cnt = 1
              · subst hc1
                simp only [Bool.and_eq_true] at hm
                have hg := (symTermEq_iff g t2).mp hm.1
                have ha := (symTermEq_iff addr (pdpAddr k)).mp hm.2
                subst hg; subst ha
                exact Or.inl ⟨k, h5, site, rfl⟩
              · exfalso; split at hm <;> simp_all
      · cases op' with
        | store _ _ _ _ _ | load _ _ _ _ => cases hm
        | memStore site pc addr w cnt =>
          cases pc with
          | nil => cases hm
          | cons g pc1 =>
            cases pc1 with
            | cons _ _ => cases hm
            | nil =>
              cases w <;> try cases hm
              by_cases hc1 : cnt = 1
              · subst hc1
                simp only [Bool.and_eq_true] at hm
                have hg := (symTermEq_iff g lseGuard).mp hm.1
                have ha := (symTermEq_iff addr lseAddr).mp hm.2
                subst hg; subst ha
                exact Or.inr (Or.inl ⟨site, rfl⟩)
              · exfalso; split at hm <;> simp_all
      · cases op' with
        | store _ _ _ _ _ | load _ _ _ _ => cases hm
        | memStore site pc addr w cnt =>
          cases pc with
          | cons _ _ => cases hm
          | nil =>
            cases w <;> try cases hm
            by_cases hc2 : cnt = 2
            · subst hc2
              have ha := (symTermEq_iff addr (dqaAddr (k - 6))).mp hm
              subst ha
              exact Or.inr (Or.inr (Or.inl ⟨k - 6, by omega, site, rfl⟩))
            · exfalso; split at hm <;> simp_all
      · cases op' with
        | store _ _ _ _ _ | load _ _ _ _ => cases hm
        | memStore site pc addr w cnt =>
          cases pc with
          | nil => cases hm
          | cons g pc1 =>
            cases pc1 with
            | cons _ _ => cases hm
            | nil =>
              cases w <;> try cases hm
              by_cases hc1 : cnt = 1
              · subst hc1
                simp only [Bool.and_eq_true] at hm
                have hg := (symTermEq_iff g semGuard).mp hm.1
                have ha := (symTermEq_iff addr semAddr).mp hm.2
                subst hg; subst ha
                exact Or.inr (Or.inr (Or.inr ⟨site, rfl⟩))
              · exfalso; split at hm <;> simp_all
    · exact ih hrest_chk op' hrest

/-! ## 2. Pure-Integer `evalInt` ↔ `SymTerm.eval` Bridge -/

private def isPureInt : SymTerm → Bool
  | .const _ | .var _ => true
  | .unknown => false
  | .app1 f a => !f.isData && isPureInt a
  | .app2 f a b =>
    !f.isData && (match f with | .cutValue _ _ => false | _ => true) && isPureInt a && isPureInt b
  | .app3 f a b c =>
    (match f with | .madLo _ | .madWide _ | .bfe _ | .prmt => true | _ => false) &&
      isPureInt a && isPureInt b && isPureInt c

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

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

private theorem eval_of_evalInt_pure {env : Var → Option ℤ} {M₀ : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (hp : isPureInt t = true) (h : evalInt (fun v => (env v).map .int) M₀ t = some z) :
    t.eval env = some z := by
  have hv : t.evalVal (fun v => (env v).map .int) M₀ = some (.int z) := evalVal_of_evalInt h
  rw [evalVal_eq_map_int_eval hp] at hv
  cases he : t.eval env with
  | none => rw [he] at hv; cases hv
  | some z' => rw [he] at hv; simp only [Option.map_some, Option.some.injEq, Val.int.injEq] at hv; exact congrArg some hv

/-! ## 3. Local Arithmetic Helpers & Spec Precondition Extraction -/

private theorem signedBits_eq_of_nonneg {w : Width} {x y : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ w.bits) (hy : 0 ≤ y) (heq : signedBits w x = y) :
    x < 2 ^ (w.bits - 1) ∧ x = y := by
  unfold signedBits at heq
  cases w <;> simp only [Width.bits, Nat.reduceSub, Int.reducePow] at * <;> split_ifs at heq <;> omega

private theorem signedBits_of_lt_half {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    signedBits .w32 x = x := by
  unfold signedBits; simp only [Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega

private theorem signedBits_w64_emod (z : ℤ) : signedBits .w64 z % 2 ^ 64 = z % 2 ^ 64 := by
  rw [signedBits_eq_toSigned]; exact toSigned_emod .w64 z

private theorem emod_add_l (a b m : ℤ) : (a % m + b) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
private theorem emod_add_r (a b m : ℤ) : (a + b % m) % m = (a + b) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
private theorem emod_mul_l (a b m : ℤ) : (a % m * b) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
private theorem emod_mul_r (a b m : ℤ) : (a * (b % m)) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem mod64_stride3_alt (ptr s1 s2 y z i j : ℤ) :
    (ptr + ((((s1 * y % 2 ^ 64 + i) % 2 ^ 64 + s2 * z % 2 ^ 64) % 2 ^ 64 + j) % 2 ^ 64 * 4) % 2 ^ 64) % 2 ^ 64 =
      (ptr + (i + j + y * signedBits .w64 s1 + z * signedBits .w64 s2) * 4) % 2 ^ 64 := by
  have h1 : (s1 * y) % 2 ^ 64 = (signedBits .w64 s1 * y) % 2 ^ 64 := by
    rw [Int.mul_emod, ← signedBits_w64_emod s1, ← Int.mul_emod]
  have h2 : (s2 * z) % 2 ^ 64 = (signedBits .w64 s2 * z) % 2 ^ 64 := by
    rw [Int.mul_emod, ← signedBits_w64_emod s2, ← Int.mul_emod]
  rw [h1, h2]
  simp only [emod_add_l, emod_add_r, emod_mul_l, emod_mul_r]
  congr 1; ring

private theorem mod64_lse (ptr s1 s2 y z i : ℤ) :
    (ptr + (((i + s1 * y % 2 ^ 64) % 2 ^ 64 + s2 * z % 2 ^ 64) % 2 ^ 64 * 4) % 2 ^ 64) % 2 ^ 64 =
      (ptr + (i + y * signedBits .w64 s1 + z * signedBits .w64 s2) * 4) % 2 ^ 64 := by
  have h1 : (s1 * y) % 2 ^ 64 = (signedBits .w64 s1 * y) % 2 ^ 64 := by
    rw [Int.mul_emod, ← signedBits_w64_emod s1, ← Int.mul_emod]
  have h2 : (s2 * z) % 2 ^ 64 = (signedBits .w64 s2 * z) % 2 ^ 64 := by
    rw [Int.mul_emod, ← signedBits_w64_emod s2, ← Int.mul_emod]
  rw [h1, h2]
  simp only [emod_add_l, emod_add_r, emod_mul_l, emod_mul_r]
  congr 1; ring

private theorem evalInt_add32_ex {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hlo : 0 ≤ x + y) (hhi : x + y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.ibin .add ⟨bas, .w32⟩) a b) = some (x + y) := by
  rw [evalInt_add32 ha hb]; congr 1; omega

private theorem evalInt_sub32_loc {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y) :
    evalInt env M₀ (.app2 (.ibin .sub ⟨bas, .w32⟩) a b) = some ((x - y) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, fn2_eval_sub, Width.bits, Option.map_some]

private theorem evalInt_mulLo32_ex {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hlo : 0 ≤ x * y) (hhi : x * y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.ibin .mulLo ⟨bas, .w32⟩) a b) = some (x * y) := by
  rw [evalInt_mulLo32 ha hb]; congr 1; omega

private theorem evalInt_mulHi_s32_ex {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) (hy0 : 0 ≤ y) (hylt : y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.ibin .mulHi ⟨.s, .w32⟩) a b) = some ((x * y) / 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  have hx' : ¬ (2 ^ (32 - 1) ≤ x) := by omega
  have hy' : ¬ (2 ^ (32 - 1) ≤ y) := by omega
  simp only [hx', hy', ↓reduceIte]
  have hq0 : 0 ≤ x * y / 2 ^ 32 := Int.ediv_nonneg (mul_nonneg hx0 hy0) (by positivity)
  have hmul : x * y < 2 ^ 64 := by nlinarith
  have hqlt : x * y / 2 ^ 32 < 2 ^ 32 := by omega
  exact Int.emod_eq_of_lt hq0 hqlt

private theorem evalInt_mulWide_s32_ex {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) (hy0 : 0 ≤ y) (hylt : y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.mulWide ⟨.s, .w32⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_mulWide, Fn2.eval, ITy.read, Width.dbl, Width.bits, toSigned, reduceCtorEq, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  have hmul : 0 ≤ x * y ∧ x * y < 2 ^ 64 := ⟨by nlinarith, by nlinarith⟩
  have hx' : ¬ (2 ^ (32 - 1) ≤ x) := by omega
  have hy' : ¬ (2 ^ (32 - 1) ≤ y) := by omega
  simp only [hx', hy', ↓reduceIte]
  exact Int.emod_eq_of_lt hmul.1 hmul.2

private theorem evalInt_cvt_s32_s64_ex {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) :
    evalInt env M₀ (.app1 (.cvt true .w32 true .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, toSigned, ↓reduceIte, Option.map_some, Option.some.injEq]
  split_ifs <;> omega

private theorem evalInt_shr_s32_ex {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (k : ℕ) (hk : k ≤ 32) {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) :
    evalInt env M₀ (.app2 (.shr ⟨.s, .w32⟩) a (.const (k : ℤ))) = some (x / (2 ^ k : ℤ)) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_shr, Fn2.eval, ITy.read, toSigned, Width.bits, ↓reduceIte,
    Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some, Option.some.injEq]
  have hx' : ¬ (2 ^ (32 - 1) ≤ x) := by omega
  simp only [hx', ↓reduceIte]
  have hq0 : 0 ≤ x / (2 ^ k : ℤ) := Int.ediv_nonneg hx0 (by positivity)
  have hqle : x / (2 ^ k : ℤ) ≤ x := Int.ediv_le_self _ hx0
  exact Int.emod_eq_of_lt hq0 (by omega)

private theorem evalInt_setp_s32_gt {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) (hy0 : 0 ≤ y) (hylt : y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.setp .gt ⟨.s, .w32⟩) a b) = some (if y < x then 1 else 0) := by
  rw [evalInt_setp_s ha hb, toSigned_eq_self hx0 (by simp [Width.bits]; omega),
      toSigned_eq_self hy0 (by simp [Width.bits]; omega)]
  simp only [Cmp.eval, decide_eq_true_eq]

private theorem evalInt_setp_s32_ge {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) (hy0 : 0 ≤ y) (hylt : y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) a b) = some (if y ≤ x then 1 else 0) := by
  rw [evalInt_setp_s ha hb, toSigned_eq_self hx0 (by simp [Width.bits]; omega),
      toSigned_eq_self hy0 (by simp [Width.bits]; omega)]
  simp only [Cmp.eval, decide_eq_true_eq]

private theorem evalInt_setp_s32_ne {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M₀ a = some x) (hb : evalInt env M₀ b = some y)
    (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 31) (hy0 : 0 ≤ y) (hylt : y < 2 ^ 31) :
    evalInt env M₀ (.app2 (.setp .ne ⟨.s, .w32⟩) a b) = some (if x ≠ y then 1 else 0) := by
  rw [evalInt_setp_s ha hb, toSigned_eq_self hx0 (by simp [Width.bits]; omega),
      toSigned_eq_self hy0 (by simp [Width.bits]; omega)]
  simp only [Cmp.eval, decide_eq_true_eq]

private theorem evalInt_setp_s64_eq0 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a : SymTerm} {x : ℤ}
    (ha : evalInt env M₀ a = some x) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 64) :
    evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) a (.const 0)) = some (if x = 0 then 1 else 0) := by
  rw [evalInt_setp_s ha (evalInt_const env M₀ 0)]
  have h0 : toSigned .w64 0 = 0 := by decide
  rw [h0]
  have hiff : toSigned .w64 x = 0 ↔ x = 0 := by
    unfold toSigned
    by_cases h : (2 ^ (Width.w64.bits - 1) : ℤ) ≤ x
    · simp only [h, ↓reduceIte, Width.bits, Nat.reduceSub, Int.reducePow] at h ⊢; omega
    · simp only [h, ↓reduceIte]
  simp only [Cmp.eval, decide_eq_true_eq, hiff]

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
    (srcName : String) (off : ℕ) (ty : SrcType) (w : Width)
    (hbind : binding srcName = some (.param (params[0]'(by decide)).name off ty))
    (hw : ty.ptxWidth = some w) (hnf : ∀ fmt, ty ≠ .float fmt) :
    MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
      MemRead.intAt? L.param off w = some (paramInt L off w) ∧
      0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  have h := hC.2.2.2.2 srcName _ off ty hbind (params[0]'(by decide)) (List.Mem.head _) rfl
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

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hgx : L.nctaid.x = sz.NM
  hgy : L.nctaid.y = sz.H
  hgz : L.nctaid.z = sz.B
  hD  : sz.D = 128
  hNM_eq : (sz.NM : ℤ) = ((sz.Lq : ℤ) + 79) / 80
  hR  : (sz.R : ℤ) = (sz.NM : ℤ) * 80
  hNM_bound : (sz.NM : ℤ) * 10240 < 2 ^ 31
  hLq_lt : (sz.Lq : ℤ) < 2 ^ 24
  hB_lt  : (sz.B : ℤ) < 2 ^ 31
  hH_lt  : (sz.H : ℤ) < 2 ^ 31
  hLq_eq : paramInt L 8 .w32 = (sz.Lq : ℤ)
  hH_eq  : paramInt L 16 .w32 = (sz.H : ℤ)
  hB_eq  : paramInt L 208 .w32 = (sz.B : ℤ)
  hcu0   : paramInt L 224 .w64 = 0
  hsem_bound : paramInt L 216 .w64 ≠ 0 → (sz.NM : ℤ) * (sz.B : ℤ) * (sz.H : ℤ) < 2 ^ 31
  hint_16   : MemRead.intAt? L.param 16  .w32 = some (paramInt L 16  .w32)
  hint_80   : MemRead.intAt? L.param 80  .w64 = some (paramInt L 80  .w64)
  hint_104  : MemRead.intAt? L.param 104 .w64 = some (paramInt L 104 .w64)
  hint_112  : MemRead.intAt? L.param 112 .w64 = some (paramInt L 112 .w64)
  hint_144  : MemRead.intAt? L.param 144 .w64 = some (paramInt L 144 .w64)
  hint_152  : MemRead.intAt? L.param 152 .w64 = some (paramInt L 152 .w64)
  hint_160  : MemRead.intAt? L.param 160 .w64 = some (paramInt L 160 .w64)
  hint_168  : MemRead.intAt? L.param 168 .w64 = some (paramInt L 168 .w64)
  hint_192  : MemRead.intAt? L.param 192 .w64 = some (paramInt L 192 .w64)
  hint_200  : MemRead.intAt? L.param 200 .w64 = some (paramInt L 200 .w64)
  hint_208  : MemRead.intAt? L.param 208 .w32 = some (paramInt L 208 .w32)
  hint_216  : MemRead.intAt? L.param 216 .w64 = some (paramInt L 216 .w64)
  hp216     : 0 ≤ paramInt L 216 .w64 ∧ paramInt L 216 .w64 < 2 ^ 64
  hint_224  : MemRead.intAt? L.param 224 .w64 = some (paramInt L 224 .w64)

set_option maxHeartbeats 8000000 in
private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  have p8   := cuda_param_facts hC "shape_O[0]" 8 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p16  := cuda_param_facts hC "shape_O[2]" 16 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p20  := cuda_param_facts hC "shape_O[3]" 20 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p80  := cuda_param_facts hC "ptr_dPsum" 80 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
  have p104 := cuda_param_facts hC "stride_dPsum[1]" 104 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have p112 := cuda_param_facts hC "stride_dPsum[2]" 112 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have p144 := cuda_param_facts hC "ptr_LSE_log2" 144 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
  have p152 := cuda_param_facts hC "stride_LSE_log2[1]" 152 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have p160 := cuda_param_facts hC "stride_LSE_log2[2]" 160 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have p168 := cuda_param_facts hC "ptr_dQaccum" 168 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
  have p176 := cuda_param_facts hC "shape_dQaccum[0]" 176 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p180 := cuda_param_facts hC "shape_dQaccum[1]" 180 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p184 := cuda_param_facts hC "shape_dQaccum[2]" 184 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p192 := cuda_param_facts hC "stride_dQaccum[1]" 192 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have p200 := cuda_param_facts hC "stride_dQaccum[2]" 200 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have p208 := cuda_param_facts hC "num_batch" 208 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p216 := cuda_param_facts hC "dq_semaphore" 216 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h)
  have p224 := cuda_param_facts hC "cu_seqlens" 224 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h)
  have p232 := cuda_param_facts hC "seqused" 232 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h)
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, FlashAttnBwdPreprocess_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, _, _, _, _, _,
    h_sem_b, _, _, h_novar, _, _, _, _, _, h_B, h_H, _, h_D, h_Lq, h_R, h_NM, h_dqa_sh, h_grid, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Option.isSome_some, params, binding, p8.2.1, p16.2.1, p20.2.1, p176.2.1, p180.2.1,
    p184.2.1, p208.2.1, p216.2.1, p224.2.1, p232.2.1] at h_sem_b h_novar h_B h_H h_D h_Lq h_R h_NM h_dqa_sh h_grid
  have hB_s := signedBits_eq_of_nonneg p208.2.2.1 p208.2.2.2 (Nat.cast_nonneg sz.B) h_B
  have hH_s := signedBits_eq_of_nonneg p16.2.2.1 p16.2.2.2 (Nat.cast_nonneg sz.H) h_H
  have hLq_s := signedBits_eq_of_nonneg p8.2.2.1 p8.2.2.2 (Nat.cast_nonneg sz.Lq) h_Lq
  have hsB : signedBits .w32 (paramInt L 208 .w32) = (sz.B : ℤ) := h_B
  have hsH : signedBits .w32 (paramInt L 16 .w32) = (sz.H : ℤ) := h_H
  have hsLq : signedBits .w32 (paramInt L 8 .w32) = (sz.Lq : ℤ) := h_Lq
  simp only [hsLq, hsH, hsB] at h_dqa_sh h_grid h_NM
  have htdiv_nm : ((sz.Lq : ℤ) + 80 - 1).tdiv 80 = ((sz.Lq : ℤ) + 79) / 80 := by
    rw [show (sz.Lq : ℤ) + 80 - 1 = (sz.Lq : ℤ) + 79 by omega]
    exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  simp only [htdiv_nm] at h_NM h_dqa_sh h_grid
  have h176_lt31 : signedBits .w32 (paramInt L 176 .w32) < 2 ^ 31 := by
    have hp := p176.2.2
    unfold signedBits; simp only [Width.bits, Nat.reduceSub, Int.reducePow] at hp ⊢
    split_ifs <;> omega
  have hNM_bound : (sz.NM : ℤ) * 10240 < 2 ^ 31 := by
    have hsh0 : signedBits .w32 (paramInt L 176 .w32) = ((sz.Lq : ℤ) + 79) / 80 * 80 * 128 := h_dqa_sh.1
    omega
  have h176_eq : signedBits .w32 (paramInt L 176 .w32) = (sz.NM : ℤ) * 10240 := by
    have := h_dqa_sh.1; omega
  rw [h176_eq] at h_R
  have hR_eq : (sz.R : ℤ) = (sz.NM : ℤ) * 80 := by
    have ht128 : ((sz.NM : ℤ) * 10240).tdiv 128 = (sz.NM : ℤ) * 80 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    rw [ht128] at h_R; omega
  have hsem_bound : paramInt L 216 .w64 ≠ 0 → (sz.NM : ℤ) * (sz.B : ℤ) * (sz.H : ℤ) < 2 ^ 31 := by
    intro hnz; simp [hnz] at h_sem_b; omega
  exact
    { hgx := by omega
      hgy := by omega
      hgz := by omega
      hD := by omega
      hNM_eq := by omega
      hR := hR_eq
      hNM_bound := hNM_bound
      hLq_lt := by omega
      hB_lt := by have := hB_s.1; simp only [Width.bits, Nat.reduceSub, Int.reducePow] at this; omega
      hH_lt := by have := hH_s.1; simp only [Width.bits, Nat.reduceSub, Int.reducePow] at this; omega
      hLq_eq := hLq_s.2
      hH_eq := hH_s.2
      hB_eq := hB_s.2
      hcu0 := by omega
      hsem_bound := hsem_bound
      hint_16 := p16.2.1, hint_80 := p80.2.1, hint_104 := p104.2.1, hint_112 := p112.2.1
      hint_144 := p144.2.1, hint_152 := p152.2.1, hint_160 := p160.2.1
      hint_168 := p168.2.1, hint_192 := p192.2.1, hint_200 := p200.2.1
      hint_208 := p208.2.1, hint_216 := p216.2.1, hp216 := p216.2.2, hint_224 := p224.2.1 }

/-! ## 4. OutputCell Landing & `SymTerm.eval` Lemmas -/

private def OutputCellOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (b : ℤ) w

/-- Allowed global write predicate for `FlashAttnBwdPreprocess`:
either a single 4-byte `w32` `OutputCell` (`dsoftmax_sum`, `softmax_lse_log2`, `dq_semaphore`)
or an 8-byte `w64` store covering two adjacent 4-byte `OutputCell`s (`dq_accum`). -/
private def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  (w = .w32 ∧ OutputCellOf L M₀ b .w32) ∨
  (w = .w64 ∧ OutputCellOf L M₀ b .w32 ∧ OutputCellOf L M₀ (b + 4) .w32)

private theorem outputCell_inMem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hvim : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    {p : ℤ} {w : Width}
    (hoc : OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ p w) :
    0 ≤ p ∧ p + w.bytes ≤ 2 ^ 64 := by
  rcases hoc with ⟨layout, hlay, view, hv, fl, hfl, idx, target, hev, htw⟩
  exact (hvim layout hlay).2 view hv fl hfl idx p target w hev htw

private theorem dpsum_outputCell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {b h row : ℕ}
    (hb : b < sz.B) (hh : h < sz.H) (hr : row < sz.R) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 80 .w64 + ((row : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 104 .w64) +
        (b : ℤ) * signedBits .w64 (paramInt L 112 .w64)) * 4) .w32 := by
  refine ⟨_, rfl, _, List.Mem.head _, _, rfl, ⟨⟨b, hb⟩, ⟨h, hh⟩, ⟨row, hr⟩, ()⟩, .float .fp32, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec, Spec.TensorLayout.withTolerance]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Option.isSome_some, params, binding, F.hint_80, F.hint_104, F.hint_112, F.hint_224, F.hcu0]

private theorem lse_outputCell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {b h row : ℕ}
    (hb : b < sz.B) (hh : h < sz.H) (hr : row < sz.R) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 144 .w64 + ((row : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 152 .w64) +
        (b : ℤ) * signedBits .w64 (paramInt L 160 .w64)) * 4) .w32 := by
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.head _), _, rfl,
    ⟨⟨b, hb⟩, ⟨h, hh⟩, ⟨row, hr⟩, ()⟩, .float .fp32, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec, Spec.TensorLayout.withTolerance]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Option.isSome_some, params, binding, F.hint_144, F.hint_152, F.hint_160, F.hint_224, F.hcu0]

private theorem dqa_outputCell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {b h lin : ℕ}
    (hb : b < sz.B) (hh : h < sz.H) (hlin : lin < sz.R * 128) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 168 .w64 + ((h : ℤ) * signedBits .w64 (paramInt L 192 .w64) +
        (b : ℤ) * signedBits .w64 (paramInt L 200 .w64) + (lin : ℤ)) * 4) .w32 := by
  have hr : lin / 128 < sz.R := by omega
  have hd : lin % 128 < sz.D := by rw [F.hD]; omega
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), _, rfl,
    ⟨⟨b, hb⟩, ⟨h, hh⟩, ⟨lin / 128, hr⟩, ⟨lin % 128, hd⟩, ()⟩, .float .fp32, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Option.isSome_some, params, binding, F.hint_168, F.hint_192, F.hint_200]
  congr 1; congr 1
  have hdiv : ((lin / 128 : ℕ) : ℤ) * 128 + ((lin % 128 : ℕ) : ℤ) = (lin : ℤ) := by omega
  linarith

private theorem sem_outputCell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {m b h : ℕ}
    (hm : m < sz.NM) (hb : b < sz.B) (hh : h < sz.H) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 216 .w64 + ((h : ℤ) + (b : ℤ) * (sz.H : ℤ) + (m : ℤ) * (sz.H : ℤ) * (sz.B : ℤ)) * 4) .w32 := by
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), _, rfl,
    ⟨⟨m, hm⟩, ⟨b, hb⟩, ⟨h, hh⟩, ()⟩, .int .w32 true, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, FlashAttnBwdPreprocess_spec]
  have h16_s : signedBits .w32 (paramInt L 16 .w32) = (sz.H : ℤ) := by
    rw [F.hH_eq]; exact signedBits_of_lt_half (by omega) F.hH_lt
  have h208_s : signedBits .w32 (paramInt L 208 .w32) = (sz.B : ℤ) := by
    rw [F.hB_eq]; exact signedBits_of_lt_half (by omega) F.hB_lt
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
    expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Option.isSome_some, params, binding, F.hint_216, F.hint_16, F.hint_208, h16_s, h208_s]

private theorem barrett_div80 (x : ℤ) (hx0 : 0 ≤ x) (hxlt : x < 2 ^ 25) :
    (x * 1717986919) / 2 ^ 32 / 32 = x / 80 := by
  omega

private theorem eval_all_ops {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (F : ConcretePreFacts L sz)
    {cid : Dim3} {t : ℕ}
    (hcx_lt : cid.x < L.nctaid.x) (hcy_lt : cid.y < L.nctaid.y)
    (hcz_lt : cid.z < L.nctaid.z) (ht : t < 256)
    {env : Var → Option ℤ}
    (htx : env (.sreg .tidX) = some (t : ℤ))
    (hcx : env (.sreg .ctaidX) = some (cid.x : ℤ))
    (hcy : env (.sreg .ctaidY) = some (cid.y : ℤ))
    (hcz : env (.sreg .ctaidZ) = some (cid.z : ℤ))
    (hp : ∀ off w, MemRead.load L.param off w = some (.int (paramInt L off w)) →
      0 ≤ paramInt L off w → paramInt L off w < 2 ^ w.bits → env (.param off w) = some (paramInt L off w)) :
    (t2.eval env = some (if t % 16 = 0 then 1 else 0)) ∧
    (∀ r < 5, (pdpAddr r).eval env =
      some ((paramInt L 80 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + (r : ℤ) * 16) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 104 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 112 .w64)) * 4) % 2 ^ 64)) ∧
    (lseGuard.eval env = some (if t < 80 then 1 else 0)) ∧
    (lseAddr.eval env =
      some ((paramInt L 144 .w64 + (((cid.x : ℤ) * 80 + (t : ℤ)) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 152 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 160 .w64)) * 4) % 2 ^ 64)) ∧
    (∀ g < 10, (dqaAddr g).eval env =
      some ((paramInt L 168 .w64 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
        ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + (g : ℤ) * 1024)) * 4) % 2 ^ 64)) ∧
    (semGuard.eval env = some (if t = 0 ∧ paramInt L 216 .w64 ≠ 0 then 1 else 0)) ∧
    (paramInt L 216 .w64 ≠ 0 →
      semAddr.eval env =
        some ((paramInt L 216 .w64 + ((cid.y : ℤ) + (cid.z : ℤ) * (sz.H : ℤ) +
          (cid.x : ℤ) * (sz.H : ℤ) * (sz.B : ℤ)) * 4) % 2 ^ 64)) := by
  let venv : Var → Option (Val 𝕜) := fun v => (env v).map .int
  have hcx_b : (cid.x : ℤ) < (sz.NM : ℤ) := by have := F.hgx; omega
  have hcy_b : (cid.y : ℤ) < (sz.H : ℤ) := by have := F.hgy; omega
  have hcz_b : (cid.z : ℤ) < (sz.B : ℤ) := by have := F.hgz; omega
  have hNM_b := F.hNM_bound
  have hLq_b := F.hLq_lt
  have hB_b := F.hB_lt
  have hH_b := F.hH_lt
  have hNM_eq := F.hNM_eq
  have htid_ev : evalInt venv M₀ (.var (.sreg .tidX)) = some (t : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, htx]
  have hcx_ev : evalInt venv M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hcx]
  have hcy_ev : evalInt venv M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hcy]
  have hcz_ev : evalInt venv M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := by simp [evalInt, SymTerm.evalVal, venv, hcz]
  have mk_p : ∀ (nm : String) (off : ℕ) (ty : SrcType) (w : Width),
      binding nm = some (.param (params[0]'(by decide)).name off ty) →
      ty.ptxWidth = some w → (∀ fmt, ty ≠ .float fmt) →
      evalInt venv M₀ (.var (.param off w)) = some (paramInt L off w) := by
    intro nm off ty w hb hw hnf
    obtain ⟨hl, _, h0, hlt⟩ := cuda_param_facts hC nm off ty w hb hw hnf
    simp [evalInt, SymTerm.evalVal, venv, hp off w hl h0 hlt]
  have hp8_raw   := mk_p "shape_O[0]" 8 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp16_raw  := mk_p "shape_O[2]" 16 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp80_ev   := mk_p "ptr_dPsum" 80 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp104_ev  := mk_p "stride_dPsum[1]" 104 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp112_ev  := mk_p "stride_dPsum[2]" 112 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp144_ev  := mk_p "ptr_LSE_log2" 144 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp152_ev  := mk_p "stride_LSE_log2[1]" 152 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp160_ev  := mk_p "stride_LSE_log2[2]" 160 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp168_ev  := mk_p "ptr_dQaccum" 168 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp192_ev  := mk_p "stride_dQaccum[1]" 192 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp200_ev  := mk_p "stride_dQaccum[2]" 200 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have hp208_raw := mk_p "num_batch" 208 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have hp216_ev  := mk_p "dq_semaphore" 216 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h)
  have hp8 : evalInt venv M₀ (.var (.param 8 .w32)) = some (sz.Lq : ℤ) := by rw [hp8_raw, F.hLq_eq]
  have hp16 : evalInt venv M₀ (.var (.param 16 .w32)) = some (sz.H : ℤ) := by rw [hp16_raw, F.hH_eq]
  have hp208 : evalInt venv M₀ (.var (.param 208 .w32)) = some (sz.B : ℤ) := by rw [hp208_raw, F.hB_eq]
  have ht0 : evalInt venv M₀ t0 = some (t : ℤ) := by
    unfold t0
    have h1 : evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 31)) = some 0 := by
      change evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const ((31 : ℕ) : ℤ))) = _
      rw [evalInt_shr_s32_ex 31 (by decide) htid_ev (by omega) (by omega)]; congr 1; omega
    have h2 : evalInt venv M₀ (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 31)) (.const 28)) = some 0 := by
      change evalInt venv M₀ (.app2 (.shr ⟨.u, .w32⟩) _ (.const ((28 : ℕ) : ℤ))) = _
      rw [evalInt_shr32_u (k := 28) (by decide) h1]; rfl
    rw [evalInt_add32_ex (bas := .s) htid_ev h2 (by omega) (by omega)]; simp
  have ht1 : evalInt venv M₀ t1 = some ((t % 16 : ℕ) : ℤ) := by
    unfold t1
    have hand : evalInt venv M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) t0 (.const 4294967280)) =
        some (((t / 16 : ℕ) * 16 : ℕ) : ℤ) := by
      rw [evalInt_and32_b ht0 (by omega) (by omega) (by decide) (by decide)]
      congr 1
      have hm : (4294967280 : ℤ).toNat = 2 ^ 32 - 2 ^ 4 := by decide
      rw [Int.toNat_natCast, hm, nat_and_two_pow_sub_two_pow t 32 4 (by decide)]
      have hlt : t / 2 ^ 4 < 2 ^ (32 - 4) := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    rw [evalInt_sub32_loc (bas := .s) htid_ev hand]; congr 1; omega
  have ht2_ev : evalInt venv M₀ t2 = some (if t % 16 = 0 then 1 else 0) := by
    unfold t2
    have hne := evalInt_setp_s32_ne ht1 (evalInt_const venv M₀ 0) (by omega) (by omega) (by decide) (by decide)
    rw [evalInt_pnot hne]; congr 1; split_ifs <;> omega
  have ht3 : evalInt venv M₀ t3 = some (cid.y : ℤ) := by
    unfold t3; exact evalInt_cvt_s32_s64_ex hcy_ev (by omega) (by omega)
  have ht5 : evalInt venv M₀ t5 = some (cid.z : ℤ) := by
    unfold t5; exact evalInt_cvt_s32_s64_ex hcz_ev (by omega) (by omega)
  have hcx80 : evalInt venv M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 80)) =
      some ((cid.x : ℤ) * 80) :=
    evalInt_mulLo32_ex (bas := .s) hcx_ev (evalInt_const venv M₀ 80) (by omega) (by omega)
  have ht4 : evalInt venv M₀ t4 = some ((cid.x : ℤ) * 80) := by
    unfold t4; exact evalInt_cvt_s32_s64_ex hcx80 (by omega) (by omega)
  have ht6 : evalInt venv M₀ t6 = some ((t / 16 : ℕ) : ℤ) := by
    unfold t6
    change evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) t0 (.const ((4 : ℕ) : ℤ))) = _
    rw [evalInt_shr_s32_ex 4 (by decide) ht0 (by omega) (by omega)]
    rfl
  have ht7 : evalInt venv M₀ t7 = some ((t / 16 : ℕ) : ℤ) := by
    unfold t7; exact evalInt_cvt_s32_s64_ex ht6 (by omega) (by omega)
  have ht8 : evalInt venv M₀ t8 =
      some ((paramInt L 80 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ)) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 104 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 112 .w64)) * 4) % 2 ^ 64) := by
    unfold t8
    have hm1 := evalInt_mulLo64 (bas := .s) hp104_ev ht3
    have ha1 := evalInt_add64 (bas := .s) hm1 ht4
    have hm2 := evalInt_mulLo64 (bas := .s) hp112_ev ht5
    have ha2 := evalInt_add64 (bas := .s) ha1 hm2
    have ha3 := evalInt_add64 (bas := .s) ha2 ht7
    have hsh : evalInt venv M₀ (.app2 (.shl ⟨.b, .w64⟩) _ (.const 2)) = _ :=
      evalInt_shl64 (bas := .b) (k := 2) (by decide) ha3
    rw [evalInt_add64 (bas := .s) hp80_ev hsh]
    congr 1; simp only [Int.reducePow]
    exact mod64_stride3_alt (paramInt L 80 .w64) (paramInt L 104 .w64) (paramInt L 112 .w64)
      (cid.y : ℤ) (cid.z : ℤ) ((cid.x : ℤ) * 80) ((t / 16 : ℕ) : ℤ)
  have hpdp_ev : ∀ r < 5, (pdpAddr r).eval env =
      some ((paramInt L 80 .w64 + (((cid.x : ℤ) * 80 + (t / 16 : ℕ) + (r : ℤ) * 16) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 104 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 112 .w64)) * 4) % 2 ^ 64) := by
    intro r hr
    unfold pdpAddr
    split_ifs with h0
    · subst h0
      have hpure : isPureInt t8 = true := by rfl
      have := eval_of_evalInt_pure (M₀ := M₀) hpure ht8
      simpa using this
    · have hpure : isPureInt (.app2 (.ibin .add ⟨.b, .w64⟩) t8 (.const ((64 * r : ℕ) : ℤ))) = true := by rfl
      have hadd := evalInt_add64 (bas := .b) ht8 (evalInt_const venv M₀ ((64 * r : ℕ) : ℤ))
      have := eval_of_evalInt_pure (M₀ := M₀) hpure hadd
      rw [this, emod_add_l]; congr 1; congr 1; push_cast; ring
  have hlseGd_ev : evalInt venv M₀ lseGuard = some (if t < 80 then 1 else 0) := by
    unfold lseGuard
    have ht33 : evalInt venv M₀ t33 = some (if (79 : ℤ) < (t : ℤ) then 1 else 0) := by
      unfold t33; exact evalInt_setp_s32_gt htid_ev (evalInt_const venv M₀ 79) (by omega) (by omega) (by decide) (by decide)
    have ht34 : evalInt venv M₀ t34 = some ((sz.Lq : ℤ) + 79) := by
      unfold t34; exact evalInt_add32_ex (bas := .s) hp8 (evalInt_const venv M₀ 79) (by omega) (by omega)
    have ht35 : evalInt venv M₀ t35 = some (((sz.Lq : ℤ) + 79) * 1717986919 / 2 ^ 32) := by
      unfold t35
      exact evalInt_mulHi_s32_ex ht34 (evalInt_const venv M₀ 1717986919) (by omega) (by omega) (by decide) (by decide)
    have hm_lt : ((sz.Lq : ℤ) + 79) * 1717986919 / 2 ^ 32 < 2 ^ 31 := by omega
    have hm_0 : 0 ≤ ((sz.Lq : ℤ) + 79) * 1717986919 / 2 ^ 32 := by omega
    have hsh5 : evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) t35 (.const 5)) = some (((sz.Lq : ℤ) + 79) / 80) := by
      change evalInt venv M₀ (.app2 (.shr ⟨.s, .w32⟩) t35 (.const ((5 : ℕ) : ℤ))) = _
      rw [evalInt_shr_s32_ex 5 (by decide) ht35 hm_0 hm_lt]
      congr 1; exact barrett_div80 ((sz.Lq : ℤ) + 79) (by omega) (by omega)
    have hsh31 : evalInt venv M₀ (.app2 (.shr ⟨.u, .w32⟩) t35 (.const 31)) = some 0 := by
      change evalInt venv M₀ (.app2 (.shr ⟨.u, .w32⟩) t35 (.const ((31 : ℕ) : ℤ))) = _
      rw [evalInt_shr32_u (k := 31) (by decide) ht35]
      have hdiv0 : ((sz.Lq : ℤ) + 79) * 1717986919 / 2 ^ 32 / 2 ^ 31 = 0 :=
        Int.ediv_eq_zero_of_lt hm_0 hm_lt
      rw [hdiv0]; rfl
    have hq : evalInt venv M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
        (.app2 (.shr ⟨.s, .w32⟩) t35 (.const 5)) (.app2 (.shr ⟨.u, .w32⟩) t35 (.const 31))) =
        some (((sz.Lq : ℤ) + 79) / 80) := by
      rw [evalInt_add32_ex (bas := .s) hsh5 hsh31 (by omega) (by omega)]; simp
    have hq80 : evalInt venv M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩)
        (.app2 (.ibin .add ⟨.s, .w32⟩)
          (.app2 (.shr ⟨.s, .w32⟩) t35 (.const 5)) (.app2 (.shr ⟨.u, .w32⟩) t35 (.const 31)))
        (.const 80)) = some (((sz.Lq : ℤ) + 79) / 80 * 80) :=
      evalInt_mulLo32_ex (bas := .s) hq (evalInt_const venv M₀ 80) (by omega) (by omega)
    have hmad : evalInt venv M₀ (.app3 (.madLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 4294967216) t34) =
        some (((sz.Lq : ℤ) + 79) - (cid.x : ℤ) * 80) := by
      rw [evalInt_madLo32 (bas := .s) hcx_ev (evalInt_const venv M₀ 4294967216) ht34]
      congr 1
      have hsub : (cid.x : ℤ) * 4294967216 + ((sz.Lq : ℤ) + 79) =
          (((sz.Lq : ℤ) + 79) - (cid.x : ℤ) * 80) + (cid.x : ℤ) * 2 ^ 32 := by ring
      rw [hsub, Int.add_mul_emod_self_right]; omega
    have hsub2 := evalInt_sub32_loc (bas := .s) hq80 ht34
    have hlim : evalInt venv M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
        (.app3 (.madLo ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 4294967216) t34)
        (.app2 (.ibin .sub ⟨.s, .w32⟩)
          (.app2 (.ibin .mulLo ⟨.s, .w32⟩)
            (.app2 (.ibin .add ⟨.s, .w32⟩)
              (.app2 (.shr ⟨.s, .w32⟩) t35 (.const 5)) (.app2 (.shr ⟨.u, .w32⟩) t35 (.const 31)))
            (.const 80))
          t34)) = some (((sz.Lq : ℤ) + 79) / 80 * 80 - (cid.x : ℤ) * 80) := by
      rw [evalInt_add32 (bas := .s) hmad hsub2]
      congr 1
      rw [emod_add_r]
      have heq : ((sz.Lq : ℤ) + 79) - (cid.x : ℤ) * 80 + (((sz.Lq : ℤ) + 79) / 80 * 80 - ((sz.Lq : ℤ) + 79)) =
          ((sz.Lq : ℤ) + 79) / 80 * 80 - (cid.x : ℤ) * 80 := by ring
      rw [heq]; omega
    have hge := evalInt_setp_s32_ge htid_ev hlim (by omega) (by omega) (by omega) (by omega)
    have hor := evalInt_pbin_or ht33 hge
    rw [evalInt_pnot hor]; congr 1
    by_cases h1 : (79 : ℤ) < (t : ℤ) <;> by_cases h2 : ((sz.Lq : ℤ) + 79) / 80 * 80 - (cid.x : ℤ) * 80 ≤ (t : ℤ)
    · have ht80 : ¬ t < 80 := by omega
      simp [h1, h2, ht80]
    · have ht80 : ¬ t < 80 := by omega
      simp [h1, h2, ht80]
    · omega
    · have ht80 : t < 80 := by omega
      simp [h1, h2, ht80]
  have hlseAddr_ev : evalInt venv M₀ lseAddr =
      some ((paramInt L 144 .w64 + (((cid.x : ℤ) * 80 + (t : ℤ)) +
        (cid.y : ℤ) * signedBits .w64 (paramInt L 152 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 160 .w64)) * 4) % 2 ^ 64) := by
    unfold lseAddr
    have ht36 : evalInt venv M₀ t36 = some ((cid.x : ℤ) * 80 + (t : ℤ)) := by
      unfold t36
      have htid64 := evalInt_cvt_s32_s64_ex htid_ev (by omega) (by omega)
      rw [evalInt_add64 (bas := .s) ht4 htid64]; congr 1; omega
    have hm1 := evalInt_mulLo64 (bas := .s) hp152_ev ht3
    have ha1 := evalInt_add64 (bas := .s) ht36 hm1
    have hm2 := evalInt_mulLo64 (bas := .s) hp160_ev ht5
    have ha2 := evalInt_add64 (bas := .s) ha1 hm2
    have hsh : evalInt venv M₀ (.app2 (.shl ⟨.b, .w64⟩) _ (.const 2)) = _ :=
      evalInt_shl64 (bas := .b) (k := 2) (by decide) ha2
    rw [evalInt_add64 (bas := .s) hp144_ev hsh]
    congr 1; simp only [Int.reducePow]
    exact mod64_lse (paramInt L 144 .w64) (paramInt L 152 .w64) (paramInt L 160 .w64)
      (cid.y : ℤ) (cid.z : ℤ) ((cid.x : ℤ) * 80 + (t : ℤ))
  have ht40 : evalInt venv M₀ t40 =
      some ((paramInt L 168 .w64 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
        ((cid.x : ℤ) * 10240 + (t : ℤ) * 4)) * 4) % 2 ^ 64) := by
    unfold t40
    have ht4_32 : evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 2)) = some ((t : ℤ) * 4) := by
      change evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const ((2 : ℕ) : ℤ))) = _
      rw [evalInt_shl32 (bas := .b) (k := 2) (by decide) htid_ev]; congr 1; omega
    have ht4_64 := evalInt_cvt_s32_s64_ex ht4_32 (by omega) (by omega)
    have hcx_te32 := evalInt_mulLo32_ex (bas := .s) hcx_ev (evalInt_const venv M₀ 10240) (by omega) (by omega)
    have hcx_te64 := evalInt_cvt_s32_s64_ex hcx_te32 (by omega) (by omega)
    have hsum1 := evalInt_add64 (bas := .s) ht4_64 hcx_te64
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hsum1
    have hm1 := evalInt_mulLo64 (bas := .s) hp192_ev ht3
    have hsum2 := evalInt_add64 (bas := .s) hsum1 hm1
    have hm2 := evalInt_mulLo64 (bas := .s) hp200_ev ht5
    have hsum3 := evalInt_add64 (bas := .s) hsum2 hm2
    have hsh : evalInt venv M₀ (.app2 (.shl ⟨.b, .w64⟩) _ (.const 2)) = _ :=
      evalInt_shl64 (bas := .b) (k := 2) (by decide) hsum3
    rw [evalInt_add64 (bas := .s) hp168_ev hsh]
    congr 1
    rw [show (2 : ℤ) ^ 2 = 4 by decide]
    rw [mod64_lse (paramInt L 168 .w64) (paramInt L 192 .w64) (paramInt L 200 .w64)
      (cid.y : ℤ) (cid.z : ℤ) ((t : ℤ) * 4 + (cid.x : ℤ) * 10240)]
    congr 1; ring
  have hdqa_ev : ∀ g < 10, (dqaAddr g).eval env =
      some ((paramInt L 168 .w64 + ((cid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) +
        (cid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
        ((cid.x : ℤ) * 10240 + (t : ℤ) * 4 + (g : ℤ) * 1024)) * 4) % 2 ^ 64) := by
    intro g hg
    unfold dqaAddr
    split_ifs with h0
    · subst h0
      have hpure : isPureInt t40 = true := by rfl
      have := eval_of_evalInt_pure (M₀ := M₀) hpure ht40
      simpa using this
    · have hpure : isPureInt (.app2 (.ibin .add ⟨.b, .w64⟩) t40 (.const ((4096 * g : ℕ) : ℤ))) = true := by rfl
      have hadd := evalInt_add64 (bas := .b) ht40 (evalInt_const venv M₀ ((4096 * g : ℕ) : ℤ))
      have := eval_of_evalInt_pure (M₀ := M₀) hpure hadd
      rw [this, emod_add_l]; congr 1; congr 1; push_cast; ring
  have hsemGd_ev : evalInt venv M₀ semGuard = some (if t = 0 ∧ paramInt L 216 .w64 ≠ 0 then 1 else 0) := by
    unfold semGuard
    have hne := evalInt_setp_s32_ne htid_ev (evalInt_const venv M₀ 0) (by omega) (by omega) (by decide) (by decide)
    have heq0 := evalInt_setp_s64_eq0 hp216_ev F.hp216.1 F.hp216.2
    have hor := evalInt_pbin_or hne heq0
    rw [evalInt_pnot hor]; congr 1
    by_cases h1 : (t : ℤ) ≠ 0 <;> by_cases h2 : paramInt L 216 .w64 = 0
    · have ht0 : t ≠ 0 := by omega
      simp [h1, h2, ht0]
    · have ht0 : t ≠ 0 := by omega
      simp [h1, h2, ht0]
    · have ht0 : t = 0 := by omega
      simp [h1, h2, ht0]
    · have ht0 : t = 0 := by omega
      simp [h1, h2, ht0]
  have hsemAddr_ev : paramInt L 216 .w64 ≠ 0 →
      semAddr.eval env =
        some ((paramInt L 216 .w64 + ((cid.y : ℤ) + (cid.z : ℤ) * (sz.H : ℤ) +
          (cid.x : ℤ) * (sz.H : ℤ) * (sz.B : ℤ)) * 4) % 2 ^ 64) := by
    intro hnz
    have hsem_b : (sz.NM : ℤ) * (sz.B : ℤ) * (sz.H : ℤ) < 2 ^ 31 := F.hsem_bound hnz
    have hB_pos : (0 : ℤ) < (sz.B : ℤ) := by omega
    have hH_pos : (0 : ℤ) < (sz.H : ℤ) := by omega
    have hm1_lt : (sz.B : ℤ) * (cid.x : ℤ) + (cid.z : ℤ) < (sz.NM : ℤ) * (sz.B : ℤ) := by nlinarith
    have hm1_b : (sz.B : ℤ) * (cid.x : ℤ) + (cid.z : ℤ) < 2 ^ 31 := by nlinarith
    have hm2_lt : ((sz.B : ℤ) * (cid.x : ℤ) + (cid.z : ℤ)) * (sz.H : ℤ) + (cid.y : ℤ) <
        (sz.NM : ℤ) * (sz.B : ℤ) * (sz.H : ℤ) := by nlinarith
    have hm1 : evalInt venv M₀ (.app3 (.madLo ⟨.s, .w32⟩) (.var (.param 208 .w32)) (.var (.sreg .ctaidX)) (.var (.sreg .ctaidZ))) =
        some ((sz.B : ℤ) * (cid.x : ℤ) + (cid.z : ℤ)) := by
      rw [evalInt_madLo32 (bas := .s) hp208 hcx_ev hcz_ev]; congr 1; exact Int.emod_eq_of_lt (by positivity) (by omega)
    have hm2 : evalInt venv M₀ (.app3 (.madLo ⟨.s, .w32⟩)
        (.app3 (.madLo ⟨.s, .w32⟩) (.var (.param 208 .w32)) (.var (.sreg .ctaidX)) (.var (.sreg .ctaidZ)))
        (.var (.param 16 .w32)) (.var (.sreg .ctaidY))) =
        some (((sz.B : ℤ) * (cid.x : ℤ) + (cid.z : ℤ)) * (sz.H : ℤ) + (cid.y : ℤ)) := by
      rw [evalInt_madLo32 (bas := .s) hm1 hp16 hcy_ev]; congr 1; exact Int.emod_eq_of_lt (by positivity) (by omega)
    have hmw := evalInt_mulWide_s32_ex hm2 (evalInt_const venv M₀ 4) (by positivity) (by omega) (by decide) (by decide)
    have hadd := evalInt_add64 (bas := .s) hp216_ev hmw
    have hpure : isPureInt semAddr = true := by rfl
    have he := eval_of_evalInt_pure (M₀ := M₀) hpure hadd
    rw [he]; congr 1; congr 1; ring
  exact ⟨eval_of_evalInt_pure (M₀ := M₀) (by rfl) ht2_ev, hpdp_ev,
         eval_of_evalInt_pure (M₀ := M₀) (by rfl) hlseGd_ev,
         eval_of_evalInt_pure (M₀ := M₀) (by rfl) hlseAddr_ev,
         hdqa_ev, eval_of_evalInt_pure (M₀ := M₀) (by rfl) hsemGd_ev, hsemAddr_ev⟩

/-! ## 5. Concrete Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

/-- **Concrete multi-CTA `SGridStep*` global frame & footprint soundness theorem** for
FlashAttention-3 `FlashAttnBwdPreprocess` (`86c56b7081`, `kBlockM=80`, `kHeadDim=128`, `sm90`). -/
theorem sgrid_frame_and_footprint {m : ℕ} {L : Launch 𝕜}
    {regs : Fin m → Fin 256 → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hspec : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hm8 : M₀.CellsLe8)
    (hnp : ∀ (a base : Addr) (d : Width) (lo hi : Val 𝕜),
      base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hm : m ≤ L.nctaid.x * L.nctaid.y * L.nctaid.z)
    {g : SGridConfig 𝕜 m 256}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => False) (stmtAsyncDsts body) op) := by
  have hchk := checkFp_eq
  cases hfp : fpExecStmt (stmtAsyncDsts body) [] [] [] body with
  | none => rw [hfp] at hchk; cases hchk
  | some out =>
    rw [hfp] at hchk
    simp only [checkFp, Bool.and_eq_true, List.isEmpty_iff] at hchk
    obtain ⟨hloops_empty, hops_chk⟩ := hchk
    obtain ⟨sz₀, s₀, i₀, hpre₀⟩ := hspec.2.2.2.2.1
    have hpre_all := hspec.2.2.2.2.2
    have F₀ := extract_pre_facts hC hpre₀
    have hntid : L.ntid = some ⟨256, 1, 1⟩ := hspec.1
    have hcluster : L.cluster = ⟨1, 1, 1⟩ := hspec.2.1
    have hcta_bounds : ∀ c : Fin m,
        (L.cta c.val).ctaid.x < L.nctaid.x ∧
        (L.cta c.val).ctaid.y < L.nctaid.y ∧
        (L.cta c.val).ctaid.z < L.nctaid.z := by
      intro c
      have hcm : c.val < L.nctaid.x * L.nctaid.y * L.nctaid.z := Nat.lt_of_lt_of_le c.isLt hm
      have hxpos : 0 < L.nctaid.x := by
        by_contra h0; simp [show L.nctaid.x = 0 by omega] at hcm
      have hypos : 0 < L.nctaid.y := by
        by_contra h0; simp [show L.nctaid.y = 0 by omega] at hcm
      have hzpos : 0 < L.nctaid.z := by
        by_contra h0; simp [show L.nctaid.z = 0 by omega] at hcm
      have hctaid : (L.cta c.val).ctaid = L.nctaid.pos c.val := by
        unfold Launch.cta; simp [hcluster, Dim3.size]
      rw [hctaid]
      dsimp only [Dim3.pos]
      refine ⟨Nat.mod_lt _ hxpos, Nat.mod_lt _ hypos, ?_⟩
      exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hxpos hypos)).mpr (by
        simpa [Nat.mul_comm] using hcm)
    have hmain := sgrid_footprint_of_fpExec_noPairStraddle (AW := AllowedWrite L M₀)
      (AR := fun _ _ => False) hfp (fun c i => by
        let env : Var → Option ℤ := fun v =>
          match v with
          | .sreg .tidX => some (i.val : ℤ)
          | .sreg .ctaidX => some ((L.cta c.val).ctaid.x : ℤ)
          | .sreg .ctaidY => some ((L.cta c.val).ctaid.y : ℤ)
          | .sreg .ctaidZ => some ((L.cta c.val).ctaid.z : ℤ)
          | .param off w =>
            match L.param.load off w with
            | some (.int z) => if 0 ≤ z ∧ z < 2 ^ w.bits then some z else none
            | _ => none
          | _ => none
        obtain ⟨hcx_lt, hcy_lt, hcz_lt⟩ := hcta_bounds c
        have ht_lt : i.val < 256 := i.isLt
        have hcta_param : (L.cta c.val).param = L.param := Launch.param_cta L c.val
        have hcta_ntid : (L.cta c.val).ntid = some ⟨256, 1, 1⟩ := by
          unfold Launch.cta; simp [hcluster, Dim3.size, hntid]
        have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by
          unfold Launch.cta; simp [hcluster, Dim3.size]
        have hcx_lt32 : (L.cta c.val).ctaid.x < 2 ^ 32 := by
          have := F₀.hgx; have := F₀.hNM_bound; omega
        have hcy_lt32 : (L.cta c.val).ctaid.y < 2 ^ 32 := by
          have := F₀.hgy; have := F₀.hH_lt; omega
        have hcz_lt32 : (L.cta c.val).ctaid.z < 2 ^ 32 := by
          have := F₀.hgz; have := F₀.hB_lt; omega
        have hok : FpEnvOk (L.cta c.val) i.val env := {
          noInit := fun _ _ => rfl
          sreg32 := fun sr _ v hv z hz => by
            cases sr <;> simp [env] at hz
            · subst hz
              simp [Launch.sreg, hcta_ntid, Launch.localTid, Launch.clustered, hcta_cluster,
                Dim3.size] at hv
              rw [Nat.mod_eq_of_lt ht_lt] at hv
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
        have hp_ok : ∀ off w, MemRead.load L.param off w = some (.int (paramInt L off w)) →
            0 ≤ paramInt L off w → paramInt L off w < 2 ^ w.bits →
            env (.param off w) = some (paramInt L off w) := by
          intro off w hld h0 hlt
          simp only [env, hld, h0, hlt, and_self, ↓reduceIte]
        have hev₀ := eval_all_ops (M₀ := M₀) hC F₀ hcx_lt hcy_lt hcz_lt ht_lt rfl rfl rfl rfl hp_ok
        refine ⟨env, hok, ?_, by rw [hloops_empty]; intro _ h; cases h⟩
        intro op hop
        rcases mem_of_checkOps hops_chk op hop with
          ⟨r, hr, site, rfl⟩ | ⟨site, rfl⟩ | ⟨g_idx, hg_idx, site, rfl⟩ | ⟨site, rfl⟩
        · -- Op 0..4: dsoftmax_sum (w32, cnt=1)
          intro _
          refine ⟨by decide, _, hev₀.2.1 r hr, fun j hj => ?_⟩
          have hj0 : j = 0 := by omega
          subst hj0
          simp only [Nat.zero_mul, Nat.add_zero]
          left; refine ⟨rfl, fun sz s i_in hpre => ?_⟩
          have F := extract_pre_facts hC hpre
          have hvim := (hpre_all sz s i_in hpre).1
          have hrow_lt : (L.cta c.val).ctaid.x * 80 + i.val / 16 + r * 16 < sz.R := by
            have := F.hgx; have := F.hR; omega
          have hoc := dpsum_outputCell (M₀ := M₀) F (b := (L.cta c.val).ctaid.z)
            (h := (L.cta c.val).ctaid.y) (row := (L.cta c.val).ctaid.x * 80 + i.val / 16 + r * 16)
            (by rw [← F.hgz]; exact hcz_lt) (by rw [← F.hgy]; exact hcy_lt) hrow_lt
          have hmem := outputCell_inMem hvim hoc
          have hmod : (paramInt L 80 .w64 + ((((L.cta c.val).ctaid.x : ℤ) * 80 + (i.val / 16 : ℕ) + (r : ℤ) * 16) +
              ((L.cta c.val).ctaid.y : ℤ) * signedBits .w64 (paramInt L 104 .w64) +
              ((L.cta c.val).ctaid.z : ℤ) * signedBits .w64 (paramInt L 112 .w64)) * 4) % 2 ^ 64 =
              paramInt L 80 .w64 + ((((L.cta c.val).ctaid.x * 80 + i.val / 16 + r * 16 : ℕ) : ℤ) +
              ((L.cta c.val).ctaid.y : ℤ) * signedBits .w64 (paramInt L 104 .w64) +
              ((L.cta c.val).ctaid.z : ℤ) * signedBits .w64 (paramInt L 112 .w64)) * 4 := by
            have hcast : (((L.cta c.val).ctaid.x * 80 + i.val / 16 + r * 16 : ℕ) : ℤ) =
                ((L.cta c.val).ctaid.x : ℤ) * 80 + (i.val / 16 : ℕ) + (r : ℤ) * 16 := by push_cast; ring
            rw [← hcast]
            exact Int.emod_eq_of_lt hmem.1 (by simp only [Width.bytes] at hmem; omega)
          have hpZ_eq : (((paramInt L 80 .w64 + ((((L.cta c.val).ctaid.x : ℤ) * 80 + (i.val / 16 : ℕ) + (r : ℤ) * 16) +
              ((L.cta c.val).ctaid.y : ℤ) * signedBits .w64 (paramInt L 104 .w64) +
              ((L.cta c.val).ctaid.z : ℤ) * signedBits .w64 (paramInt L 112 .w64)) * 4) % 2 ^ 64).toNat : ℤ) =
              paramInt L 80 .w64 + ((((L.cta c.val).ctaid.x * 80 + i.val / 16 + r * 16 : ℕ) : ℤ) +
              ((L.cta c.val).ctaid.y : ℤ) * signedBits .w64 (paramInt L 104 .w64) +
              ((L.cta c.val).ctaid.z : ℤ) * signedBits .w64 (paramInt L 112 .w64)) * 4 := by
            rw [hmod, Int.toNat_of_nonneg hmem.1]
          rwa [hpZ_eq]
        · -- Op 5: softmax_lse_log2 (w32, cnt=1)
          intro hpc
          have hgd := hpc lseGuard (List.Mem.head _)
          rw [hev₀.2.2.1] at hgd
          have ht80 : i.val < 80 := by
            split_ifs at hgd with h
            · exact h
            · exact absurd rfl hgd
          refine ⟨by decide, _, hev₀.2.2.2.1, fun j hj => ?_⟩
          have hj0 : j = 0 := by omega
          subst hj0
          simp only [Nat.zero_mul, Nat.add_zero]
          left; refine ⟨rfl, fun sz s i_in hpre => ?_⟩
          have F := extract_pre_facts hC hpre
          have hvim := (hpre_all sz s i_in hpre).1
          have hev := eval_all_ops (M₀ := M₀) hC F hcx_lt hcy_lt hcz_lt ht_lt rfl rfl rfl rfl hp_ok
          have hrow_lt : (L.cta c.val).ctaid.x * 80 + i.val < sz.R := by
            have := F.hgx; have := F.hR; omega
          have hoc := lse_outputCell (M₀ := M₀) F (b := (L.cta c.val).ctaid.z)
            (h := (L.cta c.val).ctaid.y) (row := (L.cta c.val).ctaid.x * 80 + i.val)
            (by rw [← F.hgz]; exact hcz_lt) (by rw [← F.hgy]; exact hcy_lt) hrow_lt
          have hmem := outputCell_inMem hvim hoc
          have heq := Option.some.inj (hev₀.2.2.2.1.symm.trans hev.2.2.2.1)
          have hmod : (paramInt L 144 .w64 + ((((L.cta c.val).ctaid.x : ℤ) * 80 + (i.val : ℤ)) +
              ((L.cta c.val).ctaid.y : ℤ) * signedBits .w64 (paramInt L 152 .w64) +
              ((L.cta c.val).ctaid.z : ℤ) * signedBits .w64 (paramInt L 160 .w64)) * 4) % 2 ^ 64 =
              paramInt L 144 .w64 + ((((L.cta c.val).ctaid.x * 80 + i.val : ℕ) : ℤ) +
              ((L.cta c.val).ctaid.y : ℤ) * signedBits .w64 (paramInt L 152 .w64) +
              ((L.cta c.val).ctaid.z : ℤ) * signedBits .w64 (paramInt L 160 .w64)) * 4 := by
            have hcast : (((L.cta c.val).ctaid.x * 80 + i.val : ℕ) : ℤ) =
                ((L.cta c.val).ctaid.x : ℤ) * 80 + (i.val : ℤ) := by push_cast; ring
            rw [← hcast]
            exact Int.emod_eq_of_lt hmem.1 (by simp only [Width.bytes] at hmem; omega)
          have hpZ_eq : (((paramInt L 144 .w64 + ((((L.cta c.val).ctaid.x : ℤ) * 80 + (i.val : ℤ)) +
              ((L.cta c.val).ctaid.y : ℤ) * signedBits .w64 (paramInt L 152 .w64) +
              ((L.cta c.val).ctaid.z : ℤ) * signedBits .w64 (paramInt L 160 .w64)) * 4) % 2 ^ 64).toNat : ℤ) =
              paramInt L 144 .w64 + ((((L.cta c.val).ctaid.x * 80 + i.val : ℕ) : ℤ) +
              ((L.cta c.val).ctaid.y : ℤ) * signedBits .w64 (paramInt L 152 .w64) +
              ((L.cta c.val).ctaid.z : ℤ) * signedBits .w64 (paramInt L 160 .w64)) * 4 := by
            rw [hmod, Int.toNat_of_nonneg hmem.1]
          rwa [hpZ_eq]
        · -- Op 6..15: dq_accum (w64, cnt=2 — each 8-byte lane covers 2 adjacent fp32 OutputCells)
          intro _
          refine ⟨by decide, _, hev₀.2.2.2.2.1 g_idx hg_idx, fun j hj => ?_⟩
          right
          have hcell : ∀ delta : ℕ, delta < 4 →
              OutputCellOf L M₀
                (((paramInt L 168 .w64 + (((L.cta c.val).ctaid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) +
                  ((L.cta c.val).ctaid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
                  (((L.cta c.val).ctaid.x : ℤ) * 10240 + (i.val : ℤ) * 4 + (g_idx : ℤ) * 1024)) * 4) % 2 ^ 64).toNat +
                  delta * 4) .w32 := by
            intro delta hdelta sz s i_in hpre
            have F := extract_pre_facts hC hpre
            have hvim := (hpre_all sz s i_in hpre).1
            have hlin0_lt : (L.cta c.val).ctaid.x * 10240 + i.val * 4 + g_idx * 1024 < sz.R * 128 := by
              have := F.hgx; have := F.hR; omega
            have hlin_lt : (L.cta c.val).ctaid.x * 10240 + i.val * 4 + g_idx * 1024 + delta < sz.R * 128 := by
              have := F.hgx; have := F.hR; omega
            have hoc0 := dqa_outputCell (M₀ := M₀) F (b := (L.cta c.val).ctaid.z)
              (h := (L.cta c.val).ctaid.y)
              (lin := (L.cta c.val).ctaid.x * 10240 + i.val * 4 + g_idx * 1024)
              (by rw [← F.hgz]; exact hcz_lt) (by rw [← F.hgy]; exact hcy_lt) hlin0_lt
            have hocd := dqa_outputCell (M₀ := M₀) F (b := (L.cta c.val).ctaid.z)
              (h := (L.cta c.val).ctaid.y)
              (lin := (L.cta c.val).ctaid.x * 10240 + i.val * 4 + g_idx * 1024 + delta)
              (by rw [← F.hgz]; exact hcz_lt) (by rw [← F.hgy]; exact hcy_lt) hlin_lt
            have hmem0 := outputCell_inMem hvim hoc0
            have hcast0 : (((L.cta c.val).ctaid.x * 10240 + i.val * 4 + g_idx * 1024 : ℕ) : ℤ) =
                ((L.cta c.val).ctaid.x : ℤ) * 10240 + (i.val : ℤ) * 4 + (g_idx : ℤ) * 1024 := by
              push_cast; ring
            have hmod0 : (paramInt L 168 .w64 + (((L.cta c.val).ctaid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) +
                ((L.cta c.val).ctaid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
                (((L.cta c.val).ctaid.x : ℤ) * 10240 + (i.val : ℤ) * 4 + (g_idx : ℤ) * 1024)) * 4) % 2 ^ 64 =
                paramInt L 168 .w64 + (((L.cta c.val).ctaid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) +
                ((L.cta c.val).ctaid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
                (((L.cta c.val).ctaid.x * 10240 + i.val * 4 + g_idx * 1024 : ℕ) : ℤ)) * 4 := by
              rw [← hcast0]
              exact Int.emod_eq_of_lt hmem0.1 (by simp only [Width.bytes] at hmem0; omega)
            have heq_addr : ((((paramInt L 168 .w64 + (((L.cta c.val).ctaid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) +
                ((L.cta c.val).ctaid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
                (((L.cta c.val).ctaid.x : ℤ) * 10240 + (i.val : ℤ) * 4 + (g_idx : ℤ) * 1024)) * 4) % 2 ^ 64).toNat +
                delta * 4 : ℕ) : ℤ) =
                paramInt L 168 .w64 + (((L.cta c.val).ctaid.y : ℤ) * signedBits .w64 (paramInt L 192 .w64) +
                ((L.cta c.val).ctaid.z : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
                (((L.cta c.val).ctaid.x * 10240 + i.val * 4 + g_idx * 1024 + delta : ℕ) : ℤ)) * 4 := by
              rw [Nat.cast_add, hmod0, Int.toNat_of_nonneg hmem0.1]
              push_cast; ring
            rwa [heq_addr]
          refine ⟨rfl, ?_, ?_⟩
          · have h1 := hcell (2 * j) (by omega)
            simpa [Width.bytes, show j * 8 = 2 * j * 4 by omega] using h1
          · have h2 := hcell (2 * j + 1) (by omega)
            simpa [Width.bytes, Nat.add_assoc, show j * 8 + 4 = (2 * j + 1) * 4 by omega] using h2
        · -- Op 16: dq_semaphore (w32, cnt=1)
          intro hpc
          have hgd := hpc semGuard (List.Mem.head _)
          rw [hev₀.2.2.2.2.2.1] at hgd
          have hnz : paramInt L 216 .w64 ≠ 0 := by
            split_ifs at hgd with h
            · exact h.2
            · exact absurd rfl hgd
          refine ⟨by decide, _, hev₀.2.2.2.2.2.2 hnz, fun j hj => ?_⟩
          have hj0 : j = 0 := by omega
          subst hj0
          simp only [Nat.zero_mul, Nat.add_zero]
          left; refine ⟨rfl, fun sz s i_in hpre => ?_⟩
          have F := extract_pre_facts hC hpre
          have hvim := (hpre_all sz s i_in hpre).1
          have hev := eval_all_ops (M₀ := M₀) hC F hcx_lt hcy_lt hcz_lt ht_lt rfl rfl rfl rfl hp_ok
          have hoc := sem_outputCell (M₀ := M₀) F (m := (L.cta c.val).ctaid.x)
            (b := (L.cta c.val).ctaid.z) (h := (L.cta c.val).ctaid.y)
            (by rw [← F.hgx]; exact hcx_lt) (by rw [← F.hgz]; exact hcz_lt) (by rw [← F.hgy]; exact hcy_lt)
          have hmem := outputCell_inMem hvim hoc
          have heq := Option.some.inj ((hev₀.2.2.2.2.2.2 hnz).symm.trans (hev.2.2.2.2.2.2 hnz))
          have hmod : (paramInt L 216 .w64 + (((L.cta c.val).ctaid.y : ℤ) +
              ((L.cta c.val).ctaid.z : ℤ) * (sz.H : ℤ) +
              ((L.cta c.val).ctaid.x : ℤ) * (sz.H : ℤ) * (sz.B : ℤ)) * 4) % 2 ^ 64 =
              paramInt L 216 .w64 + (((L.cta c.val).ctaid.y : ℤ) +
              ((L.cta c.val).ctaid.z : ℤ) * (sz.H : ℤ) +
              ((L.cta c.val).ctaid.x : ℤ) * (sz.H : ℤ) * (sz.B : ℤ)) * 4 :=
            Int.emod_eq_of_lt hmem.1 (by simp only [Width.bytes] at hmem; omega)
          have hpZ_eq : (((paramInt L 216 .w64 + (((L.cta c.val).ctaid.y : ℤ) +
              ((L.cta c.val).ctaid.z : ℤ) * (sz₀.H : ℤ) +
              ((L.cta c.val).ctaid.x : ℤ) * (sz₀.H : ℤ) * (sz₀.B : ℤ)) * 4) % 2 ^ 64).toNat : ℤ) =
              paramInt L 216 .w64 + (((L.cta c.val).ctaid.y : ℤ) +
              ((L.cta c.val).ctaid.z : ℤ) * (sz.H : ℤ) +
              ((L.cta c.val).ctaid.x : ℤ) * (sz.H : ℤ) * (sz.B : ℤ)) * 4 := by
            rw [heq, hmod, Int.toNat_of_nonneg hmem.1]
          rwa [hpZ_eq])
      hm8
      ⟨2 ^ 64 + 16,
        fun b w haw => by
          have hvim₀ := (hpre_all sz₀ s₀ i₀ hpre₀).1
          rcases haw with ⟨rfl, hoc⟩ | ⟨rfl, _, hoc2⟩
          · have hm := outputCell_inMem hvim₀ (hoc sz₀ s₀ i₀ hpre₀)
            have hw : Width.w32.bytes = 4 := rfl
            rw [hw] at hm
            have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
            left; exact Nat.le_trans hm2 (Nat.le_add_right _ _)
          · have hm := outputCell_inMem hvim₀ (hoc2 sz₀ s₀ i₀ hpre₀)
            have hw : Width.w32.bytes = 4 := rfl
            rw [hw] at hm
            have hm2 : b + 8 ≤ 2 ^ 64 := by
              have h' : b + 4 + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
              exact Nat.add_assoc b 4 4 ▸ h'
            left; exact Nat.le_trans hm2 (Nat.le_add_right _ _),
        fun b w d haw _ _ _ => by
          have hvim₀ := (hpre_all sz₀ s₀ i₀ hpre₀).1
          rcases haw with ⟨rfl, hoc⟩ | ⟨rfl, _, hoc2⟩
          · have hm := outputCell_inMem hvim₀ (hoc sz₀ s₀ i₀ hpre₀)
            have hw : Width.w32.bytes = 4 := rfl
            rw [hw] at hm
            have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
            exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hm2 (Nat.lt_add_of_pos_right (by decide)))
          · have hm := outputCell_inMem hvim₀ (hoc2 sz₀ s₀ i₀ hpre₀)
            have hw : Width.w32.bytes = 4 := rfl
            rw [hw] at hm
            have hm2 : b + 8 ≤ 2 ^ 64 := by
              have h' : b + 4 + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
              exact Nat.add_assoc b 4 4 ▸ h'
            exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hm2 (Nat.lt_add_of_pos_right (by decide)))⟩
      hsteps
    refine ⟨?_, hmain.2⟩
    intro a ha
    have hfar : ∀ b w, AllowedWrite L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
      intro b w haw
      rcases haw with ⟨rfl, hoc⟩ | ⟨rfl, hoc1, hoc2⟩
      · have h1 := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (Or.inl (hoc sz₀ s₀ i₀ hpre₀))
        simp only [Width.bytes] at h1 ⊢
        rcases h1 with h1 | h1
        · right; exact_mod_cast h1
        · left; exact_mod_cast h1
      · have h1 := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (Or.inl (hoc1 sz₀ s₀ i₀ hpre₀))
        have h2 := ha sz₀ s₀ i₀ hpre₀ ((b + 4 : ℕ) : ℤ) .w32 (Or.inl (hoc2 sz₀ s₀ i₀ hpre₀))
        simp only [Width.bytes, Nat.cast_add, Nat.cast_ofNat] at h1 h2 ⊢
        rcases h1 with h1 | h1
        · right; exact_mod_cast h1
        · rcases h2 with h2 | h2
          · omega
          · left
            have h3 : (b : ℤ) + 8 ≤ (a : ℤ) := by omega
            exact_mod_cast h3
    exact hmain.1 a hfar (fun base d lo hi hbase hlt => hnp a base d lo hi hbase hlt)

end ConcreteProof

#print axioms sgrid_frame_and_footprint

end FA_3.FlashAttnBwdPreprocess.«86c56b7081».Concrete
