import Lowered.CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_preprocess.FlashAttentionBackwardPreprocess.sm100.FlashAttentionBackwardPreprocess
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.SummaryTactic

/-! Concrete multi-CTA `SGridStep*` global frame & footprint soundness proof for FlashAttention-4
`FlashAttentionBackwardPreprocess` (`sm100`, `sm100_8244a92ccb`), connecting the compiled PTX directly
(`stmt_of% ptx` → `fpExecStmt` → `SGridStep*`) to `(memSpec).frame L M₀ (CellFnMem.of g.global)`
and `AsyncOpAllowed` (all 25 global stores — 8 scalar `mPdPsum`, 16 `v2.b64` `mdQaccum`, and
1 scalar `mLSElog2` — write `OutputBufferCell`s of `mPdPsum`, `mdQaccum`, and `mLSElog2`).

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
open kernel_cutlass_kernel_flash_attncuteflash_bwd_preprocessFlashAttentionBackwardPreprocess_object_at__tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gmemalign16oi64div81i64div_0
open CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_preprocess
  (FlashAttentionBackwardPreprocess_spec)

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_pr.sm100_8244a92ccb.Concrete

def ptx : String :=
  include_str "../../kernel.ptx"

/-- Concrete compiled PTX `Stmt` of `FlashAttentionBackwardPreprocess` (`sm100`, `sm100_8244a92ccb`). -/
def body : Stmt :=
  stmt_of% ptx "kernel_cutlass_kernel_flash_attncuteflash_bwd_preprocessFlashAttentionBackwardPreprocess_object_at__tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gmemalign16oi64div81i64div_0"

/-! ## 1. Single-`rfl` Concrete PTX Footprint Certificate (All 25 Global Stores) -/

private def t0 : SymTerm :=
  .app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 3)) (.const 120)
private def t1 : SymTerm :=
  .app1 .pnot (.app2 (.setp .ne ⟨.b, .w32⟩) t0 (.const 0))
private def t2 : SymTerm := .app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidZ))
private def t3 : SymTerm := .app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidY))
private def t4 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 7)
private def t5 : SymTerm := .app1 (.cvt false .w32 false .w64 .w64) t4
private def t6 : SymTerm := .app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 4)
private def t7 : SymTerm := .app1 (.cvt false .w32 false .w64 .w64) t6
private def t8 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 96 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 128 .w64)) t2
          (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 120 .w64)) t3 t5))
        t7)
      (.const 2))
private def pdpAddr (r : ℕ) : SymTerm :=
  if r = 0 then t8 else .app2 (.ibin .add ⟨.b, .w64⟩) t8 (.const ((64 * r : ℕ) : ℤ))

private def t37 : SymTerm :=
  .app1 (.cvt false .w32 false .w64 .w64)
    (.app2 (.ibin .or ⟨.b, .w32⟩)
      (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 2))
      (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 14)))
private def t38 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 216 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 248 .w64)) t2
        (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 240 .w64)) t3 t37))
      (.const 2))
private def dqaBase (g : ℕ) : SymTerm :=
  if g = 0 then t38 else .app2 (.ibin .add ⟨.b, .w64⟩) t38 (.const ((4096 * g : ℕ) : ℤ))

private def t184 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.const 127)
private def t185 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) t5 (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .tidX)))
private def lseLog2Guard : SymTerm :=
  .app1 .pnot
    (.app2 (.setp .le ⟨.s, .w32⟩)
      (.app2 (.shl ⟨.b, .w32⟩)
        (.app2 (.ibin .sub ⟨.s, .w32⟩)
          (.app2 (.shr ⟨.u, .w32⟩)
            (.app2 (.ibin .add ⟨.s, .w32⟩) t184
              (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) t184 (.const 31)) (.const 25)))
            (.const 7))
          (.var (.sreg .ctaidX)))
        (.const 7))
      (.var (.sreg .tidX)))
private def lseLog2Addr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 176 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩) t185 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 200 .w64)) t3))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 208 .w64)) t2))
      (.const 2))

private def matchOp (k : ℕ) (op : SymTmaOp) : Bool :=
  if k < 8 then
    match op with
    | .memStore _ [g] addr .w32 1 => symTermEq g t1 && symTermEq addr (pdpAddr k)
    | _ => false
  else if k < 24 then
    match op with
    | .memStore _ [] addr .w64 2 => symTermEq addr (dqaBase (k - 8))
    | _ => false
  else if k = 24 then
    match op with
    | .memStore _ [g] addr .w32 1 => symTermEq g lseLog2Guard && symTermEq addr lseLog2Addr
    | _ => false
  else false

private def checkOps : ℕ → List SymTmaOp → Bool
  | k, [] => decide (k = 25)
  | k, op :: rest => decide (k < 25) && matchOp k op && checkOps (k + 1) rest

private def checkFp : Option FpExecOut → Bool
  | some out => out.loops.isEmpty && checkOps 0 out.ops
  | none => false

set_option maxHeartbeats 8000000 in
/-- Kernel-verified single-`rfl` footprint extraction over `body` (`stmt_of% ptx`):
zero loops, 8 scalar `mPdPsum` stores (`r = 0..7`), 16 `st.global.v2.b64` `mdQaccum`
stores (`g = 0..15`), and 1 scalar `mLSElog2` store. -/
private theorem checkFp_eq :
    checkFp (fpExecStmt (stmtAsyncDsts body) [] [] [] body) = true := by
  rfl

private theorem mem_of_checkOps {ops : List SymTmaOp} :
    ∀ {k : ℕ}, checkOps k ops = true →
      ∀ op ∈ ops,
        (∃ r, r < 8 ∧ ∃ site, op = .memStore site [t1] (pdpAddr r) .w32 1) ∨
        (∃ g, g < 16 ∧ ∃ site, op = .memStore site [] (dqaBase g) .w64 2) ∨
        (∃ site, op = .memStore site [lseLog2Guard] lseLog2Addr .w32 1) := by
  induction ops with
  | nil => intro _ _ _ h; cases h
  | cons op rest ih =>
    intro k hchk op' hop'
    simp only [checkOps, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hk, hm⟩, hrest_chk⟩ := hchk
    rcases List.mem_cons.mp hop' with rfl | hrest
    · unfold matchOp at hm
      split_ifs at hm with h8 h24 he24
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
                have hg := (symTermEq_iff g t1).mp hm.1
                have ha := (symTermEq_iff addr (pdpAddr k)).mp hm.2
                subst hg; subst ha
                exact Or.inl ⟨k, h8, site, rfl⟩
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
              have ha := (symTermEq_iff addr (dqaBase (k - 8))).mp hm
              subst ha
              exact Or.inr (Or.inl ⟨k - 8, by omega, site, rfl⟩)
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
                have hg := (symTermEq_iff g lseLog2Guard).mp hm.1
                have ha := (symTermEq_iff addr lseLog2Addr).mp hm.2
                subst hg; subst ha
                exact Or.inr (Or.inr ⟨site, rfl⟩)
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

/-! ## 3. Local `evalInt` Helpers & Spec Precondition Extraction -/

private theorem evalInt_shr32_s {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    {k : ℕ} (hk : k ≤ 32) (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shr ⟨.s, .w32⟩) a (.const k)) =
      some ((toSigned .w32 x / 2 ^ k) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_shr, Fn2.eval, ITy.read, ↓reduceIte, Width.bits, Int.toNat_natCast,
    Nat.min_eq_left hk, Option.map_some]

private theorem mod_add_left (a b n : ℤ) : (a % n + b) % n = (a + b) % n := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem mod_add_right (a b n : ℤ) : (a + b % n) % n = (a + b) % n := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem mod64_signed_linear3 (base a b c s1 s2 : ℤ) (k : ℤ) :
    (base + (a + b * s1 + c * s2) * k) % 2 ^ 64 =
    (base + (a + b * signedBits .w64 s1 + c * signedBits .w64 s2) * k) % 2 ^ 64 := by
  have hm : ∀ u v : ℤ, (u * signedBits .w64 v) % 2 ^ 64 = (u * v) % 2 ^ 64 := fun u v => by
    rw [Int.mul_emod, signedBits_eq_toSigned, show (2 : ℤ) ^ 64 = 2 ^ Width.w64.bits from rfl,
        toSigned_emod .w64 v, ← Int.mul_emod]
  have hsum : (a + b * signedBits .w64 s1 + c * signedBits .w64 s2) % 2 ^ 64 =
      (a + b * s1 + c * s2) % 2 ^ 64 := by
    conv_lhs =>
      rw [Int.add_emod (a + _) (c * _), Int.add_emod a (b * _), hm, hm,
          ← Int.add_emod a (b * _), ← Int.add_emod (a + _) (c * _)]
  rw [Int.add_emod, Int.mul_emod, ← hsum, ← Int.mul_emod, ← Int.add_emod]

/-- Every 4-byte `w32` cell or packed 8-byte `w64` pair of consecutive `w32` cells in one of the
kernel's output buffers (`mPdPsum`, `mLSElog2`, `mdQaccum`). -/
def OutputBufSpanOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  (w = .w32 ∧
    (∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L (b : ℤ) .w32)) ∨
  (w = .w64 ∧
    (∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L (b : ℤ) .w32 ∧
      OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L ((b + 4 : ℕ) : ℤ) .w32))

private abbrev p0Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_preprocessFlashAttentionBackwardPreprocess_object_at__tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gmemalign16oi64div81i64div_0_param_0"
private abbrev p1Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_preprocessFlashAttentionBackwardPreprocess_object_at__tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gmemalign16oi64div81i64div_0_param_1"
private abbrev p2Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_preprocessFlashAttentionBackwardPreprocess_object_at__tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gmemalign16oi64div81i64div_0_param_2"
private abbrev p3Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_preprocessFlashAttentionBackwardPreprocess_object_at__tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gmemalign16oi64div81i64div_0_param_3"
private abbrev p4Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_preprocessFlashAttentionBackwardPreprocess_object_at__tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gmemalign16oi64div81i64div_0_param_4"
private abbrev p5Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_preprocessFlashAttentionBackwardPreprocess_object_at__tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gmemalign16oi64div81i64div_0_param_5"

private theorem h_mO_sh0_str : ((Layout.Expr.var "mO.shape").get (.lit 0)).toString = "mO.shape[0]" := rfl
private theorem h_mO_sh1_str : ((Layout.Expr.var "mO.shape").get (.lit 1)).toString = "mO.shape[1]" := rfl
private theorem h_mO_sh2_str : ((Layout.Expr.var "mO.shape").get (.lit 2)).toString = "mO.shape[2]" := rfl
private theorem h_mO_sh3_str : ((Layout.Expr.var "mO.shape").get (.lit 3)).toString = "mO.shape[3]" := rfl
private theorem h_mdO_sh0_str : ((Layout.Expr.var "mdO.shape").get (.lit 0)).toString = "mdO.shape[0]" := rfl
private theorem h_mdO_sh1_str : ((Layout.Expr.var "mdO.shape").get (.lit 1)).toString = "mdO.shape[1]" := rfl
private theorem h_mdO_sh2_str : ((Layout.Expr.var "mdO.shape").get (.lit 2)).toString = "mdO.shape[2]" := rfl
private theorem h_mdO_sh3_str : ((Layout.Expr.var "mdO.shape").get (.lit 3)).toString = "mdO.shape[3]" := rfl
private theorem h_mPdP_sh0_str : ((Layout.Expr.var "mPdPsum.shape").get (.lit 0)).toString = "mPdPsum.shape[0]" := rfl
private theorem h_mPdP_sh1_str : ((Layout.Expr.var "mPdPsum.shape").get (.lit 1)).toString = "mPdPsum.shape[1]" := rfl
private theorem h_mPdP_sh2_str : ((Layout.Expr.var "mPdPsum.shape").get (.lit 2)).toString = "mPdPsum.shape[2]" := rfl
private theorem h_mLSE_sh0_str : ((Layout.Expr.var "mLSE.shape").get (.lit 0)).toString = "mLSE.shape[0]" := rfl
private theorem h_mLSE_sh1_str : ((Layout.Expr.var "mLSE.shape").get (.lit 1)).toString = "mLSE.shape[1]" := rfl
private theorem h_mLSE_sh2_str : ((Layout.Expr.var "mLSE.shape").get (.lit 2)).toString = "mLSE.shape[2]" := rfl
private theorem h_mLSE_st0_str : ((Layout.Expr.var "mLSE.stride").get (.lit 0)).toString = "mLSE.stride[0]" := rfl
private theorem h_mLSE2_sh0_str : ((Layout.Expr.var "mLSElog2.shape").get (.lit 0)).toString = "mLSElog2.shape[0]" := rfl
private theorem h_mLSE2_sh1_str : ((Layout.Expr.var "mLSElog2.shape").get (.lit 1)).toString = "mLSElog2.shape[1]" := rfl
private theorem h_mLSE2_sh2_str : ((Layout.Expr.var "mLSElog2.shape").get (.lit 2)).toString = "mLSElog2.shape[2]" := rfl
private theorem h_mLSE2_st0_str : ((Layout.Expr.var "mLSElog2.stride").get (.lit 0)).toString = "mLSElog2.stride[0]" := rfl
private theorem h_mdQa_sh0_str : ((Layout.Expr.var "mdQaccum.shape").get (.lit 0)).toString = "mdQaccum.shape[0]" := rfl
private theorem h_mdQa_sh1_str : ((Layout.Expr.var "mdQaccum.shape").get (.lit 1)).toString = "mdQaccum.shape[1]" := rfl
private theorem h_mdQa_sh2_str : ((Layout.Expr.var "mdQaccum.shape").get (.lit 2)).toString = "mdQaccum.shape[2]" := rfl
private theorem h_mdQa_st0_str : ((Layout.Expr.var "mdQaccum.stride").get (.lit 0)).toString = "mdQaccum.stride[0]" := rfl

private theorem h_mO_sh0_val : binding "mO.shape[0]" = some (.param p0Name 8 (.int .w32 true)) := rfl
private theorem h_mO_sh1_val : binding "mO.shape[1]" = some (.param p0Name 12 (.int .w32 true)) := rfl
private theorem h_mO_sh2_val : binding "mO.shape[2]" = some (.param p0Name 16 (.int .w32 true)) := rfl
private theorem h_mO_sh3_val : binding "mO.shape[3]" = some (.param p0Name 20 (.int .w32 true)) := rfl
private theorem h_mdO_sh0_val : binding "mdO.shape[0]" = some (.param p1Name 8 (.int .w32 true)) := rfl
private theorem h_mdO_sh1_val : binding "mdO.shape[1]" = some (.param p1Name 12 (.int .w32 true)) := rfl
private theorem h_mdO_sh2_val : binding "mdO.shape[2]" = some (.param p1Name 16 (.int .w32 true)) := rfl
private theorem h_mdO_sh3_val : binding "mdO.shape[3]" = some (.param p1Name 20 (.int .w32 true)) := rfl
private theorem h_mPdP_sh0_val : binding "mPdPsum.shape[0]" = some (.param p2Name 8 (.int .w32 true)) := rfl
private theorem h_mPdP_sh1_val : binding "mPdPsum.shape[1]" = some (.param p2Name 12 (.int .w32 true)) := rfl
private theorem h_mPdP_sh2_val : binding "mPdPsum.shape[2]" = some (.param p2Name 16 (.int .w32 true)) := rfl
private theorem h_mPdP_st0_val : binding "mPdPsum.stride[0]" = some (.compileTime 1) := rfl
private theorem h_mPdP_st1_val : binding "mPdPsum.stride[1]" = some (.param p2Name 24 (.int .w64 true)) := rfl
private theorem h_mPdP_st2_val : binding "mPdPsum.stride[2]" = some (.param p2Name 32 (.int .w64 true)) := rfl
private theorem h_mLSE_sh0_val : binding "mLSE.shape[0]" = some (.param p3Name 8 (.int .w32 true)) := rfl
private theorem h_mLSE_sh1_val : binding "mLSE.shape[1]" = some (.param p3Name 12 (.int .w32 true)) := rfl
private theorem h_mLSE_sh2_val : binding "mLSE.shape[2]" = some (.param p3Name 16 (.int .w32 true)) := rfl
private theorem h_mLSE_st0_val : binding "mLSE.stride[0]" = some (.compileTime 1) := rfl
private theorem h_mLSE2_sh0_val : binding "mLSElog2.shape[0]" = some (.param p4Name 8 (.int .w32 true)) := rfl
private theorem h_mLSE2_sh1_val : binding "mLSElog2.shape[1]" = some (.param p4Name 12 (.int .w32 true)) := rfl
private theorem h_mLSE2_sh2_val : binding "mLSElog2.shape[2]" = some (.param p4Name 16 (.int .w32 true)) := rfl
private theorem h_mLSE2_st0_val : binding "mLSElog2.stride[0]" = some (.compileTime 1) := rfl
private theorem h_mLSE2_st1_val : binding "mLSElog2.stride[1]" = some (.param p4Name 24 (.int .w64 true)) := rfl
private theorem h_mLSE2_st2_val : binding "mLSElog2.stride[2]" = some (.param p4Name 32 (.int .w64 true)) := rfl
private theorem h_mdQa_sh0_val : binding "mdQaccum.shape[0]" = some (.param p5Name 8 (.int .w32 true)) := rfl
private theorem h_mdQa_sh1_val : binding "mdQaccum.shape[1]" = some (.param p5Name 12 (.int .w32 true)) := rfl
private theorem h_mdQa_sh2_val : binding "mdQaccum.shape[2]" = some (.param p5Name 16 (.int .w32 true)) := rfl
private theorem h_mdQa_st0_val : binding "mdQaccum.stride[0]" = some (.compileTime 1) := rfl
private theorem h_mdQa_st1_val : binding "mdQaccum.stride[1]" = some (.param p5Name 24 (.int .w64 true)) := rfl
private theorem h_mdQa_st2_val : binding "mdQaccum.stride[2]" = some (.param p5Name 32 (.int .w64 true)) := rfl

private theorem cuda_param_facts {L : Launch 𝕜} (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    {srcName ptxName : String} {fieldOff : Nat} {ty : SrcType} {fp : Param} {w : Width}
    (hbind : binding srcName = some (.param ptxName fieldOff ty))
    (hfp : fp ∈ params) (hnm : fp.name = ptxName) (hw : ty.ptxWidth = some w)
    (hnf : ∀ fmt, ty ≠ .float fmt) :
    MemRead.load L.param (fp.offset + fieldOff) w = some (.int (paramInt L (fp.offset + fieldOff) w)) ∧
      MemRead.intAt? L.param (fp.offset + fieldOff) w = some (paramInt L (fp.offset + fieldOff) w) ∧
      0 ≤ paramInt L (fp.offset + fieldOff) w ∧ paramInt L (fp.offset + fieldOff) w < 2 ^ w.bits := by
  have h := hC.2.2.2.2 srcName ptxName fieldOff ty hbind fp hfp hnm
  cases ty with
  | float fmt => exact absurd rfl (hnf fmt)
  | int _ _ | bool | pointer _ =>
    obtain ⟨_z, _hc, _h0, _hlt⟩ := h w hw
    have _hload := (fun {a} (hc : MemRead.cellAt? L.param a w = some (.int _z)) => show MemRead.load L.param a w = some (.int _z) from by unfold MemRead.load; rw [hc]; rfl) _hc
    have _hint := (fun {a} (hl : MemRead.load L.param a w = some (.int _z)) => show MemRead.intAt? L.param a w = some _z from by simp [MemRead.intAt?, hl]) _hload
    have _hp := (fun {a} (hi : MemRead.intAt? L.param a w = some _z) => show paramInt L a w = _z from by simp [paramInt, Mem.intAt?, hi]) _hint
    exact ⟨by rw [_hp]; exact _hload, by rw [_hp]; exact _hint, by rw [_hp]; exact _h0, by rw [_hp]; exact _hlt⟩

private theorem of_ite_not_zero {P : Prop} [Decidable P] {r : Option (SrcValue 𝕜)} {c : ExtReal 𝕜}
    (h : (if ¬ P then some (SrcValue.int (𝕜 := 𝕜) 0) else r) = some (.int 1) ∨
         ∃ x, (if ¬ P then some (SrcValue.int (𝕜 := 𝕜) 0) else r) = some (.real x) ∧ x = c) :
    P ∧ (r = some (.int 1) ∨ ∃ x, r = some (.real x) ∧ x = c) := by
  by_cases hp : P
  · simp only [hp, not_true_eq_false, ↓reduceIte] at h; exact ⟨hp, h⟩
  · simp only [hp, not_false_eq_true, ↓reduceIte] at h
    rcases h with h | ⟨_, h, _⟩ <;> cases h

private theorem of_ite_one_zero {P : Prop} [Decidable P] {c : ExtReal 𝕜}
    (h : some (SrcValue.int (𝕜 := 𝕜) (if P then 1 else 0)) = some (.int 1) ∨
         ∃ x, some (SrcValue.int (𝕜 := 𝕜) (if P then 1 else 0)) = some (.real x) ∧ x = c) : P := by
  by_cases hp : P
  · exact hp
  · simp only [hp, ↓reduceIte] at h
    rcases h with h | ⟨_, h, _⟩ <;> cases h

private def isTruthy (e : Option (SrcValue 𝕜)) : Prop :=
  ∃ v, e.bind SrcValue.toInt = some v ∧ v ≠ 0

private theorem isTruthy_of_boolify_or {e : Option (SrcValue 𝕜)} {c : ExtReal 𝕜}
    (h : (e.bind fun a => (match a with | .int v => some v | .pointer v _ => some v | .real _ => none | .str _ => none).bind
          fun x => some (SrcValue.int (𝕜 := 𝕜) (if ¬x = 0 then 1 else 0))) = some (.int 1) ∨
         ∃ r, (e.bind fun a => (match a with | .int v => some v | .pointer v _ => some v | .real _ => none | .str _ => none).bind
          fun x => some (SrcValue.int (𝕜 := 𝕜) (if ¬x = 0 then 1 else 0))) = some (.real r) ∧ r = c) :
    isTruthy e := by
  rcases h with h | ⟨r, h, _⟩
  · cases e with
    | none => simp at h
    | some a => cases a with
      | int v =>
        simp only [Option.bind_some, Option.some.injEq, SrcValue.int.injEq] at h
        refine ⟨v, rfl, ?_⟩; split_ifs at h <;> omega
      | pointer v _ =>
        simp only [Option.bind_some, Option.some.injEq, SrcValue.int.injEq] at h
        refine ⟨v, rfl, ?_⟩; split_ifs at h <;> omega
      | real _ => simp at h
      | str _ => simp at h
  · cases e with
    | none => simp at h
    | some a => cases a <;> simp at h

private theorem isTruthy_of_boolify {e : Option (SrcValue 𝕜)}
    (h : isTruthy (e.bind fun a => (match a with | .int v => some v | .pointer v _ => some v | .real _ => none | .str _ => none).bind
          fun x => some (SrcValue.int (𝕜 := 𝕜) (if ¬x = 0 then 1 else 0)))) :
    isTruthy e := by
  rcases h with ⟨w, hw, hne⟩
  cases e with
  | none => simp at hw
  | some a => cases a with
    | int v =>
      simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at hw
      refine ⟨v, rfl, ?_⟩; split_ifs at hw <;> omega
    | pointer v _ =>
      simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at hw
      refine ⟨v, rfl, ?_⟩; split_ifs at hw <;> omega
    | real _ => simp at hw
    | str _ => simp at hw

private theorem isTruthy_of_bind_and {e f : Option (SrcValue 𝕜)}
    (h : isTruthy (e.bind fun a => (match a with | .int v => some v | .pointer v _ => some v | .real _ => none | .str _ => none).bind
          fun x => if x = 0 then some (SrcValue.int (𝕜 := 𝕜) 0) else f)) :
    isTruthy e ∧ isTruthy f := by
  rcases h with ⟨w, hw, hne⟩
  cases e with
  | none => simp at hw
  | some a => cases a with
    | int v =>
      simp only [Option.bind_some] at hw
      by_cases hv : v = 0
      · simp [hv, SrcValue.toInt] at hw; exact absurd hw.symm hne
      · simp only [hv, ↓reduceIte] at hw; exact ⟨⟨v, rfl, hv⟩, ⟨w, hw, hne⟩⟩
    | pointer v _ =>
      simp only [Option.bind_some] at hw
      by_cases hv : v = 0
      · simp [hv, SrcValue.toInt] at hw; exact absurd hw.symm hne
      · simp only [hv, ↓reduceIte] at hw; exact ⟨⟨v, rfl, hv⟩, ⟨w, hw, hne⟩⟩
    | real _ => simp at hw
    | str _ => simp at hw

private theorem isTruthy_of_ite_not_zero {P : Prop} [Decidable P] {e : Option (SrcValue 𝕜)}
    (h : isTruthy (if ¬ P then some (SrcValue.int (𝕜 := 𝕜) 0) else e)) :
    P ∧ isTruthy e := by
  by_cases hp : P
  · simp only [hp, not_true_eq_false, ↓reduceIte] at h; exact ⟨hp, h⟩
  · simp only [hp, not_false_eq_true, ↓reduceIte, isTruthy, Option.bind_some, SrcValue.toInt, Option.some.injEq] at h
    rcases h with ⟨v, hv, hne⟩; exact absurd hv.symm hne

private theorem isTruthy_of_ite_one_zero {P : Prop} [Decidable P]
    (h : isTruthy (some (SrcValue.int (𝕜 := 𝕜) (if P then 1 else 0)))) : P := by
  by_cases hp : P
  · exact hp
  · simp only [hp, ↓reduceIte, isTruthy, Option.bind_some, SrcValue.toInt, Option.some.injEq] at h
    rcases h with ⟨v, hv, hne⟩; exact absurd hv.symm hne

private theorem isTruthy_of_ite_eq0 {P Q : Prop} [Decidable P] [Decidable Q]
    (h : isTruthy (if (if P then (1 : ℤ) else 0) = 0 then some (SrcValue.int (𝕜 := 𝕜) 0)
                   else some (SrcValue.int (𝕜 := 𝕜) (if ¬(if Q then (1 : ℤ) else 0) = 0 then 1 else 0)))) : Q := by
  by_cases hQ : Q
  · exact hQ
  · by_cases hP : P <;> simp [hP, hQ, isTruthy, SrcValue.toInt] at h

private theorem signed32_eq_nat {x : ℤ} {n : ℕ} (hx0 : 0 ≤ x) (hx32 : x < 2 ^ 32)
    (h : signedBits .w32 x = (n : ℤ)) : x = (n : ℤ) ∧ n < 2 ^ 31 := by
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at h
  split_ifs at h <;> omega

private theorem signed32_eq_signed32 {x y : ℤ} (hx0 : 0 ≤ x) (hx32 : x < 2 ^ 32)
    (hy0 : 0 ≤ y) (hy32 : y < 2 ^ 32) (h : signedBits .w32 x = signedBits .w32 y) : x = y := by
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at h
  split_ifs at h <;> omega

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hntid     : L.ntid = some ⟨256, 1, 1⟩
  hload_8   : MemRead.load L.param 8 .w32 = some (.int (paramInt L 8 .w32))
  h8_0      : 0 ≤ paramInt L 8 .w32
  h8_32     : paramInt L 8 .w32 < 2 ^ 32
  -- mPdPsum (param_2: 96..136)
  hload_96  : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64))
  hint_96   : MemRead.intAt? L.param 96 .w64 = some (paramInt L 96 .w64)
  h96_0     : 0 ≤ paramInt L 96 .w64
  h96_64    : paramInt L 96 .w64 < 2 ^ 64
  hint_104  : MemRead.intAt? L.param 104 .w32 = some ((L.nctaid.x * 128 : ℕ) : ℤ)
  hint_108  : MemRead.intAt? L.param 108 .w32 = some (sz.H : ℤ)
  hint_112  : MemRead.intAt? L.param 112 .w32 = some (sz.B : ℤ)
  hload_120 : MemRead.load L.param 120 .w64 = some (.int (paramInt L 120 .w64))
  hint_120  : MemRead.intAt? L.param 120 .w64 = some (paramInt L 120 .w64)
  h120_0    : 0 ≤ paramInt L 120 .w64
  h120_64   : paramInt L 120 .w64 < 2 ^ 64
  hload_128 : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hint_128  : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64)
  h128_0    : 0 ≤ paramInt L 128 .w64
  h128_64   : paramInt L 128 .w64 < 2 ^ 64
  -- mLSElog2 (param_4: 176..216)
  hload_176 : MemRead.load L.param 176 .w64 = some (.int (paramInt L 176 .w64))
  hint_176  : MemRead.intAt? L.param 176 .w64 = some (paramInt L 176 .w64)
  h176_0    : 0 ≤ paramInt L 176 .w64
  h176_64   : paramInt L 176 .w64 < 2 ^ 64
  hint_184  : MemRead.intAt? L.param 184 .w32 = some ((L.nctaid.x * 128 : ℕ) : ℤ)
  hint_188  : MemRead.intAt? L.param 188 .w32 = some (sz.H : ℤ)
  hint_192  : MemRead.intAt? L.param 192 .w32 = some (sz.B : ℤ)
  hload_200 : MemRead.load L.param 200 .w64 = some (.int (paramInt L 200 .w64))
  hint_200  : MemRead.intAt? L.param 200 .w64 = some (paramInt L 200 .w64)
  h200_0    : 0 ≤ paramInt L 200 .w64
  h200_64   : paramInt L 200 .w64 < 2 ^ 64
  hload_208 : MemRead.load L.param 208 .w64 = some (.int (paramInt L 208 .w64))
  hint_208  : MemRead.intAt? L.param 208 .w64 = some (paramInt L 208 .w64)
  h208_0    : 0 ≤ paramInt L 208 .w64
  h208_64   : paramInt L 208 .w64 < 2 ^ 64
  -- mdQaccum (param_5: 216..256)
  hload_216 : MemRead.load L.param 216 .w64 = some (.int (paramInt L 216 .w64))
  hint_216  : MemRead.intAt? L.param 216 .w64 = some (paramInt L 216 .w64)
  h216_0    : 0 ≤ paramInt L 216 .w64
  h216_64   : paramInt L 216 .w64 < 2 ^ 64
  hint_224  : MemRead.intAt? L.param 224 .w32 = some ((L.nctaid.x * 16384 : ℕ) : ℤ)
  hint_228  : MemRead.intAt? L.param 228 .w32 = some (sz.H : ℤ)
  hint_232  : MemRead.intAt? L.param 232 .w32 = some (sz.B : ℤ)
  hload_240 : MemRead.load L.param 240 .w64 = some (.int (paramInt L 240 .w64))
  hint_240  : MemRead.intAt? L.param 240 .w64 = some (paramInt L 240 .w64)
  h240_0    : 0 ≤ paramInt L 240 .w64
  h240_64   : paramInt L 240 .w64 < 2 ^ 64
  hload_248 : MemRead.load L.param 248 .w64 = some (.int (paramInt L 248 .w64))
  hint_248  : MemRead.intAt? L.param 248 .w64 = some (paramInt L 248 .w64)
  h248_0    : 0 ≤ paramInt L 248 .w64
  h248_64   : paramInt L 248 .w64 < 2 ^ 64
  -- Sizes & grid
  hB_lt     : sz.B < 2 ^ 31
  hH_lt     : sz.H < 2 ^ 31
  hDqa0_lt  : L.nctaid.x * 16384 < 2 ^ 31
  h_seq     : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = signedBits .w32 (paramInt L 8 .w32)
  h_gx      : (L.nctaid.x : ℤ) = (signedBits .w32 (paramInt L 8 .w32) + 128 - 1).tdiv 128
  h_gy      : L.nctaid.y = sz.H
  h_gz      : L.nctaid.z = sz.B

set_option maxHeartbeats 1600000 in
private theorem extract_concrete_pre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  let fp0 : Param := params[0]'(by decide)
  let fp1 : Param := params[1]'(by decide)
  let fp2 : Param := params[2]'(by decide)
  let fp3 : Param := params[3]'(by decide)
  let fp4 : Param := params[4]'(by decide)
  let fp5 : Param := params[5]'(by decide)
  have hfp0 : fp0 ∈ params := List.Mem.head _
  have hfp1 : fp1 ∈ params := List.Mem.tail _ (List.Mem.head _)
  have hfp2 : fp2 ∈ params := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have hfp3 : fp3 ∈ params := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hfp4 : fp4 ∈ params := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have hfp5 : fp5 ∈ params := List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have f8   := cuda_param_facts hC (srcName := "mO.shape[0]") (fp := fp0) rfl hfp0 rfl rfl (fun _ h => nomatch h)
  have f12  := cuda_param_facts hC (srcName := "mO.shape[1]") (fp := fp0) rfl hfp0 rfl rfl (fun _ h => nomatch h)
  have f16  := cuda_param_facts hC (srcName := "mO.shape[2]") (fp := fp0) rfl hfp0 rfl rfl (fun _ h => nomatch h)
  have f20  := cuda_param_facts hC (srcName := "mO.shape[3]") (fp := fp0) rfl hfp0 rfl rfl (fun _ h => nomatch h)
  have f56  := cuda_param_facts hC (srcName := "mdO.shape[0]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f60  := cuda_param_facts hC (srcName := "mdO.shape[1]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f64  := cuda_param_facts hC (srcName := "mdO.shape[2]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f68  := cuda_param_facts hC (srcName := "mdO.shape[3]") (fp := fp1) rfl hfp1 rfl rfl (fun _ h => nomatch h)
  have f96  := cuda_param_facts hC (srcName := "mPdPsum") (fp := fp2) rfl hfp2 rfl rfl (fun _ h => nomatch h)
  have f104 := cuda_param_facts hC (srcName := "mPdPsum.shape[0]") (fp := fp2) rfl hfp2 rfl rfl (fun _ h => nomatch h)
  have f108 := cuda_param_facts hC (srcName := "mPdPsum.shape[1]") (fp := fp2) rfl hfp2 rfl rfl (fun _ h => nomatch h)
  have f112 := cuda_param_facts hC (srcName := "mPdPsum.shape[2]") (fp := fp2) rfl hfp2 rfl rfl (fun _ h => nomatch h)
  have f120 := cuda_param_facts hC (srcName := "mPdPsum.stride[1]") (fp := fp2) rfl hfp2 rfl rfl (fun _ h => nomatch h)
  have f128 := cuda_param_facts hC (srcName := "mPdPsum.stride[2]") (fp := fp2) rfl hfp2 rfl rfl (fun _ h => nomatch h)
  have f144 := cuda_param_facts hC (srcName := "mLSE.shape[0]") (fp := fp3) rfl hfp3 rfl rfl (fun _ h => nomatch h)
  have f148 := cuda_param_facts hC (srcName := "mLSE.shape[1]") (fp := fp3) rfl hfp3 rfl rfl (fun _ h => nomatch h)
  have f152 := cuda_param_facts hC (srcName := "mLSE.shape[2]") (fp := fp3) rfl hfp3 rfl rfl (fun _ h => nomatch h)
  have f176 := cuda_param_facts hC (srcName := "mLSElog2") (fp := fp4) rfl hfp4 rfl rfl (fun _ h => nomatch h)
  have f184 := cuda_param_facts hC (srcName := "mLSElog2.shape[0]") (fp := fp4) rfl hfp4 rfl rfl (fun _ h => nomatch h)
  have f188 := cuda_param_facts hC (srcName := "mLSElog2.shape[1]") (fp := fp4) rfl hfp4 rfl rfl (fun _ h => nomatch h)
  have f192 := cuda_param_facts hC (srcName := "mLSElog2.shape[2]") (fp := fp4) rfl hfp4 rfl rfl (fun _ h => nomatch h)
  have f200 := cuda_param_facts hC (srcName := "mLSElog2.stride[1]") (fp := fp4) rfl hfp4 rfl rfl (fun _ h => nomatch h)
  have f208 := cuda_param_facts hC (srcName := "mLSElog2.stride[2]") (fp := fp4) rfl hfp4 rfl rfl (fun _ h => nomatch h)
  have f216 := cuda_param_facts hC (srcName := "mdQaccum") (fp := fp5) rfl hfp5 rfl rfl (fun _ h => nomatch h)
  have f224 := cuda_param_facts hC (srcName := "mdQaccum.shape[0]") (fp := fp5) rfl hfp5 rfl rfl (fun _ h => nomatch h)
  have f228 := cuda_param_facts hC (srcName := "mdQaccum.shape[1]") (fp := fp5) rfl hfp5 rfl rfl (fun _ h => nomatch h)
  have f232 := cuda_param_facts hC (srcName := "mdQaccum.shape[2]") (fp := fp5) rfl hfp5 rfl rfl (fun _ h => nomatch h)
  have f240 := cuda_param_facts hC (srcName := "mdQaccum.stride[1]") (fp := fp5) rfl hfp5 rfl rfl (fun _ h => nomatch h)
  have f248 := cuda_param_facts hC (srcName := "mdQaccum.stride[2]") (fp := fp5) rfl hfp5 rfl rfl (fun _ h => nomatch h)
  simp only [fp0, fp1, fp2, fp3, fp4, fp5, params, List.getElem_cons_zero, List.getElem_cons_succ,
    Width.bits, Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Int.reducePow] at f8 f12 f16 f20 f56 f60 f64 f68 f96 f104 f108 f112 f120 f128 f144 f148 f152 f176 f184 f188 f192 f200 f208 f216 f224 f228 f232 f240 f248
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttentionBackwardPreprocess_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, _, _, _, hSeq, _, _, _, hB, hH, _, _, _, hGrid, _, _, _, _, hSh1, hSh2⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name,
    h_mO_sh0_str, h_mO_sh1_str, h_mO_sh2_str, h_mO_sh3_str,
    h_mO_sh0_val, h_mO_sh1_val, h_mO_sh2_val, h_mO_sh3_val,
    f8.2.1, f12.2.1, f16.2.1, f20.2.1] at hSeq hB hH hGrid
  simp only [Option.isSome_some, ↓reduceIte] at hSeq hB hH hGrid
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name, p1Name, p2Name, p3Name, p4Name,
    h_mO_sh0_str, h_mO_sh1_str, h_mO_sh2_str, h_mO_sh3_str,
    h_mdO_sh0_str, h_mdO_sh1_str, h_mdO_sh2_str, h_mdO_sh3_str,
    h_mPdP_sh0_str, h_mPdP_sh1_str, h_mPdP_sh2_str,
    h_mLSE_sh0_str, h_mLSE_sh1_str, h_mLSE_sh2_str, h_mLSE_st0_str,
    h_mLSE2_sh0_str, h_mLSE2_sh1_str, h_mLSE2_sh2_str, h_mLSE2_st0_str,
    h_mO_sh0_val, h_mO_sh1_val, h_mO_sh2_val, h_mO_sh3_val,
    h_mdO_sh0_val, h_mdO_sh1_val, h_mdO_sh2_val, h_mdO_sh3_val,
    h_mPdP_sh0_val, h_mPdP_sh1_val, h_mPdP_sh2_val,
    h_mLSE_sh0_val, h_mLSE_sh1_val, h_mLSE_sh2_val, h_mLSE_st0_val,
    h_mLSE2_sh0_val, h_mLSE2_sh1_val, h_mLSE2_sh2_val, h_mLSE2_st0_val,
    f8.2.1, f12.2.1, f16.2.1, f20.2.1,
    f56.2.1, f60.2.1, f64.2.1, f68.2.1,
    f104.2.1, f108.2.1, f112.2.1,
    f144.2.1, f148.2.1, f152.2.1,
    f184.2.1, f188.2.1, f192.2.1] at hSh1
  simp only [Option.isSome_some, Option.bind_some, Int.reduceEq, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hSh1
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name, p5Name,
    h_mO_sh0_str, h_mO_sh2_str, h_mO_sh3_str,
    h_mdQa_sh0_str, h_mdQa_sh1_str, h_mdQa_sh2_str, h_mdQa_st0_str,
    h_mO_sh0_val, h_mO_sh2_val, h_mO_sh3_val,
    h_mdQa_sh0_val, h_mdQa_sh1_val, h_mdQa_sh2_val, h_mdQa_st0_val,
    f8.2.1, f16.2.1, f20.2.1, f224.2.1, f228.2.1, f232.2.1] at hSh2
  simp only [Option.isSome_some, ↓reduceIte] at hSh2
  have hB_eq : paramInt L 20 .w32 = (sz.B : ℤ) ∧ sz.B < 2 ^ 31 := signed32_eq_nat f20.2.2.1 f20.2.2.2 hB.2
  have hH_eq : paramInt L 16 .w32 = (sz.H : ℤ) ∧ sz.H < 2 ^ 31 := signed32_eq_nat f16.2.2.1 f16.2.2.2 hH.2
  rcases hGrid with ⟨_, hGx, _, hGy, _, hGz⟩
  have hgx : (L.nctaid.x : ℤ) = (signedBits .w32 (paramInt L 8 .w32) + 128 - 1).tdiv 128 := hGx
  have hgy : L.nctaid.y = sz.H := by
    have h1 := (signed32_eq_nat f16.2.2.1 f16.2.2.2 hGy.symm).1
    exact Int.ofNat.inj (h1.symm.trans hH_eq.1)
  have hgz : L.nctaid.z = sz.B := by
    have h1 := (signed32_eq_nat f20.2.2.1 f20.2.2.2 hGz.symm).1
    exact Int.ofNat.inj (h1.symm.trans hB_eq.1)
  obtain ⟨_, hSh1⟩ := of_ite_not_zero hSh1
  obtain ⟨_, hSh1⟩ := of_ite_not_zero hSh1
  obtain ⟨_, hSh1⟩ := of_ite_not_zero hSh1
  obtain ⟨hPdP1, hSh1⟩ := of_ite_not_zero hSh1
  have hSh1t := isTruthy_of_boolify_or hSh1
  have hSh1t := isTruthy_of_boolify hSh1t
  have hSh1t := isTruthy_of_boolify hSh1t
  have hSh1t := isTruthy_of_boolify hSh1t
  obtain ⟨_, hSh1t⟩ := isTruthy_of_bind_and hSh1t
  have hSh1t := isTruthy_of_boolify hSh1t
  obtain ⟨hLSE2_pair, hSh1t⟩ := isTruthy_of_bind_and hSh1t
  obtain ⟨hLSE2_0, hLSE2_1_t⟩ := isTruthy_of_ite_not_zero hLSE2_pair
  have hLSE2_1 := isTruthy_of_ite_one_zero hLSE2_1_t
  obtain ⟨_, hSh1t⟩ := isTruthy_of_ite_not_zero hSh1t
  obtain ⟨hPdP2, hSh1t⟩ := isTruthy_of_ite_not_zero hSh1t
  obtain ⟨hPdP0, hSh1t⟩ := isTruthy_of_ite_not_zero hSh1t
  have hSh1t := isTruthy_of_boolify hSh1t
  have hSh1t := isTruthy_of_boolify hSh1t
  have hSh1t := isTruthy_of_boolify hSh1t
  have hSh1t := isTruthy_of_boolify hSh1t
  have hLSE2_2 := isTruthy_of_ite_eq0 hSh1t
  obtain ⟨hDqa0, hSh2⟩ := of_ite_not_zero hSh2
  obtain ⟨hDqa1, hSh2⟩ := of_ite_not_zero hSh2
  have hDqa2 := of_ite_one_zero hSh2
  have h108_eq : paramInt L 108 .w32 = (sz.H : ℤ) :=
    (signed32_eq_signed32 f108.2.2.1 f108.2.2.2 f16.2.2.1 f16.2.2.2 hPdP1).trans hH_eq.1
  have h112_eq : paramInt L 112 .w32 = (sz.B : ℤ) :=
    (signed32_eq_signed32 f112.2.2.1 f112.2.2.2 f20.2.2.1 f20.2.2.2 hPdP2).trans hB_eq.1
  have h188_eq : paramInt L 188 .w32 = (sz.H : ℤ) :=
    (signed32_eq_signed32 f188.2.2.1 f188.2.2.2 f16.2.2.1 f16.2.2.2 hLSE2_1).trans hH_eq.1
  have h192_eq : paramInt L 192 .w32 = (sz.B : ℤ) :=
    (signed32_eq_signed32 f192.2.2.1 f192.2.2.2 f20.2.2.1 f20.2.2.2 hLSE2_2).trans hB_eq.1
  have h228_eq : paramInt L 228 .w32 = (sz.H : ℤ) :=
    (signed32_eq_signed32 f228.2.2.1 f228.2.2.2 f16.2.2.1 f16.2.2.2 hDqa1).trans hH_eq.1
  have h232_eq : paramInt L 232 .w32 = (sz.B : ℤ) :=
    (signed32_eq_signed32 f232.2.2.1 f232.2.2.2 f20.2.2.1 f20.2.2.2 hDqa2).trans hB_eq.1
  have h104_eq : paramInt L 104 .w32 = ((L.nctaid.x * 128 : ℕ) : ℤ) := by
    rw [← hgx] at hPdP0
    have hPdP0' : signedBits .w32 (paramInt L 104 .w32) = ((L.nctaid.x * 128 : ℕ) : ℤ) := by
      push_cast; rw [hPdP0]
    exact (signed32_eq_nat f104.2.2.1 f104.2.2.2 hPdP0').1
  have h184_eq : paramInt L 184 .w32 = ((L.nctaid.x * 128 : ℕ) : ℤ) :=
    (signed32_eq_signed32 f184.2.2.1 f184.2.2.2 f104.2.2.1 f104.2.2.2 hLSE2_0).trans h104_eq
  have h224_eq : paramInt L 224 .w32 = ((L.nctaid.x * 16384 : ℕ) : ℤ) ∧ L.nctaid.x * 16384 < 2 ^ 31 := by
    rw [← hgx] at hDqa0
    have hDqa0' : signedBits .w32 (paramInt L 224 .w32) = ((L.nctaid.x * 16384 : ℕ) : ℤ) := by
      push_cast; rw [hDqa0]; ring
    exact signed32_eq_nat f224.2.2.1 f224.2.2.2 hDqa0'
  exact
    { hntid := hC.1
      hload_8 := f8.1, h8_0 := f8.2.2.1, h8_32 := f8.2.2.2
      hload_96 := f96.1, hint_96 := f96.2.1, h96_0 := f96.2.2.1, h96_64 := f96.2.2.2
      hint_104 := h104_eq ▸ f104.2.1, hint_108 := h108_eq ▸ f108.2.1, hint_112 := h112_eq ▸ f112.2.1
      hload_120 := f120.1, hint_120 := f120.2.1, h120_0 := f120.2.2.1, h120_64 := f120.2.2.2
      hload_128 := f128.1, hint_128 := f128.2.1, h128_0 := f128.2.2.1, h128_64 := f128.2.2.2
      hload_176 := f176.1, hint_176 := f176.2.1, h176_0 := f176.2.2.1, h176_64 := f176.2.2.2
      hint_184 := h184_eq ▸ f184.2.1, hint_188 := h188_eq ▸ f188.2.1, hint_192 := h192_eq ▸ f192.2.1
      hload_200 := f200.1, hint_200 := f200.2.1, h200_0 := f200.2.2.1, h200_64 := f200.2.2.2
      hload_208 := f208.1, hint_208 := f208.2.1, h208_0 := f208.2.2.1, h208_64 := f208.2.2.2
      hload_216 := f216.1, hint_216 := f216.2.1, h216_0 := f216.2.2.1, h216_64 := f216.2.2.2
      hint_224 := h224_eq.1 ▸ f224.2.1, hint_228 := h228_eq ▸ f228.2.1, hint_232 := h232_eq ▸ f232.2.1
      hload_240 := f240.1, hint_240 := f240.2.1, h240_0 := f240.2.2.1, h240_64 := f240.2.2.2
      hload_248 := f248.1, hint_248 := f248.2.1, h248_0 := f248.2.2.1, h248_64 := f248.2.2.2
      hB_lt := hB_eq.2, hH_lt := hH_eq.2, hDqa0_lt := h224_eq.2
      h_seq := fun b => (hSeq b).2.symm, h_gx := hgx, h_gy := hgy, h_gz := hgz }

private theorem pre_seq_facts {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) (b : Fin sz.B) :
    paramInt L 8 .w32 = (sz.seqlen_q b : ℤ) ∧ sz.seqlen_q b ≤ L.nctaid.x * 128 ∧
      L.nctaid.x * 128 < 2 ^ 24 ∧ L.nctaid.x = (sz.seqlen_q b + 127) / 128 := by
  have hs := F.h_seq b
  have h8_0 := F.h8_0; have h8_32 := F.h8_32
  have hgx := F.h_gx; have hDqa := F.hDqa0_lt
  rw [← hs] at hgx
  have hgx_nat : L.nctaid.x = (sz.seqlen_q b + 127) / 128 := by
    have h1 : ((sz.seqlen_q b : ℤ) + 128 - 1).tdiv 128 = (((sz.seqlen_q b + 127) / 128 : ℕ) : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    rw [h1] at hgx; exact Int.ofNat.inj hgx
  refine ⟨?_, by omega, by omega, hgx_nat⟩
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at hs
  split_ifs at hs <;> omega

/-! ## 4. Output Buffer Cell Proofs (`mPdPsum`, `mLSElog2`, `mdQaccum`) -/

private theorem mPdPsum_outputBufferCell {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz)
    {row h b : ℕ} (hrow : row < L.nctaid.x * 128) (hh : h < sz.H) (hb : b < sz.B) :
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L
      (paramInt L 96 .w64 + ((row : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 120 .w64) +
        (b : ℤ) * signedBits .w64 (paramInt L 128 .w64)) * 4) .w32 := by
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hDqa := F.hDqa0_lt
  have hdims : bufferDims binding params L "mPdPsum" =
      some [(((L.nctaid.x * 128 : ℕ) : ℤ), 1),
            ((sz.H : ℤ), signedBits .w64 (paramInt L 120 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 128 .w64))] := by
    unfold bufferDims
    have hrank : ((List.range 8).takeWhile fun k =>
        (binding ("mPdPsum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by decide
    rw [hrank]; simp only [Nat.reduceEqDiff, ↓reduceIte, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.mapM_cons, List.mapM_nil, Option.pure_def,
      Option.bind_eq_bind]
    have hs0 : srcVar binding params L ("mPdPsum.shape[" ++ Nat.repr 0 ++ "]") = some (.int ((L.nctaid.x * 128 : ℕ) : ℤ)) := by
      change srcVar binding params L "mPdPsum.shape[0]" = _
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p2Name, h_mPdP_sh0_val, F.hint_104]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have hs1 : srcVar binding params L ("mPdPsum.shape[" ++ Nat.repr 1 ++ "]") = some (.int (sz.H : ℤ)) := by
      change srcVar binding params L "mPdPsum.shape[1]" = _
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p2Name, h_mPdP_sh1_val, F.hint_108]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have hs2 : srcVar binding params L ("mPdPsum.shape[" ++ Nat.repr 2 ++ "]") = some (.int (sz.B : ℤ)) := by
      change srcVar binding params L "mPdPsum.shape[2]" = _
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p2Name, h_mPdP_sh2_val, F.hint_112]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have ht0 : srcVar binding params L ("mPdPsum.stride[" ++ Nat.repr 0 ++ "]") = some (.int 1) := by
      change srcVar binding params L "mPdPsum.stride[0]" = _
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p2Name, h_mPdP_st0_val]
    have ht1 : srcVar binding params L ("mPdPsum.stride[" ++ Nat.repr 1 ++ "]") = some (.int (signedBits .w64 (paramInt L 120 .w64))) := by
      change srcVar binding params L "mPdPsum.stride[1]" = _
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p2Name, h_mPdP_st1_val, F.hint_120]
    have ht2 : srcVar binding params L ("mPdPsum.stride[" ++ Nat.repr 2 ++ "]") = some (.int (signedBits .w64 (paramInt L 128 .w64))) := by
      change srcVar binding params L "mPdPsum.stride[2]" = _
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p2Name, h_mPdP_st2_val, F.hint_128]
    simp [hs0, hs1, hs2, ht0, ht1, ht2, SrcValue.toInt]
  have hbase : srcVar binding params L "mPdPsum" = some (.pointer (paramInt L 96 .w64) (.float .fp32)) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p2Name, F.hint_96]
  have hf2 : List.Forall₂ (fun c d => 0 ≤ c ∧ c < d.1) [(row : ℤ), (h : ℤ), (b : ℤ)]
      [(((L.nctaid.x * 128 : ℕ) : ℤ), (1 : ℤ)),
       ((sz.H : ℤ), signedBits .w64 (paramInt L 120 .w64)),
       ((sz.B : ℤ), signedBits .w64 (paramInt L 128 .w64))] :=
    List.Forall₂.cons ⟨by omega, by omega⟩
      (List.Forall₂.cons ⟨by omega, by omega⟩
        (List.Forall₂.cons ⟨by omega, by omega⟩ List.Forall₂.nil))
  have hpeq : paramInt L 96 .w64 + ((row : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 120 .w64) +
      (b : ℤ) * signedBits .w64 (paramInt L 128 .w64)) * 4 =
      paramInt L 96 .w64 + (List.zipWith (fun c d => c * d.2) [(row : ℤ), (h : ℤ), (b : ℤ)]
        [(((L.nctaid.x * 128 : ℕ) : ℤ), (1 : ℤ)),
         ((sz.H : ℤ), signedBits .w64 (paramInt L 120 .w64)),
         ((sz.B : ℤ), signedBits .w64 (paramInt L 128 .w64))]).sum * Width.w32.bytes := by
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil, Width.bytes]; ring
  exact ⟨_, rfl, _, List.Mem.head _,
    Or.inl ⟨"mPdPsum", rfl, paramInt L 96 .w64, .float .fp32, hbase, rfl, _, hdims, _, hf2, hpeq⟩⟩

private theorem mLSElog2_outputBufferCell {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz)
    {row h b : ℕ} (hrow : row < L.nctaid.x * 128) (hh : h < sz.H) (hb : b < sz.B) :
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L
      (paramInt L 176 .w64 + ((row : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
        (b : ℤ) * signedBits .w64 (paramInt L 208 .w64)) * 4) .w32 := by
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hDqa := F.hDqa0_lt
  have hdims : bufferDims binding params L "mLSElog2" =
      some [(((L.nctaid.x * 128 : ℕ) : ℤ), 1),
            ((sz.H : ℤ), signedBits .w64 (paramInt L 200 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 208 .w64))] := by
    unfold bufferDims
    have hrank : ((List.range 8).takeWhile fun k =>
        (binding ("mLSElog2" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by decide
    rw [hrank]; simp only [Nat.reduceEqDiff, ↓reduceIte, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.mapM_cons, List.mapM_nil, Option.pure_def,
      Option.bind_eq_bind]
    have hs0 : srcVar binding params L ("mLSElog2.shape[" ++ Nat.repr 0 ++ "]") = some (.int ((L.nctaid.x * 128 : ℕ) : ℤ)) := by
      change srcVar binding params L "mLSElog2.shape[0]" = _
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p4Name, h_mLSE2_sh0_val, F.hint_184]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have hs1 : srcVar binding params L ("mLSElog2.shape[" ++ Nat.repr 1 ++ "]") = some (.int (sz.H : ℤ)) := by
      change srcVar binding params L "mLSElog2.shape[1]" = _
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p4Name, h_mLSE2_sh1_val, F.hint_188]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have hs2 : srcVar binding params L ("mLSElog2.shape[" ++ Nat.repr 2 ++ "]") = some (.int (sz.B : ℤ)) := by
      change srcVar binding params L "mLSElog2.shape[2]" = _
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p4Name, h_mLSE2_sh2_val, F.hint_192]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have ht0 : srcVar binding params L ("mLSElog2.stride[" ++ Nat.repr 0 ++ "]") = some (.int 1) := by
      change srcVar binding params L "mLSElog2.stride[0]" = _
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p4Name, h_mLSE2_st0_val]
    have ht1 : srcVar binding params L ("mLSElog2.stride[" ++ Nat.repr 1 ++ "]") = some (.int (signedBits .w64 (paramInt L 200 .w64))) := by
      change srcVar binding params L "mLSElog2.stride[1]" = _
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p4Name, h_mLSE2_st1_val, F.hint_200]
    have ht2 : srcVar binding params L ("mLSElog2.stride[" ++ Nat.repr 2 ++ "]") = some (.int (signedBits .w64 (paramInt L 208 .w64))) := by
      change srcVar binding params L "mLSElog2.stride[2]" = _
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p4Name, h_mLSE2_st2_val, F.hint_208]
    simp [hs0, hs1, hs2, ht0, ht1, ht2, SrcValue.toInt]
  have hbase : srcVar binding params L "mLSElog2" = some (.pointer (paramInt L 176 .w64) (.float .fp32)) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p4Name, F.hint_176]
  have hf2 : List.Forall₂ (fun c d => 0 ≤ c ∧ c < d.1) [(row : ℤ), (h : ℤ), (b : ℤ)]
      [(((L.nctaid.x * 128 : ℕ) : ℤ), (1 : ℤ)),
       ((sz.H : ℤ), signedBits .w64 (paramInt L 200 .w64)),
       ((sz.B : ℤ), signedBits .w64 (paramInt L 208 .w64))] :=
    List.Forall₂.cons ⟨by omega, by omega⟩
      (List.Forall₂.cons ⟨by omega, by omega⟩
        (List.Forall₂.cons ⟨by omega, by omega⟩ List.Forall₂.nil))
  have hpeq : paramInt L 176 .w64 + ((row : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
      (b : ℤ) * signedBits .w64 (paramInt L 208 .w64)) * 4 =
      paramInt L 176 .w64 + (List.zipWith (fun c d => c * d.2) [(row : ℤ), (h : ℤ), (b : ℤ)]
        [(((L.nctaid.x * 128 : ℕ) : ℤ), (1 : ℤ)),
         ((sz.H : ℤ), signedBits .w64 (paramInt L 200 .w64)),
         ((sz.B : ℤ), signedBits .w64 (paramInt L 208 .w64))]).sum * Width.w32.bytes := by
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil, Width.bytes]; ring
  exact ⟨_, rfl, _, List.Mem.tail _ (List.Mem.head _),
    Or.inl ⟨"mLSElog2", rfl, paramInt L 176 .w64, .float .fp32, hbase, rfl, _, hdims, _, hf2, hpeq⟩⟩

private theorem mdQaccum_outputBufferCell {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz)
    {flat h b : ℕ} (hflat : flat < L.nctaid.x * 16384) (hh : h < sz.H) (hb : b < sz.B) :
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L
      (paramInt L 216 .w64 + ((flat : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
        (b : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4) .w32 := by
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hDqa := F.hDqa0_lt
  have hdims : bufferDims binding params L "mdQaccum" =
      some [(((L.nctaid.x * 16384 : ℕ) : ℤ), 1),
            ((sz.H : ℤ), signedBits .w64 (paramInt L 240 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 248 .w64))] := by
    unfold bufferDims
    have hrank : ((List.range 8).takeWhile fun k =>
        (binding ("mdQaccum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by decide
    rw [hrank]; simp only [Nat.reduceEqDiff, ↓reduceIte, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.mapM_cons, List.mapM_nil, Option.pure_def,
      Option.bind_eq_bind]
    have hs0 : srcVar binding params L ("mdQaccum.shape[" ++ Nat.repr 0 ++ "]") = some (.int ((L.nctaid.x * 16384 : ℕ) : ℤ)) := by
      change srcVar binding params L "mdQaccum.shape[0]" = _
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p5Name, h_mdQa_sh0_val, F.hint_224]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have hs1 : srcVar binding params L ("mdQaccum.shape[" ++ Nat.repr 1 ++ "]") = some (.int (sz.H : ℤ)) := by
      change srcVar binding params L "mdQaccum.shape[1]" = _
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p5Name, h_mdQa_sh1_val, F.hint_228]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have hs2 : srcVar binding params L ("mdQaccum.shape[" ++ Nat.repr 2 ++ "]") = some (.int (sz.B : ℤ)) := by
      change srcVar binding params L "mdQaccum.shape[2]" = _
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p5Name, h_mdQa_sh2_val, F.hint_232]
      simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    have ht0 : srcVar binding params L ("mdQaccum.stride[" ++ Nat.repr 0 ++ "]") = some (.int 1) := by
      change srcVar binding params L "mdQaccum.stride[0]" = _
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p5Name, h_mdQa_st0_val]
    have ht1 : srcVar binding params L ("mdQaccum.stride[" ++ Nat.repr 1 ++ "]") = some (.int (signedBits .w64 (paramInt L 240 .w64))) := by
      change srcVar binding params L "mdQaccum.stride[1]" = _
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p5Name, h_mdQa_st1_val, F.hint_240]
    have ht2 : srcVar binding params L ("mdQaccum.stride[" ++ Nat.repr 2 ++ "]") = some (.int (signedBits .w64 (paramInt L 248 .w64))) := by
      change srcVar binding params L "mdQaccum.stride[2]" = _
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p5Name, h_mdQa_st2_val, F.hint_248]
    simp [hs0, hs1, hs2, ht0, ht1, ht2, SrcValue.toInt]
  have hbase : srcVar binding params L "mdQaccum" = some (.pointer (paramInt L 216 .w64) (.float .fp32)) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p5Name, F.hint_216]
  have hf2 : List.Forall₂ (fun c d => 0 ≤ c ∧ c < d.1) [(flat : ℤ), (h : ℤ), (b : ℤ)]
      [(((L.nctaid.x * 16384 : ℕ) : ℤ), (1 : ℤ)),
       ((sz.H : ℤ), signedBits .w64 (paramInt L 240 .w64)),
       ((sz.B : ℤ), signedBits .w64 (paramInt L 248 .w64))] :=
    List.Forall₂.cons ⟨by omega, by omega⟩
      (List.Forall₂.cons ⟨by omega, by omega⟩
        (List.Forall₂.cons ⟨by omega, by omega⟩ List.Forall₂.nil))
  have hpeq : paramInt L 216 .w64 + ((flat : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
      (b : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4 =
      paramInt L 216 .w64 + (List.zipWith (fun c d => c * d.2) [(flat : ℤ), (h : ℤ), (b : ℤ)]
        [(((L.nctaid.x * 16384 : ℕ) : ℤ), (1 : ℤ)),
         ((sz.H : ℤ), signedBits .w64 (paramInt L 240 .w64)),
         ((sz.B : ℤ), signedBits .w64 (paramInt L 248 .w64))]).sum * Width.w32.bytes := by
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil, Width.bytes]; ring
  exact ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),
    Or.inl ⟨"mdQaccum", rfl, paramInt L 216 .w64, .float .fp32, hbase, rfl, _, hdims, _, hf2, hpeq⟩⟩

private theorem outputBufferCell_bounds {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hobuf : OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    {p : ℤ} {w : Width}
    (h : OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L p w) :
    0 ≤ p ∧ p + w.bytes ≤ 2 ^ 64 := by
  obtain ⟨lay, hlay, view, hv_mem, hbc⟩ := h
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hv_mem
  exact ((hobuf lay hlay k view hk).1 p w hbc).1

/-! ## 5. Symbolic Evaluation of Store Addresses & `lseLog2Guard` -/

private theorem eval_pdpAddr {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {cx cy cz tx r : ℕ}
    (hcx : cx < L.nctaid.x) (hcy : cy < L.nctaid.y) (hcz : cz < L.nctaid.z) (htx : tx < 256)
    (env : Var → Option ℤ)
    (he_cx : env (.sreg .ctaidX) = some (cx : ℤ))
    (he_cy : env (.sreg .ctaidY) = some (cy : ℤ))
    (he_cz : env (.sreg .ctaidZ) = some (cz : ℤ))
    (he_tx : env (.sreg .tidX) = some (tx : ℤ))
    (he_96 : env (.param 96 .w64) = some (paramInt L 96 .w64))
    (he_120 : env (.param 120 .w64) = some (paramInt L 120 .w64))
    (he_128 : env (.param 128 .w64) = some (paramInt L 128 .w64)) :
    (pdpAddr r).eval env =
      some ((paramInt L 96 .w64 + (((cx * 128 + 16 * r + tx / 16 : ℕ) : ℤ) +
        (cy : ℤ) * signedBits .w64 (paramInt L 120 .w64) +
        (cz : ℤ) * signedBits .w64 (paramInt L 128 .w64)) * 4) % 2 ^ 64) := by
  let envV : Var → Option (Val 𝕜) := fun v => (env v).map .int
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hDqa := F.hDqa0_lt
  have hgy := F.h_gy; have hgz := F.h_gz
  have hcx_e : evalInt envV M₀ (.var (.sreg .ctaidX)) = some (cx : ℤ) := by simp [evalInt, SymTerm.evalVal, envV, he_cx]
  have hcy_e : evalInt envV M₀ (.var (.sreg .ctaidY)) = some (cy : ℤ) := by simp [evalInt, SymTerm.evalVal, envV, he_cy]
  have hcz_e : evalInt envV M₀ (.var (.sreg .ctaidZ)) = some (cz : ℤ) := by simp [evalInt, SymTerm.evalVal, envV, he_cz]
  have htx_e : evalInt envV M₀ (.var (.sreg .tidX)) = some (tx : ℤ) := by simp [evalInt, SymTerm.evalVal, envV, he_tx]
  have hp96  : evalInt envV M₀ (.var (.param 96 .w64)) = some (paramInt L 96 .w64) := by simp [evalInt, SymTerm.evalVal, envV, he_96]
  have hp120 : evalInt envV M₀ (.var (.param 120 .w64)) = some (paramInt L 120 .w64) := by simp [evalInt, SymTerm.evalVal, envV, he_120]
  have hp128 : evalInt envV M₀ (.var (.param 128 .w64)) = some (paramInt L 128 .w64) := by simp [evalInt, SymTerm.evalVal, envV, he_128]
  have ht2 : evalInt envV M₀ t2 = some (cz : ℤ) := by rw [t2, evalInt_cvt_u32_u64 hcz_e (by omega) (by omega)]
  have ht3 : evalInt envV M₀ t3 = some (cy : ℤ) := by rw [t3, evalInt_cvt_u32_u64 hcy_e (by omega) (by omega)]
  have ht4 : evalInt envV M₀ t4 = some ((cx * 128 : ℕ) : ℤ) := by
    have h := evalInt_shl32 (bas := .b) (k := 7) (by decide) hcx_e
    simp only [Nat.cast_ofNat] at h
    rw [t4, h, Option.some.injEq]; omega
  have ht5 : evalInt envV M₀ t5 = some ((cx * 128 : ℕ) : ℤ) := by rw [t5, evalInt_cvt_u32_u64 ht4 (by omega) (by omega)]
  have ht6 : evalInt envV M₀ t6 = some ((tx / 16 : ℕ) : ℤ) :=
    (evalInt_shr32_u (k := 4) (by decide) htx_e).trans (by rw [Option.some.injEq]; omega)
  have ht7 : evalInt envV M₀ t7 = some ((tx / 16 : ℕ) : ℤ) := by rw [t7, evalInt_cvt_u32_u64 ht6 (by omega) (by omega)]
  have hmad1 := evalInt_madLo64 (bas := .s) hp120 ht3 ht5
  have hmad2 := evalInt_madLo64 (bas := .s) hp128 ht2 hmad1
  have hadd7 := evalInt_add64 (bas := .s) hmad2 ht7
  have hshl2 := evalInt_shl64 (bas := .b) (k := 2) (by decide) hadd7
  simp only [Nat.cast_ofNat] at hshl2
  have ht8 : evalInt envV M₀ t8 =
      some ((paramInt L 96 .w64 + (((cx * 128 + tx / 16 : ℕ) : ℤ) +
        (cy : ℤ) * paramInt L 120 .w64 + (cz : ℤ) * paramInt L 128 .w64) * 4) % 2 ^ 64) := by
    rw [t8, evalInt_add64 hp96 hshl2, Option.some.injEq]
    have hinner :
        ((paramInt L 128 .w64 * (cz : ℤ) + (paramInt L 120 .w64 * (cy : ℤ) + ((cx * 128 : ℕ) : ℤ)) % 2 ^ 64) % 2 ^ 64 +
          ((tx / 16 : ℕ) : ℤ)) % 2 ^ 64 =
        (((cx * 128 + tx / 16 : ℕ) : ℤ) + (cy : ℤ) * paramInt L 120 .w64 + (cz : ℤ) * paramInt L 128 .w64) % 2 ^ 64 := by
      rw [mod_add_left]
      have hre : paramInt L 128 .w64 * (cz : ℤ) + (paramInt L 120 .w64 * (cy : ℤ) + ((cx * 128 : ℕ) : ℤ)) % 2 ^ 64 +
          ((tx / 16 : ℕ) : ℤ) =
          (paramInt L 128 .w64 * (cz : ℤ) + ((tx / 16 : ℕ) : ℤ)) +
            (paramInt L 120 .w64 * (cy : ℤ) + ((cx * 128 : ℕ) : ℤ)) % 2 ^ 64 := by ring
      rw [hre, mod_add_right]; congr 1; push_cast; ring
    rw [Int.add_emod, Int.emod_emod, Int.mul_emod, hinner, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
    rfl
  have hpure : isPureInt (pdpAddr r) = true := by
    unfold pdpAddr; split_ifs <;> rfl
  apply eval_of_evalInt_pure (M₀ := M₀) hpure
  unfold pdpAddr; split_ifs with h0
  · subst h0; rw [ht8, Option.some.injEq, ← mod64_signed_linear3]; simp
  · rw [evalInt_add64 ht8 (evalInt_const _ _ _), Option.some.injEq]
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, ← mod64_signed_linear3]
    congr 1; push_cast; ring

private theorem eval_dqaBase {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {cx cy cz tx g : ℕ}
    (hcx : cx < L.nctaid.x) (hcy : cy < L.nctaid.y) (hcz : cz < L.nctaid.z) (htx : tx < 256)
    (env : Var → Option ℤ)
    (he_cx : env (.sreg .ctaidX) = some (cx : ℤ))
    (he_cy : env (.sreg .ctaidY) = some (cy : ℤ))
    (he_cz : env (.sreg .ctaidZ) = some (cz : ℤ))
    (he_tx : env (.sreg .tidX) = some (tx : ℤ))
    (he_216 : env (.param 216 .w64) = some (paramInt L 216 .w64))
    (he_240 : env (.param 240 .w64) = some (paramInt L 240 .w64))
    (he_248 : env (.param 248 .w64) = some (paramInt L 248 .w64)) :
    (dqaBase g).eval env =
      some ((paramInt L 216 .w64 + (((cx * 16384 + 1024 * g + tx * 4 : ℕ) : ℤ) +
        (cy : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
        (cz : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4) % 2 ^ 64) := by
  let envV : Var → Option (Val 𝕜) := fun v => (env v).map .int
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hDqa := F.hDqa0_lt
  have hgy := F.h_gy; have hgz := F.h_gz
  have hcx_e : evalInt envV M₀ (.var (.sreg .ctaidX)) = some (cx : ℤ) := by simp [evalInt, SymTerm.evalVal, envV, he_cx]
  have hcy_e : evalInt envV M₀ (.var (.sreg .ctaidY)) = some (cy : ℤ) := by simp [evalInt, SymTerm.evalVal, envV, he_cy]
  have hcz_e : evalInt envV M₀ (.var (.sreg .ctaidZ)) = some (cz : ℤ) := by simp [evalInt, SymTerm.evalVal, envV, he_cz]
  have htx_e : evalInt envV M₀ (.var (.sreg .tidX)) = some (tx : ℤ) := by simp [evalInt, SymTerm.evalVal, envV, he_tx]
  have hp216 : evalInt envV M₀ (.var (.param 216 .w64)) = some (paramInt L 216 .w64) := by simp [evalInt, SymTerm.evalVal, envV, he_216]
  have hp240 : evalInt envV M₀ (.var (.param 240 .w64)) = some (paramInt L 240 .w64) := by simp [evalInt, SymTerm.evalVal, envV, he_240]
  have hp248 : evalInt envV M₀ (.var (.param 248 .w64)) = some (paramInt L 248 .w64) := by simp [evalInt, SymTerm.evalVal, envV, he_248]
  have ht2 : evalInt envV M₀ t2 = some (cz : ℤ) := by rw [t2, evalInt_cvt_u32_u64 hcz_e (by omega) (by omega)]
  have ht3 : evalInt envV M₀ t3 = some (cy : ℤ) := by rw [t3, evalInt_cvt_u32_u64 hcy_e (by omega) (by omega)]
  have hshl2 : evalInt envV M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 2)) = some ((tx * 4 : ℕ) : ℤ) :=
    (evalInt_shl32 (k := 2) (by decide) htx_e).trans (by rw [Option.some.injEq]; omega)
  have hshl14 : evalInt envV M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 14)) = some ((cx * 16384 : ℕ) : ℤ) := by
    have h := evalInt_shl32 (bas := .b) (k := 14) (by decide) hcx_e
    simp only [Nat.cast_ofNat] at h
    exact h.trans (by rw [Option.some.injEq]; omega)
  have hor37 : evalInt envV M₀ (.app2 (.ibin .or ⟨.b, .w32⟩)
      (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 2))
      (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 14))) =
      some ((cx * 16384 + tx * 4 : ℕ) : ℤ) := by
    rw [evalInt_or32_b hshl2 hshl14 (by omega) (by omega) (by omega) (by omega), Option.some.injEq]
    have hor := or_eq_add_of_dvd (a := cx * 16384) (b := tx * 4) 14 ⟨cx, by ring⟩ (by omega)
    rw [Nat.or_comm] at hor; exact_mod_cast (by omega : (tx * 4 ||| cx * 16384) = cx * 16384 + tx * 4)
  have ht37 : evalInt envV M₀ t37 = some ((cx * 16384 + tx * 4 : ℕ) : ℤ) := by
    rw [t37, evalInt_cvt_u32_u64 hor37 (by omega) (by omega)]
  have hmad1 := evalInt_madLo64 (bas := .s) hp240 ht3 ht37
  have hmad2 := evalInt_madLo64 (bas := .s) hp248 ht2 hmad1
  have hshl2_64 := evalInt_shl64 (bas := .b) (k := 2) (by decide) hmad2
  simp only [Nat.cast_ofNat] at hshl2_64
  have ht38 : evalInt envV M₀ t38 =
      some ((paramInt L 216 .w64 + (((cx * 16384 + tx * 4 : ℕ) : ℤ) +
        (cy : ℤ) * paramInt L 240 .w64 + (cz : ℤ) * paramInt L 248 .w64) * 4) % 2 ^ 64) := by
    rw [t38, evalInt_add64 hp216 hshl2_64, Option.some.injEq]
    have hinner :
        (paramInt L 248 .w64 * (cz : ℤ) +
          (paramInt L 240 .w64 * (cy : ℤ) + ((cx * 16384 + tx * 4 : ℕ) : ℤ)) % 2 ^ 64) % 2 ^ 64 =
        (((cx * 16384 + tx * 4 : ℕ) : ℤ) + (cy : ℤ) * paramInt L 240 .w64 + (cz : ℤ) * paramInt L 248 .w64) % 2 ^ 64 := by
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; ring
    rw [Int.add_emod, Int.emod_emod, Int.mul_emod, hinner, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
    rfl
  have hpure : isPureInt (dqaBase g) = true := by
    unfold dqaBase; split_ifs <;> rfl
  apply eval_of_evalInt_pure (M₀ := M₀) hpure
  unfold dqaBase; split_ifs with h0
  · subst h0; rw [ht38, Option.some.injEq, ← mod64_signed_linear3]; simp
  · rw [evalInt_add64 ht38 (evalInt_const _ _ _), Option.some.injEq]
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, ← mod64_signed_linear3]
    congr 1; push_cast; ring

private theorem eval_lseLog2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {cx cy cz tx : ℕ}
    (hcx : cx < L.nctaid.x) (hcy : cy < L.nctaid.y) (hcz : cz < L.nctaid.z) (htx : tx < 256)
    (env : Var → Option ℤ)
    (he_cx : env (.sreg .ctaidX) = some (cx : ℤ))
    (he_cy : env (.sreg .ctaidY) = some (cy : ℤ))
    (he_cz : env (.sreg .ctaidZ) = some (cz : ℤ))
    (he_tx : env (.sreg .tidX) = some (tx : ℤ))
    (he_8 : env (.param 8 .w32) = some (paramInt L 8 .w32))
    (he_176 : env (.param 176 .w64) = some (paramInt L 176 .w64))
    (he_200 : env (.param 200 .w64) = some (paramInt L 200 .w64))
    (he_208 : env (.param 208 .w64) = some (paramInt L 208 .w64)) :
    lseLog2Guard.eval env = some (if cx * 128 + tx < L.nctaid.x * 128 then 1 else 0) ∧
    lseLog2Addr.eval env =
      some ((paramInt L 176 .w64 + (((cx * 128 + tx : ℕ) : ℤ) +
        (cy : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
        (cz : ℤ) * signedBits .w64 (paramInt L 208 .w64)) * 4) % 2 ^ 64) := by
  let envV : Var → Option (Val 𝕜) := fun v => (env v).map .int
  have hBpos : cz < sz.B := F.h_gz ▸ hcz
  have ⟨h8_eq, hS_le, h128_lt, hgx_eq⟩ := pre_seq_facts F ⟨cz, hBpos⟩
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hDqa := F.hDqa0_lt
  have hgy := F.h_gy; have hgz := F.h_gz
  have hcx_e : evalInt envV M₀ (.var (.sreg .ctaidX)) = some (cx : ℤ) := by simp [evalInt, SymTerm.evalVal, envV, he_cx]
  have hcy_e : evalInt envV M₀ (.var (.sreg .ctaidY)) = some (cy : ℤ) := by simp [evalInt, SymTerm.evalVal, envV, he_cy]
  have hcz_e : evalInt envV M₀ (.var (.sreg .ctaidZ)) = some (cz : ℤ) := by simp [evalInt, SymTerm.evalVal, envV, he_cz]
  have htx_e : evalInt envV M₀ (.var (.sreg .tidX)) = some (tx : ℤ) := by simp [evalInt, SymTerm.evalVal, envV, he_tx]
  have hp8   : evalInt envV M₀ (.var (.param 8 .w32)) = some (sz.seqlen_q ⟨cz, hBpos⟩ : ℤ) := by
    simp [evalInt, SymTerm.evalVal, envV, he_8, h8_eq]
  have hp176 : evalInt envV M₀ (.var (.param 176 .w64)) = some (paramInt L 176 .w64) := by simp [evalInt, SymTerm.evalVal, envV, he_176]
  have hp200 : evalInt envV M₀ (.var (.param 200 .w64)) = some (paramInt L 200 .w64) := by simp [evalInt, SymTerm.evalVal, envV, he_200]
  have hp208 : evalInt envV M₀ (.var (.param 208 .w64)) = some (paramInt L 208 .w64) := by simp [evalInt, SymTerm.evalVal, envV, he_208]
  have ht2 : evalInt envV M₀ t2 = some (cz : ℤ) := by rw [t2, evalInt_cvt_u32_u64 hcz_e (by omega) (by omega)]
  have ht3 : evalInt envV M₀ t3 = some (cy : ℤ) := by rw [t3, evalInt_cvt_u32_u64 hcy_e (by omega) (by omega)]
  have ht4 : evalInt envV M₀ t4 = some ((cx * 128 : ℕ) : ℤ) := by
    have h := evalInt_shl32 (bas := .b) (k := 7) (by decide) hcx_e
    simp only [Nat.cast_ofNat] at h
    rw [t4, h, Option.some.injEq]; omega
  have ht5 : evalInt envV M₀ t5 = some ((cx * 128 : ℕ) : ℤ) := by rw [t5, evalInt_cvt_u32_u64 ht4 (by omega) (by omega)]
  have htx64 : evalInt envV M₀ (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .tidX))) = some (tx : ℤ) :=
    evalInt_cvt_u32_u64 htx_e (by omega) (by omega)
  have ht185 : evalInt envV M₀ t185 = some ((cx * 128 + tx : ℕ) : ℤ) := by
    rw [t185, evalInt_add64 ht5 htx64, Option.some.injEq]
    push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
  -- Guard evaluation
  set X : ℕ := sz.seqlen_q ⟨cz, hBpos⟩ + 127
  have hX_lt : X < 2 ^ 25 := by omega
  have ht184 : evalInt envV M₀ t184 = some (X : ℤ) := by
    rw [t184, evalInt_add32 hp8 (evalInt_const _ _ 127), Option.some.injEq]
    have hXeq : (sz.seqlen_q ⟨cz, hBpos⟩ : ℤ) + 127 = (X : ℤ) := by omega
    rw [hXeq, Int.emod_eq_of_lt (by omega) (by omega)]
  let s31Term : SymTerm := .app2 (.shr ⟨.s, .w32⟩) t184 (.const 31)
  have hs31 : evalInt envV M₀ s31Term = some 0 := by
    have h := evalInt_shr32_s (k := 31) (by decide) ht184
    simp only [Nat.cast_ofNat] at h
    rw [show s31Term = .app2 (.shr ⟨.s, .w32⟩) t184 (.const 31) from rfl, h,
        toSigned_eq_self (by omega) (by simp [Width.bits]; omega), Option.some.injEq]
    have hdiv0 : (X : ℤ) / 2 ^ 31 = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [hdiv0]; rfl
  let u25Term : SymTerm := .app2 (.shr ⟨.u, .w32⟩) s31Term (.const 25)
  have hu25 : evalInt envV M₀ u25Term = some 0 := by
    have h := evalInt_shr32_u (k := 25) (by decide) hs31
    simp only [Nat.cast_ofNat] at h
    exact h.trans (by rw [Option.some.injEq]; rfl)
  let add0Term : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) t184 u25Term
  have hadd0 : evalInt envV M₀ add0Term = some (X : ℤ) := by
    rw [show add0Term = .app2 (.ibin .add ⟨.s, .w32⟩) t184 u25Term from rfl,
        evalInt_add32 ht184 hu25, Option.some.injEq]
    rw [add_zero, Int.emod_eq_of_lt (by omega) (by omega)]
  let qTerm : SymTerm := .app2 (.shr ⟨.u, .w32⟩) add0Term (.const 7)
  have hq : evalInt envV M₀ qTerm = some (L.nctaid.x : ℤ) := by
    have h := evalInt_shr32_u (k := 7) (by decide) hadd0
    simp only [Nat.cast_ofNat] at h
    rw [show qTerm = .app2 (.shr ⟨.u, .w32⟩) add0Term (.const 7) from rfl, h, Option.some.injEq]
    have hdiv : (X : ℤ) / 2 ^ 7 = (L.nctaid.x : ℤ) := by omega
    rw [hdiv, Int.emod_eq_of_lt (by omega) (by omega)]
  let subTerm : SymTerm := .app2 (.ibin .sub ⟨.s, .w32⟩) qTerm (.var (.sreg .ctaidX))
  have hsub : evalInt envV M₀ subTerm = some ((L.nctaid.x - cx : ℕ) : ℤ) := by
    rw [show subTerm = .app2 (.ibin .sub ⟨.s, .w32⟩) qTerm (.var (.sreg .ctaidX)) from rfl,
        evalInt_sub32 hq hcx_e, Option.some.injEq]
    have : (L.nctaid.x : ℤ) - (cx : ℤ) = ((L.nctaid.x - cx : ℕ) : ℤ) := by omega
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  let shlTerm : SymTerm := .app2 (.shl ⟨.b, .w32⟩) subTerm (.const 7)
  have hshl : evalInt envV M₀ shlTerm = some ((L.nctaid.x * 128 - cx * 128 : ℕ) : ℤ) := by
    have h := evalInt_shl32 (bas := .b) (k := 7) (by decide) hsub
    simp only [Nat.cast_ofNat] at h
    rw [show shlTerm = .app2 (.shl ⟨.b, .w32⟩) subTerm (.const 7) from rfl, h, Option.some.injEq]
    have : ((L.nctaid.x - cx : ℕ) : ℤ) * 2 ^ 7 = ((L.nctaid.x * 128 - cx * 128 : ℕ) : ℤ) := by omega
    rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
  have hguard_ev : evalInt envV M₀ lseLog2Guard = some (if cx * 128 + tx < L.nctaid.x * 128 then 1 else 0) := by
    have hle := evalInt_setp_s (c := .le) (w := .w32) hshl htx_e
    have hnot := evalInt_pnot hle
    rw [show lseLog2Guard = .app1 .pnot (.app2 (.setp .le ⟨.s, .w32⟩) shlTerm (.var (.sreg .tidX))) from rfl,
        hnot,
        toSigned_eq_self (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (by omega) (by simp [Width.bits]; omega), Option.some.injEq]
    simp only [Cmp.eval, decide_eq_true_eq]
    split_ifs <;> omega
  -- Address evaluation
  have hm1 := evalInt_mulLo64 (bas := .s) hp200 ht3
  have hm2 := evalInt_mulLo64 (bas := .s) hp208 ht2
  have ha1 := evalInt_add64 (bas := .s) ht185 hm1
  have ha2 := evalInt_add64 (bas := .s) ha1 hm2
  have hshl2 := evalInt_shl64 (bas := .b) (k := 2) (by decide) ha2
  simp only [Nat.cast_ofNat] at hshl2
  have haddr_ev : evalInt envV M₀ lseLog2Addr =
      some ((paramInt L 176 .w64 + (((cx * 128 + tx : ℕ) : ℤ) +
        (cy : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
        (cz : ℤ) * signedBits .w64 (paramInt L 208 .w64)) * 4) % 2 ^ 64) := by
    rw [lseLog2Addr, evalInt_add64 hp176 hshl2, Option.some.injEq]
    have hinner :
        (((((cx * 128 + tx : ℕ) : ℤ) + paramInt L 200 .w64 * (cy : ℤ) % 2 ^ 64) % 2 ^ 64) +
          paramInt L 208 .w64 * (cz : ℤ) % 2 ^ 64) % 2 ^ 64 =
        (((cx * 128 + tx : ℕ) : ℤ) + (cy : ℤ) * paramInt L 200 .w64 + (cz : ℤ) * paramInt L 208 .w64) % 2 ^ 64 := by
      rw [mod_add_left, mod_add_right]
      have hre : ((cx * 128 + tx : ℕ) : ℤ) + paramInt L 200 .w64 * (cy : ℤ) % 2 ^ 64 + paramInt L 208 .w64 * (cz : ℤ) =
          (((cx * 128 + tx : ℕ) : ℤ) + paramInt L 208 .w64 * (cz : ℤ)) + paramInt L 200 .w64 * (cy : ℤ) % 2 ^ 64 := by ring
      rw [hre, mod_add_right]; congr 1; ring
    rw [Int.add_emod, Int.emod_emod, Int.mul_emod, hinner, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod,
        ← mod64_signed_linear3]
    rfl
  exact ⟨eval_of_evalInt_pure (M₀ := M₀) (by rfl) hguard_ev,
         eval_of_evalInt_pure (M₀ := M₀) (by rfl) haddr_ev⟩

/-! ## 6. Concrete Multi-CTA `SGridStep*` Frame & Footprint Soundness Theorem -/

set_option maxHeartbeats 800000 in
/-- **Concrete multi-CTA `SGridStep*` frame & footprint soundness for FA-4
`FlashAttentionBackwardPreprocess` (`sm100`, `sm100_8244a92ccb`)**:
for every launch `L` satisfying `CudaLaunchFits` and `(memSpec).pre L M₀`, and every multi-CTA
execution `SGridStep*` of the compiled PTX `body` (`stmt_of% ptx`), global memory outside the
kernel's output buffers is bit-for-bit preserved (`(memSpec).frame L M₀ (CellFnMem.of g.global)`)
and every in-flight async operation satisfies `AsyncOpAllowed`. -/
theorem sgrid_frame_and_footprint {L : Launch 𝕜}
    {regs : Fin L.nctaid.size → Fin 256 → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hm8 : M₀.CellsLe8)
    (hNoPair : ∀ a : Addr,
      (∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
        ∀ p w, OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ p w ∨
               OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L p w →
          (a : ℤ) + 8 ≤ p ∨ p + w.bytes ≤ a) →
      ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    {g : SGridConfig 𝕜 L.nctaid.size 256}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    ∀ c : Fin L.nctaid.size, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (OutputBufSpanOf L M₀) (fun _ _ => True) (stmtAsyncDsts body) op := by
  have hSp' := hSp
  dsimp only [memSpec, MemSpec.of] at hSp'
  obtain ⟨_, hcluster, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hall⟩ := hSp'
  have hobuf₀ : OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz₀) params binding stateViews L M₀ :=
    (hall sz₀ s₀ i₀ hpre₀).2.2.2.2.2.2
  have F₀ := extract_concrete_pre hL hpre₀
  have hspan_le : ∀ b w, OutputBufSpanOf L M₀ b w → (b : Nat) + w.bytes ≤ 2 ^ 64 := by
    intro b w hsp
    rcases hsp with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · have hb := outputBufferCell_bounds hobuf₀ (hc sz₀ s₀ i₀ hpre₀)
      have h2 := hb.2; simp only [Width.bytes] at h2 ⊢; dsimp only [Addr] at *; omega
    · have hb := outputBufferCell_bounds hobuf₀ (hc sz₀ s₀ i₀ hpre₀).2
      have h2 := hb.2; simp only [Width.bytes] at h2 ⊢; dsimp only [Addr] at *; omega
  cases hfp : fpExecStmt (stmtAsyncDsts body) [] [] [] body with
  | none =>
    have hchk := checkFp_eq
    rw [hfp] at hchk; simp [checkFp] at hchk
  | some out =>
    have hchk := checkFp_eq
    rw [hfp] at hchk
    simp only [checkFp, Bool.and_eq_true, List.isEmpty_iff] at hchk
    obtain ⟨hloops_nil, hops_chk⟩ := hchk
    have hmain := sgrid_footprint_of_fpExec_noPairStraddle
      (body := body) (hints := []) (out := out)
      (L := L) (regs := regs) (M₀ := M₀)
      (AW := OutputBufSpanOf L M₀) (AR := fun _ _ => True)
      hfp ?_ hm8 ?_ hsteps
    · refine ⟨fun a hfar_mem => ?_, hmain.2⟩
      change g.global.rd a = M₀.rd a
      have hfar_aw : ∀ b w, OutputBufSpanOf L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
        intro b w hsp
        rcases hsp with ⟨rfl, hcell⟩ | ⟨rfl, hcells⟩
        · have h0 := hfar_mem sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (Or.inr (hcell sz₀ s₀ i₀ hpre₀))
          simp only [Width.bytes] at h0 ⊢; dsimp only [Addr] at *; omega
        · obtain ⟨hc0, hc1⟩ := hcells sz₀ s₀ i₀ hpre₀
          have h0 := hfar_mem sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (Or.inr hc0)
          have h1 := hfar_mem sz₀ s₀ i₀ hpre₀ ((b + 4 : ℕ) : ℤ) .w32 (Or.inr hc1)
          simp only [Width.bytes] at h0 h1 ⊢; dsimp only [Addr] at *; omega
      exact hmain.1 a hfar_aw (hNoPair a hfar_mem)
    · intro c tid
      let cx : ℕ := (L.nctaid.pos c.val).x
      let cy : ℕ := (L.nctaid.pos c.val).y
      let cz : ℕ := (L.nctaid.pos c.val).z
      let tx : ℕ := tid.val
      have ⟨hpos_x, hpos_y, hpos_z⟩ := dim3_pos_lt c.isLt
      have htx_lt : tx < 256 := tid.isLt
      have hBpos : cz < sz₀.B := F₀.h_gz ▸ hpos_z
      have hHpos : cy < sz₀.H := F₀.h_gy ▸ hpos_y
      let env : Var → Option ℤ := fun
        | .sreg .ctaidX => some (cx : ℤ)
        | .sreg .ctaidY => some (cy : ℤ)
        | .sreg .ctaidZ => some (cz : ℤ)
        | .sreg .tidX => some (tx : ℤ)
        | .param 8 .w32 => some (paramInt L 8 .w32)
        | .param 96 .w64 => some (paramInt L 96 .w64)
        | .param 120 .w64 => some (paramInt L 120 .w64)
        | .param 128 .w64 => some (paramInt L 128 .w64)
        | .param 176 .w64 => some (paramInt L 176 .w64)
        | .param 200 .w64 => some (paramInt L 200 .w64)
        | .param 208 .w64 => some (paramInt L 208 .w64)
        | .param 216 .w64 => some (paramInt L 216 .w64)
        | .param 240 .w64 => some (paramInt L 240 .w64)
        | .param 248 .w64 => some (paramInt L 248 .w64)
        | _ => none
      have hcta_param : (L.cta c.val).param = L.param := Launch.param_cta L c.val
      have hcta_ntid : (L.cta c.val).ntid = some ⟨256, 1, 1⟩ := by
        unfold Launch.cta; simp [hcluster, Dim3.size, F₀.hntid]
      have hcta_ctaid : (L.cta c.val).ctaid = L.nctaid.pos c.val := by
        unfold Launch.cta; simp [hcluster, Dim3.size]
      have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by
        unfold Launch.cta; simp [hcluster, Dim3.size]
      have hEnvOk : FpEnvOk (L.cta c.val) tid.val env := {
        noInit := fun _ _ => rfl
        sreg32 := fun sr _ v hv z hz => by
          have hB_lt := F₀.hB_lt; have hH_lt := F₀.hH_lt; have hDqa := F₀.hDqa0_lt
          have hgy := F₀.h_gy; have hgz := F₀.h_gz
          cases sr <;> simp [env] at hz
          · subst hz
            simp [Launch.sreg, hcta_ntid, Launch.localTid, Launch.clustered, hcta_cluster,
              Dim3.size] at hv
            rw [Nat.mod_eq_of_lt htx_lt] at hv
            subst hv; exact ⟨rfl, by omega⟩
          · subst hz
            simp [Launch.sreg, hcta_ctaid, hcta_cluster, Launch.rankOf, Launch.clustered,
              Dim3.size, show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
            subst hv; exact ⟨rfl, by omega⟩
          · subst hz
            simp [Launch.sreg, hcta_ctaid, hcta_cluster, Launch.rankOf, Launch.clustered,
              Dim3.size, show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
            subst hv; exact ⟨rfl, by omega⟩
          · subst hz
            simp [Launch.sreg, hcta_ctaid, hcta_cluster, Launch.rankOf, Launch.clustered,
              Dim3.size, show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
            subst hv; exact ⟨rfl, by omega⟩
        sreg64 := fun sr hw _ _ _ hz => by
          cases sr <;> simp [env, SReg.width] at hw hz
        param := fun off w v hv z hz => by
          rw [hcta_param] at hv
          change MemRead.load L.param off w = some v at hv
          cases w <;> simp [env] at hz
          · by_cases h8 : off = 8
            · subst h8; simp at hz; subst hz
              rw [F₀.hload_8] at hv; injection hv with hv; subst hv
              refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h8_0 F₀.h8_32],
                by simp [Val.Fits, Width.bits]; exact ⟨F₀.h8_0, F₀.h8_32⟩⟩
            · simp [h8] at hz
          · by_cases h96 : off = 96
            · subst h96; simp at hz; subst hz
              rw [F₀.hload_96] at hv; injection hv with hv; subst hv
              refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h96_0 F₀.h96_64],
                by simp [Val.Fits, Width.bits]; exact ⟨F₀.h96_0, F₀.h96_64⟩⟩
            · by_cases h120 : off = 120
              · subst h120; simp at hz; subst hz
                rw [F₀.hload_120] at hv; injection hv with hv; subst hv
                refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h120_0 F₀.h120_64],
                  by simp [Val.Fits, Width.bits]; exact ⟨F₀.h120_0, F₀.h120_64⟩⟩
              · by_cases h128 : off = 128
                · subst h128; simp at hz; subst hz
                  rw [F₀.hload_128] at hv; injection hv with hv; subst hv
                  refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h128_0 F₀.h128_64],
                    by simp [Val.Fits, Width.bits]; exact ⟨F₀.h128_0, F₀.h128_64⟩⟩
                · by_cases h176 : off = 176
                  · subst h176; simp at hz; subst hz
                    rw [F₀.hload_176] at hv; injection hv with hv; subst hv
                    refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h176_0 F₀.h176_64],
                      by simp [Val.Fits, Width.bits]; exact ⟨F₀.h176_0, F₀.h176_64⟩⟩
                  · by_cases h200 : off = 200
                    · subst h200; simp at hz; subst hz
                      rw [F₀.hload_200] at hv; injection hv with hv; subst hv
                      refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h200_0 F₀.h200_64],
                        by simp [Val.Fits, Width.bits]; exact ⟨F₀.h200_0, F₀.h200_64⟩⟩
                    · by_cases h208 : off = 208
                      · subst h208; simp at hz; subst hz
                        rw [F₀.hload_208] at hv; injection hv with hv; subst hv
                        refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h208_0 F₀.h208_64],
                          by simp [Val.Fits, Width.bits]; exact ⟨F₀.h208_0, F₀.h208_64⟩⟩
                      · by_cases h216 : off = 216
                        · subst h216; simp at hz; subst hz
                          rw [F₀.hload_216] at hv; injection hv with hv; subst hv
                          refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h216_0 F₀.h216_64],
                            by simp [Val.Fits, Width.bits]; exact ⟨F₀.h216_0, F₀.h216_64⟩⟩
                        · by_cases h240 : off = 240
                          · subst h240; simp at hz; subst hz
                            rw [F₀.hload_240] at hv; injection hv with hv; subst hv
                            refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h240_0 F₀.h240_64],
                              by simp [Val.Fits, Width.bits]; exact ⟨F₀.h240_0, F₀.h240_64⟩⟩
                          · by_cases h248 : off = 248
                            · subst h248; simp at hz; subst hz
                              rw [F₀.hload_248] at hv; injection hv with hv; subst hv
                              refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h248_0 F₀.h248_64],
                                by simp [Val.Fits, Width.bits]; exact ⟨F₀.h248_0, F₀.h248_64⟩⟩
                            · simp [h96, h120, h128, h176, h200, h208, h216, h240, h248] at hz
      }
      refine ⟨env, hEnvOk, ?_, fun vc hvc => by rw [hloops_nil] at hvc; cases hvc⟩
      intro op hop
      rcases mem_of_checkOps hops_chk op hop with
        ⟨r, hr, site, rfl⟩ | ⟨g', hg', site, rfl⟩ | ⟨site, rfl⟩
      · -- Case 1: mPdPsum scalar w32 store (r < 8)
        intro _
        have ha := eval_pdpAddr (M₀ := M₀) (r := r) F₀ hpos_x hpos_y hpos_z htx_lt env
          rfl rfl rfl rfl rfl rfl rfl
        let row := cx * 128 + 16 * r + tx / 16
        have hrow : row < L.nctaid.x * 128 := by dsimp [row]; omega
        let baseAddr : ℤ := paramInt L 96 .w64 + ((row : ℤ) +
          (cy : ℤ) * signedBits .w64 (paramInt L 120 .w64) +
          (cz : ℤ) * signedBits .w64 (paramInt L 128 .w64)) * 4
        have hbc0 := mPdPsum_outputBufferCell F₀ hrow hHpos hBpos
        have hbounds := outputBufferCell_bounds hobuf₀ hbc0
        have hbase_nn : 0 ≤ baseAddr := hbounds.1
        have hmod : baseAddr % 2 ^ 64 = baseAddr := Int.emod_eq_of_lt hbase_nn (by simp [Width.bytes] at hbounds; omega)
        rw [hmod] at ha
        refine ⟨by decide, baseAddr, ha, ?_⟩
        intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        refine Or.inl ⟨rfl, fun sz' s' i' hpre' => ?_⟩
        have F' := extract_concrete_pre hL hpre'
        have htoNat : ((baseAddr.toNat + 0 * Width.w32.bytes : ℕ) : ℤ) = baseAddr := by
          simp [Int.toNat_of_nonneg hbase_nn]
        rw [htoNat]
        exact mPdPsum_outputBufferCell F' hrow (F'.h_gy ▸ hpos_y) (F'.h_gz ▸ hpos_z)
      · -- Case 2: mdQaccum st.global.v2.b64 vector store (g' < 16)
        intro _
        have ha := eval_dqaBase (M₀ := M₀) (g := g') F₀ hpos_x hpos_y hpos_z htx_lt env
          rfl rfl rfl rfl rfl rfl rfl
        let flat0 := cx * 16384 + 1024 * g' + tx * 4
        have hflat0 : flat0 < L.nctaid.x * 16384 := by dsimp [flat0]; omega
        let baseAddr : ℤ := paramInt L 216 .w64 + ((flat0 : ℤ) +
          (cy : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
          (cz : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4
        have hbc0 := mdQaccum_outputBufferCell F₀ hflat0 hHpos hBpos
        have hbounds := outputBufferCell_bounds hobuf₀ hbc0
        have hbase_nn : 0 ≤ baseAddr := hbounds.1
        have hmod : baseAddr % 2 ^ 64 = baseAddr := Int.emod_eq_of_lt hbase_nn (by simp [Width.bytes] at hbounds; omega)
        rw [hmod] at ha
        refine ⟨by decide, baseAddr, ha, ?_⟩
        intro j hj
        refine Or.inr ⟨rfl, fun sz' s' i' hpre' => ?_⟩
        have F' := extract_concrete_pre hL hpre'
        have hflat_j0 : flat0 + 2 * j < L.nctaid.x * 16384 := by dsimp [flat0]; omega
        have hflat_j1 : flat0 + 2 * j + 1 < L.nctaid.x * 16384 := by dsimp [flat0]; omega
        have htoNat : (baseAddr.toNat : ℤ) = baseAddr := Int.toNat_of_nonneg hbase_nn
        have haddr_j0 : ((baseAddr.toNat + j * Width.w64.bytes : ℕ) : ℤ) =
            paramInt L 216 .w64 + (((flat0 + 2 * j : ℕ) : ℤ) +
              (cy : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
              (cz : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4 := by
          simp only [Width.bytes]; push_cast; rw [htoNat]; dsimp [baseAddr]; ring
        have haddr_j1 : ((baseAddr.toNat + j * Width.w64.bytes + 4 : ℕ) : ℤ) =
            paramInt L 216 .w64 + (((flat0 + 2 * j + 1 : ℕ) : ℤ) +
              (cy : ℤ) * signedBits .w64 (paramInt L 240 .w64) +
              (cz : ℤ) * signedBits .w64 (paramInt L 248 .w64)) * 4 := by
          simp only [Width.bytes]; push_cast; rw [htoNat]; dsimp [baseAddr]; ring
        rw [haddr_j0, haddr_j1]
        exact ⟨mdQaccum_outputBufferCell F' hflat_j0 (F'.h_gy ▸ hpos_y) (F'.h_gz ▸ hpos_z),
               mdQaccum_outputBufferCell F' hflat_j1 (F'.h_gy ▸ hpos_y) (F'.h_gz ▸ hpos_z)⟩
      · -- Case 3: mLSElog2 scalar w32 store (guarded by lseLog2Guard)
        intro hpc
        have ⟨hg_ev, ha⟩ := eval_lseLog2 (M₀ := M₀) F₀ hpos_x hpos_y hpos_z htx_lt env
          rfl rfl rfl rfl rfl rfl rfl rfl
        have hrow : cx * 128 + tx < L.nctaid.x * 128 := by
          have h1 := hpc lseLog2Guard (List.Mem.head _)
          rw [hg_ev] at h1; by_contra hge; simp [cx, hge] at h1
        let row := cx * 128 + tx
        let baseAddr : ℤ := paramInt L 176 .w64 + ((row : ℤ) +
          (cy : ℤ) * signedBits .w64 (paramInt L 200 .w64) +
          (cz : ℤ) * signedBits .w64 (paramInt L 208 .w64)) * 4
        have hbc0 := mLSElog2_outputBufferCell F₀ hrow hHpos hBpos
        have hbounds := outputBufferCell_bounds hobuf₀ hbc0
        have hbase_nn : 0 ≤ baseAddr := hbounds.1
        have hmod : baseAddr % 2 ^ 64 = baseAddr := Int.emod_eq_of_lt hbase_nn (by simp [Width.bytes] at hbounds; omega)
        rw [hmod] at ha
        refine ⟨by decide, baseAddr, ha, ?_⟩
        intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        refine Or.inl ⟨rfl, fun sz' s' i' hpre' => ?_⟩
        have F' := extract_concrete_pre hL hpre'
        have htoNat : ((baseAddr.toNat + 0 * Width.w32.bytes : ℕ) : ℤ) = baseAddr := by
          simp [Int.toNat_of_nonneg hbase_nn]
        rw [htoNat]
        exact mLSElog2_outputBufferCell F' hrow (F'.h_gy ▸ hpos_y) (F'.h_gz ▸ hpos_z)
    · exact ⟨2 ^ 64 + 16,
        fun b w hsp => Or.inl (Nat.le_trans (hspan_le b w hsp) (by decide)),
        fun b w _ hsp _ _ _ => Nat.ne_of_gt (Nat.lt_of_le_of_lt (hspan_le b w hsp) (by decide))⟩

end ConcreteProof

#print axioms sgrid_frame_and_footprint

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_pr.sm100_8244a92ccb.Concrete
