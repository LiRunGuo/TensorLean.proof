import Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_split_hdim128_bf16_sm80.sm100.flash_fwd_split_hdim128_bf16_sm80
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.FootprintCertT
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for FA-2 `flash_fwd_splitkv_kernel` (`sm100_52e23ef9e4`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled `sm100` PTX
of `flash::flash_fwd_splitkv_kernel<kHeadDim=128, kBlockM=64, kBlockN=128, bf16, kNWarps=4,
Is_causal=false, Is_local=false, Has_alibi=false, Is_even_MN=false, Is_even_K=true,
Is_softcap=false, Split=true, Append_KV=false>` directly to:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)`
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`

for fixed-length launches (`cu_seqlens_q = cu_seqlens_k = leftpad_k = seqused_k = 0`, arbitrary
`seqlen_q` including non-multiples of 64 via per-store row bounds in `pc`) on the faithful domain
`SafeSplitKvSplit L sz` avoiding upstream Issue #3162 (`Nsplit * B * H * seqlen_q * 128 < 2^31`).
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
open _ZN5flash24flash_fwd_splitkv_kernelI23Flash_fwd_kernel_traitsILi128ELi64ELi128ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi4ES3_EELb0ELb0ELb0ELb0ELb1ELb0ELb1ELb0EEEvNS_16Flash_fwd_paramsE
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template
  (flash_fwd_splitkv_kernel_spec)

namespace FA_2.flash_fwd_splitkv_kernel.sm100_52e23ef9e4.Concrete

/-! ## 1. Compiled PTX & Kernel-Checked `fpExecStmtT` (All 42 Global Stores with Row Guards) -/

def ptx : String :=
  include_str "../../kernel.ptx"

def body : Stmt :=
  stmt_of% ptx "_ZN5flash24flash_fwd_splitkv_kernelI23Flash_fwd_kernel_traitsILi128ELi64ELi128ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi4ES3_EELb0ELb0ELb0ELb0ELb1ELb0ELb1ELb0EEEvNS_16Flash_fwd_paramsE"

private def tEq64 (off : Nat) : SymTerm :=
  .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param off .w64)) (.const 0)

private def tEq8 (off : Nat) : SymTerm :=
  .app2 (.setp .eq ⟨.s, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param off .w8))) (.const 0)

private def fixedAssumes : List (SymTerm × Bool) := [
  (tEq64 224, true), (tEq64 232, true), (tEq64 240, true),
  (tEq64 248, true), (tEq64 264, true),
  (tEq8 464, true), (tEq8 465, true)
]

-- Shared thread/CTA subterms (sm100, Split = true, Is_even_MN = false)
private def tCx64 : SymTerm :=
  .app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 6)

private def tSeqQ : SymTerm :=
  .app3 .selp
    (.app2 (.setp .ne ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0))
    .unknown
    (.var (.param 180 .w32))

private def tRemQ : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) tSeqQ tCx64

private def tBidB : SymTerm :=
  .app2 (.ibin .div ⟨.u, .w32⟩) (.var (.sreg .ctaidZ)) (.var (.param 96 .w32))

private def tBidH : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.sreg .ctaidZ))
    (.app2 (.ibin .mulLo ⟨.s, .w32⟩) tBidB (.var (.param 96 .w32)))

private def tSplitBHQ : SymTerm :=
  .app3 (.madLo ⟨.s, .w32⟩)
    (.app3 (.madLo ⟨.s, .w32⟩)
      (.app3 (.madLo ⟨.s, .w32⟩) (.var (.param 176 .w32)) (.var (.sreg .ctaidY)) tBidB)
      (.var (.param 96 .w32))
      tBidH)
    (.var (.param 180 .w32))
    tCx64

private def tRowNorm : SymTerm :=
  .app2 (.ibin .or ⟨.b, .w32⟩)
    (.app2 (.ibin .and ⟨.b, .w32⟩)
      (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 1))
      (.const 48))
    (.app2 (.ibin .and ⟨.b, .w32⟩)
      (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 2))
      (.const 7))

private def tRowEarly : SymTerm :=
  .app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 4)

private def lseNormAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 168 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app1 (.cvt false .w32 false .w64 .w64) tRowNorm)
        (.app1 (.cvt true .w32 true .w64 .w64) tSplitBHQ))
      (.const 2))

private def lseEarlyAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 168 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app1 (.cvt false .w32 false .w64 .w64) tRowEarly)
        (.app1 (.cvt true .w32 true .w64 .w64) tSplitBHQ))
      (.const 2))

private def tOaccumTid : SymTerm :=
  .app2 (.ibin .or ⟨.b, .w32⟩)
    (.app2 (.ibin .and ⟨.b, .w32⟩)
      (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 3))
      (.const 8064))
    (.app2 (.ibin .and ⟨.b, .w32⟩)
      (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 2))
      (.const 60))

private def oaccumBaseAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 120 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app1 (.cvt true .w32 true .w64 .w64)
          (.app2 (.ibin .mulLo ⟨.s, .w32⟩) tSplitBHQ (.var (.param 204 .w32))))
        (.app1 (.cvt false .w32 false .w64 .w64) tOaccumTid))
      (.const 2))

private def addB64 (a : SymTerm) (c : ℤ) : SymTerm :=
  .app2 (.ibin .add ⟨.b, .w64⟩) a (.const c)

private def oaccumAddr (rStep : Nat) (cHalf : Bool) : SymTerm :=
  if rStep == 0 && !cHalf then oaccumBaseAddr
  else addB64 oaccumBaseAddr ((rStep * 4096 + if cHalf then 256 else 0 : ℕ) : ℤ)

private def lseEarlyAt : Nat → SymTerm
  | 0 => lseEarlyAddr
  | n + 1 => addB64 lseEarlyAddr (((n + 1) * 32 : ℕ) : ℤ)

-- Row-bound guards at `pc[0]`
private def guardNotGe (lhs : SymTerm) : SymTerm :=
  .app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) lhs tRemQ)

private def guardLseNorm0 : SymTerm := guardNotGe tRowNorm
private def guardLseNorm8 : SymTerm := guardNotGe (.app2 (.ibin .add ⟨.s, .w32⟩) tRowNorm (.const 8))

private def guardRowEarly : Nat → SymTerm
  | 0 => tRowEarly
  | n + 1 => .app2 (.ibin .add ⟨.s, .w32⟩) tRowEarly (.const ((8 * (n + 1) : ℕ) : ℤ))

private def guardOaccum (rStep : Nat) : SymTerm := guardNotGe (guardRowEarly rStep)

private def tLane16Ne0 : SymTerm :=
  .app2 (.setp .ne ⟨.s, .w32⟩)
    (.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 15))
    (.const 0)

private def guardLseEarly (rStep : Nat) : SymTerm :=
  .app1 .pnot (.app2 (.pbin .or) tLane16Ne0 (.app2 (.setp .ge ⟨.s, .w32⟩) (guardRowEarly rStep) tRemQ))

private def expectedOaccum (g0 a : SymTerm) : Bool :=
  (List.range 8).any fun r =>
    symTermEq g0 (guardOaccum r) &&
    (symTermEq a (oaccumAddr r false) || symTermEq a (oaccumAddr r true))

private def expectedLse (g0 a : SymTerm) : Bool :=
  (symTermEq g0 guardLseNorm0 && symTermEq a lseNormAddr) ||
  (symTermEq g0 guardLseNorm8 && symTermEq a (addB64 lseNormAddr 32)) ||
  (List.range 8).any fun r => symTermEq g0 (guardLseEarly r) && symTermEq a (lseEarlyAt r)

private def expectedOp (op : SymTmaOp) : Bool :=
  match op with
  | .memStore _ (g0 :: _) a .w32 1 => expectedLse g0 a
  | .memStore _ (g0 :: _) a .w32 4 => expectedOaccum g0 a
  | _ => false

private def checkFp : Bool :=
  match fpExecStmtT (stmtAsyncDsts body) [] fixedAssumes .empty [] body with
  | some out => out.loops.isEmpty && out.ops.all expectedOp
  | none => false

set_option maxHeartbeats 16000000 in
private theorem checkFp_eq : checkFp = true := by rfl

private theorem expectedOaccum_spec {g0 a : SymTerm} (h : expectedOaccum g0 a = true) :
    ∃ rStep cHalf, rStep < 8 ∧ g0 = guardOaccum rStep ∧ a = oaccumAddr rStep cHalf := by
  unfold expectedOaccum at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr, hmatch⟩ := h
  rw [List.mem_range] at hr
  simp only [Bool.and_eq_true, Bool.or_eq_true, symTermEq_iff] at hmatch
  rcases hmatch with ⟨rfl, rfl | rfl⟩
  · exact ⟨r, false, hr, rfl, rfl⟩
  · exact ⟨r, true, hr, rfl, rfl⟩

private theorem expectedLse_spec {g0 a : SymTerm} (h : expectedLse g0 a = true) :
    (g0 = guardLseNorm0 ∧ a = lseNormAddr) ∨
    (g0 = guardLseNorm8 ∧ a = addB64 lseNormAddr 32) ∨
    ∃ rStep < 8, g0 = guardLseEarly rStep ∧ a = lseEarlyAt rStep := by
  unfold expectedLse at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, symTermEq_iff, List.any_eq_true, List.mem_range] at h
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨r, hr, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨r, hr, rfl, rfl⟩)

private theorem fpExec_spec :
    ∃ out, fpExecStmtT (stmtAsyncDsts body) [] fixedAssumes .empty [] body = some out ∧
      out.loops = [] ∧
      ∀ op ∈ out.ops,
        (∃ s rest, op = .memStore s (guardLseNorm0 :: rest) lseNormAddr .w32 1) ∨
        (∃ s rest, op = .memStore s (guardLseNorm8 :: rest) (addB64 lseNormAddr 32) .w32 1) ∨
        (∃ s rest rStep, rStep < 8 ∧ op = .memStore s (guardLseEarly rStep :: rest) (lseEarlyAt rStep) .w32 1) ∨
        (∃ s rest rStep cHalf, rStep < 8 ∧ op = .memStore s (guardOaccum rStep :: rest) (oaccumAddr rStep cHalf) .w32 4) := by
  have hchk := checkFp_eq
  unfold checkFp at hchk
  cases hfp : fpExecStmtT (stmtAsyncDsts body) [] fixedAssumes .empty [] body with
  | none => rw [hfp] at hchk; cases hchk
  | some out =>
    rw [hfp] at hchk; simp only [Bool.and_eq_true] at hchk
    refine ⟨out, rfl, ?_, ?_⟩
    · cases hl : out.loops with
      | nil => rfl
      | cons _ _ => rw [hl] at hchk; cases hchk.1
    · intro op hop
      have h1 := List.all_eq_true.mp hchk.2 op hop
      cases op with
      | store _ _ _ _ _ | load _ _ _ _ _ => cases h1
      | memStore s pc a w cnt =>
        cases pc with
        | nil => cases h1
        | cons g0 rest =>
          cases w with
          | w32 =>
            match cnt with
            | 1 =>
              dsimp only [expectedOp] at h1
              rcases expectedLse_spec h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rStep, hr, rfl, rfl⟩
              · exact Or.inl ⟨s, rest, rfl⟩
              · exact Or.inr (Or.inl ⟨s, rest, rfl⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨s, rest, rStep, hr, rfl⟩))
            | 4 =>
              dsimp only [expectedOp] at h1
              obtain ⟨rStep, cHalf, hr, rfl, rfl⟩ := expectedOaccum_spec h1
              exact Or.inr (Or.inr (Or.inr ⟨s, rest, rStep, cHalf, hr, rfl⟩))
            | 0 | 2 | 3 | _ + 5 => cases h1
          | _ => cases h1

/-! ## 2. Pure `SymTerm` Evaluation & Row-Guard Extraction Helpers -/

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Faithful safe domain avoiding upstream Issue #3162 (`Nsplit * B * H * seqlen_q * 128 < 2^31`). -/
def SafeSplitKvSplit (L : Launch 𝕜) (sz : Sizes) : Prop :=
  (sz.Nsplit : ℤ) * (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) * paramInt L 180 .w32 * 128 < 2 ^ 31

/-- Allowed global writes: `.w32` (`fp32`) output cells (`oaccum` and `softmax_lseaccum`). -/
def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (a : Addr) (w : Width) : Prop :=
  w = .w32 ∧ ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (a : ℤ) .w32

private def isPureSymTerm : SymTerm → Bool
  | .const _ | .var _ => true
  | .app1 f a => !f.isData && isPureSymTerm a
  | .app2 f a b => !f.isData && (match f with | .cutValue _ _ => false | _ => true) && isPureSymTerm a && isPureSymTerm b
  | .app3 f a b c => (match f with | .selp | .madLo _ | .madWide _ | .bfe _ | .prmt => true | _ => false) &&
      isPureSymTerm a && isPureSymTerm b && isPureSymTerm c
  | .unknown => false

private theorem evalVal_eq_map_int_eval {env : Var → Option ℤ} {M₀ : Mem 𝕜} :
    ∀ {t : SymTerm}, isPureSymTerm t = true →
      t.evalVal (fun v => (env v).map Val.int) M₀ = (t.eval env).map Val.int
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .unknown, h => by cases h
  | .app1 f a, h => by
    simp only [isPureSymTerm, Bool.and_eq_true, Bool.not_eq_true'] at h
    have iha := evalVal_eq_map_int_eval (env := env) (M₀ := M₀) h.2
    simp only [SymTerm.evalVal, SymTerm.eval, iha, Option.bind_eq_bind]
    cases ha : a.eval env with
    | none => rfl
    | some za =>
      simp only [Option.map_some, Option.bind_some]
      rw [Fn1.evalIn_of_not_isData env (by simp [h.1]), Fn1.evalVal_int h.1]
  | .app2 f a b, h => by
    simp only [isPureSymTerm, Bool.and_eq_true, Bool.not_eq_true'] at h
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
    simp only [isPureSymTerm, Bool.and_eq_true] at h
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
            rfl
    | _ => simp at h

private def evalInt (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (t : SymTerm) : Option ℤ :=
  match t.evalVal env M with | some (.int z) => some z | _ => none

private theorem evalVal_of_evalInt {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (h : evalInt env M t = some z) : t.evalVal env M = some (.int z) := by
  unfold evalInt at h; cases hv : t.evalVal env M <;> simp [hv] at h
  rename_i v; cases v <;> simp at h; subst h; rfl

private theorem eval_of_evalInt_pure {env : Var → Option ℤ} {M₀ : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (hpure : isPureSymTerm t = true)
    (h : evalInt (fun v => (env v).map Val.int) M₀ t = some z) :
    t.eval env = some z := by
  have hv := evalVal_of_evalInt h
  rw [evalVal_eq_map_int_eval (env := env) (M₀ := M₀) hpure] at hv
  cases he : t.eval env <;> simp [he] at hv
  exact congrArg some hv

private theorem evalInt_var {env : Var → Option ℤ} {M : Mem 𝕜} {v : Var} {z : ℤ}
    (h : env v = some z) :
    evalInt (fun v => (env v).map Val.int) M (.var v) = some z := by
  dsimp only [evalInt, SymTerm.evalVal]; rw [h]; rfl

private theorem toSigned_mod (w : Width) (x : ℤ) :
    toSigned w x % 2 ^ w.bits = x % 2 ^ w.bits := by
  unfold toSigned
  split_ifs with h
  · rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod]
  · rfl

private theorem toSigned_w32_mod (x : ℤ) : toSigned .w32 x % 2 ^ 32 = x % 2 ^ 32 :=
  toSigned_mod .w32 x

private theorem toSigned_w64_mod (x : ℤ) : toSigned .w64 x % 2 ^ 64 = x % 2 ^ 64 :=
  toSigned_mod .w64 x

private theorem evalInt_add32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (h0 : 0 ≤ x + y) (h1 : x + y < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .add ⟨.s, .w32⟩) a b) = some (x + y) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.add_emod, toSigned_w32_mod, toSigned_w32_mod, ← Int.add_emod]
  exact Int.emod_eq_of_lt h0 (by omega)

private theorem evalInt_sub32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (h0 : 0 ≤ x - y) (h1 : x - y < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .sub ⟨.s, .w32⟩) a b) = some (x - y) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.sub_emod, toSigned_w32_mod, toSigned_w32_mod, ← Int.sub_emod]
  exact Int.emod_eq_of_lt h0 (by omega)

private theorem evalInt_mulLo32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (h0 : 0 ≤ x * y) (h1 : x * y < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .mulLo ⟨.s, .w32⟩) a b) = some (x * y) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.mul_emod, toSigned_w32_mod, toSigned_w32_mod, ← Int.mul_emod]
  exact Int.emod_eq_of_lt h0 (by omega)

private theorem evalInt_divU32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) (hy0 : 0 < y) (hy1 : y < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .div ⟨.u, .w32⟩) a b) = some (x / y) := by
  have hle : x / y ≤ x := Int.ediv_le_self y hx0
  have hnn : 0 ≤ x / y := Int.ediv_nonneg hx0 (le_of_lt hy0)
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq,
    show y ≠ 0 by omega, false_and, or_false, Option.map_some, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  exact Int.emod_eq_of_lt hnn (by omega)

private theorem evalInt_madLo32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b c : SymTerm} {x y z : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hc : evalInt env M c = some z)
    (h0 : 0 ≤ x * y + z) (h1 : x * y + z < 2 ^ 31) :
    evalInt env M (.app3 (.madLo ⟨.s, .w32⟩) a b c) = some (x * y + z) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, evalVal_of_evalInt hc,
    Option.bind_some, Fn3.evalVal, Fn3.isData, Bool.false_eq_true, ↓reduceIte,
    Fn3.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt h0 (by omega)

private theorem evalInt_shl32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ} {k : ℕ}
    (hk : k < 32) (ha : evalInt env M a = some x) (h0 : 0 ≤ x) (h1 : x * 2 ^ k < 2 ^ 31) :
    evalInt env M (.app2 (.shl ⟨.b, .w32⟩) a (.const (k : ℤ))) = some (x * 2 ^ k) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  have hlt : ¬ (32 ≤ (k : ℤ).toNat) := by omega
  have hnat : (k : ℤ).toNat = k := Int.toNat_natCast k
  have hnn : 0 ≤ x * 2 ^ k := mul_nonneg h0 (by positivity)
  have hmin : min k 32 = k := Nat.min_eq_left (by omega)
  simp only [hlt, ↓reduceIte, hnat, hmin, Int.shiftLeft_eq]
  exact Int.emod_eq_of_lt hnn (by omega)

private theorem evalInt_shrU32_nat {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x k : ℕ}
    (hk : k < 32) (ha : evalInt env M a = some (x : ℤ)) (hx : x < 2 ^ 32) :
    evalInt env M (.app2 (.shr ⟨.u, .w32⟩) a (.const (k : ℤ))) = some ((x / 2 ^ k : ℕ) : ℤ) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.bits, reduceCtorEq, Option.map_some, Option.some.injEq]
  have hnat : (k : ℤ).toNat = k := Int.toNat_natCast k
  have hmin : min k 32 = k := Nat.min_eq_left (by omega)
  have hmod : (x : ℤ) % 2 ^ 32 = (x : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg x) (by exact_mod_cast hx)
  have hdiv : ((x : ℤ) / (2 : ℤ) ^ k) = ((x / 2 ^ k : ℕ) : ℤ) := by
    rw [show (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) by push_cast; rfl, ← Int.natCast_ediv]
  have hdiv_lt : ((x / 2 ^ k : ℕ) : ℤ) < 2 ^ 32 := by
    have : x / 2 ^ k ≤ x := Nat.div_le_self x (2 ^ k)
    omega
  simp only [hnat, hmin, hmod, Int.shiftRight_eq_div_pow, hdiv]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) hdiv_lt

private theorem evalInt_and32_nat {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x mask : ℕ}
    (ha : evalInt env M a = some (x : ℤ)) (hx : x < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .and ⟨.b, .w32⟩) a (.const (mask : ℤ))) =
      some (((x &&& (mask % 2 ^ 32)) : ℕ) : ℤ) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, Option.map_some, Option.some.injEq]
  have hxmod : ((x : ℤ) % 2 ^ 32).toNat = x := by
    rw [Int.emod_eq_of_lt (Nat.cast_nonneg x) (by omega)]; exact Int.toNat_natCast x
  have hmmod : ((mask : ℤ) % 2 ^ 32).toNat = mask % 2 ^ 32 := by
    rw [show (2 ^ 32 : ℤ) = ((2 ^ 32 : ℕ) : ℤ) by rfl, ← Int.natCast_emod, Int.toNat_natCast]
  have hlt : ((x &&& (mask % 2 ^ 32) : ℕ) : ℤ) < 2 ^ 32 := by
    have : x &&& (mask % 2 ^ 32) ≤ x := Nat.and_le_left
    omega
  rw [hxmod, hmmod]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt

private theorem evalInt_or32_nat {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : evalInt env M a = some (x : ℤ)) (hb : evalInt env M b = some (y : ℤ))
    (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .or ⟨.b, .w32⟩) a b) = some (((x ||| y : ℕ) : ℤ)) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, Option.map_some, Option.some.injEq]
  have hxmod : ((x : ℤ) % 2 ^ 32).toNat = x := by
    rw [Int.emod_eq_of_lt (Nat.cast_nonneg x) (by omega)]; exact Int.toNat_natCast x
  have hymod : ((y : ℤ) % 2 ^ 32).toNat = y := by
    rw [Int.emod_eq_of_lt (Nat.cast_nonneg y) (by omega)]; exact Int.toNat_natCast y
  have hlt : ((x ||| y : ℕ) : ℤ) < 2 ^ 32 := by
    have h1 : x ||| y < 2 ^ 31 := Nat.or_lt_two_pow hx hy
    omega
  rw [hxmod, hymod]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt

private theorem evalInt_cvt_s32_s64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M (.app1 (.cvt true .w32 true .w64 .w64) a) = some x := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    Option.map_some, Option.some.injEq]
  have hx32 : x % 2 ^ Width.w32.bits = x := Int.emod_eq_of_lt hx0 (by simp only [Width.bits]; omega)
  have sx : toSigned .w32 x = x := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  simp only [hx32, sx, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
  rw [Int.emod_emod]
  exact Int.emod_eq_of_lt hx0 (by simp only [Width.bits]; omega)

private theorem evalInt_cvt_u32_u64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) :
    evalInt env M (.app1 (.cvt false .w32 false .w64 .w64) a) = some x := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    Option.map_some, Option.some.injEq]
  have hx32 : x % 2 ^ Width.w32.bits = x := Int.emod_eq_of_lt hx0 (by simp only [Width.bits]; omega)
  simp only [hx32, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, and_false]
  rw [Int.emod_emod]
  exact Int.emod_eq_of_lt hx0 (by simp only [Width.bits]; omega)

private theorem evalInt_add64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic}
    {a1 a2 : SymTerm} {x y : ℤ}
    (h1 : evalInt env M a1 = some x) (h2 : evalInt env M a2 = some y) :
    evalInt env M (.app2 (.ibin .add ⟨bas, .w64⟩) a1 a2) = some ((x + y) % 2 ^ 64) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt h1, evalVal_of_evalInt h2,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, IBin.eval, Option.map_some, Option.some.injEq]
  cases bas with
  | s =>
    simp only [ITy.read, Width.bits, ↓reduceIte]
    rw [Int.add_emod, toSigned_w64_mod, toSigned_w64_mod, ← Int.add_emod]
  | b | u | f =>
    simp only [ITy.read, Width.bits, reduceCtorEq, ↓reduceIte]

private theorem evalInt_shl64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ} {k : ℕ}
    (hk : k < 64) (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shl ⟨.b, .w64⟩) a (.const (k : ℤ))) = some ((x * 2 ^ k) % 2 ^ 64) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  have hnat : (k : ℤ).toNat = k := Int.toNat_natCast k
  have hmin : min k 64 = k := Nat.min_eq_left (by omega)
  simp only [hnat, hmin, Int.shiftLeft_eq]

private theorem evalInt_eq64_zero {env : Var → Option ℤ} {M : Mem 𝕜} {off : Nat}
    (h : env (.param off .w64) = some 0) :
    (tEq64 off).eval env = some 1 := by
  apply eval_of_evalInt_pure (M₀ := M) (by rfl)
  dsimp only [tEq64, evalInt, SymTerm.evalVal]
  rw [h]
  simp [Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, Width.bits, toSigned, Cmp.eval]

private theorem evalInt_eq8_zero {env : Var → Option ℤ} {M : Mem 𝕜} {off : Nat}
    (h : env (.param off .w8) = some 0) :
    (tEq8 off).eval env = some 1 := by
  apply eval_of_evalInt_pure (M₀ := M) (by rfl)
  dsimp only [tEq8, evalInt, SymTerm.evalVal]
  rw [h]
  simp [Fn2.evalVal, Fn2.isData, Fn1.evalVal, Fn1.isData, Fn2.eval, Fn1.eval, ITy.read, Width.bits, toSigned, Cmp.eval]

private theorem eval_tRemQ {env : Var → Option ℤ} {seqQ cx64 : ℤ}
    (hp224 : env (.param 224 .w64) = some 0)
    (hp180 : env (.param 180 .w32) = some seqQ)
    (hcx64 : tCx64.eval env = some cx64)
    (h0 : 0 ≤ seqQ - cx64) (h1 : seqQ - cx64 < 2 ^ 31) :
    tRemQ.eval env = some (seqQ - cx64) := by
  have hne : (SymTerm.app2 (.setp .ne ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0)).eval env = some 0 := by
    simp [SymTerm.eval, hp224, Fn2.eval, ITy.read, Width.bits, toSigned, Cmp.eval]
  have hsq : tSeqQ.eval env = some seqQ := by
    unfold tSeqQ
    rw [SymTerm.eval, hne]
    simp [SymTerm.eval, hp180]
  dsimp only [tRemQ, SymTerm.eval]
  simp only [Option.bind_eq_bind, hsq, hcx64, Option.bind_some,
    Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.sub_emod, toSigned_w32_mod, toSigned_w32_mod, ← Int.sub_emod]
  exact Int.emod_eq_of_lt h0 (by omega)

private theorem lt_of_guardNotGe {env : Var → Option ℤ} {lhs : SymTerm} {x rem : ℤ}
    (hlhs : lhs.eval env = some x) (hrem : tRemQ.eval env = some rem)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hr0 : 0 ≤ rem) (hr1 : rem < 2 ^ 31)
    (hg : (guardNotGe lhs).eval env ≠ some 0) :
    x < rem := by
  dsimp only [guardNotGe, SymTerm.eval] at hg
  simp only [Option.bind_eq_bind, hlhs, hrem, Option.bind_some,
    Fn1.evalIn, Fn1.eval, Fn2.eval, ITy.read, Width.bits, Cmp.eval] at hg
  have sx : toSigned .w32 x = x := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have sr : toSigned .w32 rem = rem := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  rw [sx, sr] at hg
  by_contra hge
  have hge' : rem ≤ x := by omega
  simp [hge'] at hg

private theorem lt_of_guardOrNotGe {env : Var → Option ℤ} {lhs : SymTerm} {x rem : ℤ}
    (hlane : ∃ z, tLane16Ne0.eval env = some z)
    (hlhs : lhs.eval env = some x) (hrem : tRemQ.eval env = some rem)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hr0 : 0 ≤ rem) (hr1 : rem < 2 ^ 31)
    (hg : (SymTerm.app1 .pnot (.app2 (.pbin .or) tLane16Ne0 (.app2 (.setp .ge ⟨.s, .w32⟩) lhs tRemQ))).eval env ≠ some 0) :
    x < rem := by
  obtain ⟨zl, hzl⟩ := hlane
  dsimp only [SymTerm.eval] at hg
  simp only [Option.bind_eq_bind, hzl, hlhs, hrem, Option.bind_some,
    Fn1.evalIn, Fn1.eval, Fn2.eval, ITy.read, Width.bits, Cmp.eval] at hg
  have sx : toSigned .w32 x = x := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have sr : toSigned .w32 rem = rem := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  rw [sx, sr] at hg
  by_contra hge
  have hge' : rem ≤ x := by omega
  simp [hge'] at hg

/-! ## 3. Precondition Extraction & `OutputCell` Lemmas (`Split = true, Is_even_MN = false`) -/

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  h_appends : sz.appends = false
  h_withSplits : decide (1 < sz.Nsplit) = true
  h_d       : sz.D = 128
  h_dround  : paramInt L 204 .w32 = 128
  h_b       : paramInt L 176 .w32 = (sz.B : ℤ) ∧ (sz.B : ℤ) < 2 ^ 31
  h_h       : paramInt L 96 .w32 = (sz.Hk * sz.G : ℤ) ∧ (sz.Hk * sz.G : ℤ) < 2 ^ 31
  h_nsplit  : paramInt L 444 .w32 = (sz.Nsplit : ℤ) ∧ sz.Nsplit ≤ 128
  hgx       : (L.nctaid.x : ℤ) = (signedBits .w32 (paramInt L 180 .w32) + 64 - 1).tdiv 64
  hgy       : L.nctaid.y = sz.Nsplit
  hgz       : L.nctaid.z = sz.B * (sz.Hk * sz.G)
  hseq_eq   : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 180 .w32
  hp180_bnd : 0 < sz.B → 0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31
  hp224_0   : MemRead.intAt? L.param 224 .w64 = some 0
  hp232_0   : MemRead.intAt? L.param 232 .w64 = some 0
  hp240_0   : MemRead.intAt? L.param 240 .w64 = some 0
  hp248_0   : MemRead.intAt? L.param 248 .w64 = some 0
  hp264_0   : MemRead.intAt? L.param 264 .w64 = some 0
  hp464_0   : MemRead.intAt? L.param 464 .w8 = some 0
  hp465_0   : MemRead.intAt? L.param 465 .w8 = some 0
  hp96_i    : MemRead.intAt? L.param 96 .w32 = some (paramInt L 96 .w32)
  hp120_i   : MemRead.intAt? L.param 120 .w64 = some (paramInt L 120 .w64)
  hp168_i   : MemRead.intAt? L.param 168 .w64 = some (paramInt L 168 .w64)
  hp176_i   : MemRead.intAt? L.param 176 .w32 = some (paramInt L 176 .w32)
  hp180_i   : MemRead.intAt? L.param 180 .w32 = some (paramInt L 180 .w32)
  hp204_i   : MemRead.intAt? L.param 204 .w32 = some (paramInt L 204 .w32)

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

private theorem intAt?_zero_of_load {L : Launch 𝕜} {off : Nat} {w : Width}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (nm : String) (ty : SrcType)
    (hb : binding nm = some (.param (params[0]'(by decide)).name off ty))
    (hw : ty.ptxWidth = some w) (hnf : ∀ fmt, ty ≠ .float fmt)
    (hload : MemRead.load L.param off w = some (.int 0)) :
    MemRead.intAt? L.param off w = some 0 := by
  have hf := cuda_param_facts hC nm off ty w hb hw hnf
  have h0 : paramInt L off w = 0 := by
    have := hf.1; rw [hload] at this; exact Val.int.inj (Option.some.inj this.symm)
  rw [← h0]; exact hf.2.1

private theorem signedBits_eq_of_nonneg {w : Width} {u v : ℤ}
    (hu0 : 0 ≤ u) (hu1 : u < 2 ^ w.bits) (hv0 : 0 ≤ v) (heq : signedBits w u = v) :
    u < 2 ^ (w.bits - 1) ∧ u = v := by
  dsimp [signedBits] at heq
  split_ifs at heq with h
  · exact ⟨h, heq⟩
  · exfalso
    have hge : (2 : ℤ) ^ (w.bits - 1) ≤ u := by omega
    have hlt : u - 2 ^ w.bits < 0 := by omega
    omega

set_option maxHeartbeats 800000 in
private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hcuQ0 : MemRead.load L.param 224 .w64 = some (.int 0))
    (hcuK0 : MemRead.load L.param 232 .w64 = some (.int 0))
    (hlp0  : MemRead.load L.param 240 .w64 = some (.int 0))
    (hsuk0 : MemRead.load L.param 248 .w64 = some (.int 0))
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  have p96  := cuda_param_facts hC "params.h" 96 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p120 := cuda_param_facts hC "params.oaccum_ptr" 120 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
  have p168 := cuda_param_facts hC "params.softmax_lseaccum_ptr" 168 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
  have p176 := cuda_param_facts hC "params.b" 176 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p180 := cuda_param_facts hC "params.seqlen_q" 180 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p184 := cuda_param_facts hC "params.seqlen_k" 184 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p188 := cuda_param_facts hC "params.seqlen_knew" 188 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p192 := cuda_param_facts hC "params.d" 192 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p204 := cuda_param_facts hC "params.d_rounded" 204 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p264 := cuda_param_facts hC "params.knew_ptr" 264 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
  have p444 := cuda_param_facts hC "params.num_splits" 444 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p464 := cuda_param_facts hC "params.unpadded_lse" 464 .bool .w8 rfl rfl (fun _ h => nomatch h)
  have p465 := cuda_param_facts hC "params.seqlenq_ngroups_swapped" 465 .bool .w8 rfl rfl (fun _ h => nomatch h)
  have h224_0 := intAt?_zero_of_load hC "params.cu_seqlens_q" (.pointer (.int .w32 true)) rfl rfl (fun _ h => nomatch h) hcuQ0
  have h232_0 := intAt?_zero_of_load hC "params.cu_seqlens_k" (.pointer (.int .w32 true)) rfl rfl (fun _ h => nomatch h) hcuK0
  have h240_0 := intAt?_zero_of_load hC "params.leftpad_k" (.pointer (.int .w32 true)) rfl rfl (fun _ h => nomatch h) hlp0
  have h248_0 := intAt?_zero_of_load hC "params.seqused_k" (.pointer (.int .w32 true)) rfl rfl (fun _ h => nomatch h) hsuk0
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, flash_fwd_splitkv_kernel_spec, Spec.Lowering.lower] at hpre
  have hApp_pre : sz.appends = false := by
    cases ha : sz.appends
    · rfl
    · cases hs : decide (1 < sz.Nsplit) <;> rw [ha, hs] at hpre <;> dsimp only at hpre <;> {
        rcases hpre with ⟨_, hLow⟩
        have h39 := hLow _ (List.mem_of_getElem? (i := 39) rfl)
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at h39
      }
  have hSplit_pre : decide (1 < sz.Nsplit) = true := by
    cases hs : decide (1 < sz.Nsplit)
    · rw [hApp_pre, hs] at hpre; dsimp only at hpre
      rcases hpre with ⟨_, hLow⟩
      have h79 := hLow _ (List.mem_of_getElem? (i := 79) rfl)
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at h79
    · rfl
  rw [hApp_pre, hSplit_pre] at hpre; dsimp only at hpre
  rcases hpre with ⟨_, hLow⟩
  have c1  := hLow _ (List.mem_of_getElem? (i := 1)  rfl)
  have c17 := hLow _ (List.mem_of_getElem? (i := 17) rfl)
  have c18 := hLow _ (List.mem_of_getElem? (i := 18) rfl)
  have c21 := hLow _ (List.mem_of_getElem? (i := 21) rfl)
  have c23 := hLow _ (List.mem_of_getElem? (i := 23) rfl)
  have c32 := hLow _ (List.mem_of_getElem? (i := 32) rfl)
  have c35 := hLow _ (List.mem_of_getElem? (i := 35) rfl)
  have c37 := hLow _ (List.mem_of_getElem? (i := 37) rfl)
  have c43 := hLow _ (List.mem_of_getElem? (i := 43) rfl)
  have c46 := hLow _ (List.mem_of_getElem? (i := 46) rfl)
  have c56 := hLow _ (List.mem_of_getElem? (i := 56) rfl)
  have c77 := hLow _ (List.mem_of_getElem? (i := 77) rfl)
  clear hLow
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    p176.2.1, p96.2.1, p192.2.1, p204.2.1, p444.2.1, p184.2.1, p180.2.1, p188.2.1, p264.2.1]
    at c17 c18 c21 c23 c32 c35 c37 c56 c77
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    h224_0, h232_0, h240_0, h248_0, p184.2.1, p180.2.1, p464.2.1, p465.2.1]
    at c43 c46
  have c17' : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := c17
  obtain ⟨h_b_31, h_b_eq⟩ := signedBits_eq_of_nonneg p176.2.2.1 p176.2.2.2 (by positivity) c17'
  simp only [Width.bits, Nat.reduceSub] at h_b_31; rw [h_b_eq] at h_b_31
  have c18' : signedBits .w32 (paramInt L 96 .w32) = (sz.Hk * sz.G : ℤ) := by push_cast at c18 ⊢; exact c18
  obtain ⟨h_h_31, h_h_eq⟩ := signedBits_eq_of_nonneg p96.2.2.1 p96.2.2.2 (by positivity) c18'
  simp only [Width.bits, Nat.reduceSub] at h_h_31; rw [h_h_eq] at h_h_31
  have c35' : signedBits .w32 (paramInt L 444 .w32) = (sz.Nsplit : ℤ) := c35
  obtain ⟨_, h_ns_eq⟩ := signedBits_eq_of_nonneg p444.2.2.1 p444.2.2.2 (by positivity) c35'
  have h_d_eq : signedBits .w32 (paramInt L 192 .w32) = 128 := c56.2
  rw [h_d_eq] at c23
  have h204_sb : signedBits .w32 (paramInt L 204 .w32) = 128 := by norm_num at c23; exact c23
  obtain ⟨_, h204_eq⟩ := signedBits_eq_of_nonneg p204.2.2.1 p204.2.2.2 (by decide) h204_sb
  have h464_0 : paramInt L 464 .w8 = 0 := by
    by_contra hne
    simp only [hne, ↓reduceIte, ne_eq, not_true_eq_false, false_and] at c43
  have h465_0 : paramInt L 465 .w8 = 0 := by
    by_contra hne
    simp only [hne, ↓reduceIte, h464_0, zero_ne_one, false_and, not_false_eq_true] at c46
    simp at c46
  rw [c17, c18, c35] at c77
  have hgz_eq : L.nctaid.z = sz.B * (sz.Hk * sz.G) := by
    have h1 : (L.nctaid.z : ℤ) = (sz.B : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) := by push_cast at c77 ⊢; exact c77.2.2
    exact_mod_cast h1
  have hseq_and_180 : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 180 .w32 ∧
      (0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31) := by
    intro b
    have h1b := c1 ⟨b, ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h224_0, p180.2.1] at h1b
    obtain ⟨h180_31, h180_eq⟩ := signedBits_eq_of_nonneg p180.2.2.1 p180.2.2.2 (Nat.cast_nonneg _) h1b
    simp only [Width.bits, Nat.reduceSub] at h180_31
    exact ⟨h180_eq.symm, p180.2.2.1, h180_31⟩
  exact {
    h_appends := hApp_pre
    h_withSplits := hSplit_pre
    h_d       := by omega
    h_dround  := h204_eq
    h_b       := ⟨h_b_eq, h_b_31⟩
    h_h       := ⟨h_h_eq, h_h_31⟩
    h_nsplit  := ⟨h_ns_eq, by omega⟩
    hgx       := by omega
    hgy       := by omega
    hgz       := hgz_eq
    hseq_eq   := fun b => (hseq_and_180 b).1
    hp180_bnd := fun hB => (hseq_and_180 ⟨0, hB⟩).2
    hp224_0   := h224_0
    hp232_0   := h232_0
    hp240_0   := h240_0
    hp248_0   := h248_0
    hp264_0   := c37.1 ▸ p264.2.1
    hp464_0   := h464_0 ▸ p464.2.1
    hp465_0   := h465_0 ▸ p465.2.1
    hp96_i    := p96.2.1
    hp120_i   := p120.2.1
    hp168_i   := p168.2.1
    hp176_i   := p176.2.1
    hp180_i   := p180.2.1
    hp204_i   := p204.2.1
  }

private theorem outputCell_oaccum {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (sp : Fin sz.Nsplit) (b : Fin sz.B) (h : Fin (sz.Hk * sz.G))
    (i : Fin (sz.seqlen_q b)) (d : Fin sz.D) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 120 .w64 +
        (((((sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
          (sz.seqlen_q b : ℤ) + (i.val : ℤ)) * 128 + (d.val : ℤ)) * 4) .w32 := by
  unfold OutputCell
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_kernel_spec]
  rw [F.h_appends, F.h_withSplits]; dsimp only
  refine ⟨_, rfl, _, List.Mem.head _, _, rfl, ⟨sp, b, h, i, d, ()⟩, .float .fp32, ?_, rfl⟩
  dsimp only [Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
  have hsb176 : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by
    have := F.h_b.2; rw [F.h_b.1]; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hsb96 : signedBits .w32 (paramInt L 96 .w32) = (sz.Hk * sz.G : ℤ) := by
    have := F.h_h.2; rw [F.h_h.1]; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hsb180 : signedBits .w32 (paramInt L 180 .w32) = (sz.seqlen_q b : ℤ) := by
    have hB : 0 < sz.B := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
    have hbnd := F.hp180_bnd hB
    rw [F.hseq_eq b]; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hsb204 : signedBits .w32 (paramInt L 204 .w32) = 128 := by
    rw [F.h_dround]; decide
  have hbase : eval binding params L M₀
      ((Layout.Expr.var "Split").ite (Layout.Expr.var "params.oaccum_ptr") (Layout.Expr.var "params.o_ptr")) =
      some (.pointer (paramInt L 120 .w64) (.float .fp32)) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, F.hp120_i]
  have hoff : eval binding params L M₀
      ((Layout.Expr.var "Split").ite
        ((((((sp.val : Layout.Expr) * Layout.Expr.var "params.b" + (b.val : Layout.Expr)) *
            Layout.Expr.var "params.h" + (h.val : Layout.Expr)) *
            Layout.Expr.var "params.seqlen_q" + (i.val : Layout.Expr)) *
            Layout.Expr.var "params.d_rounded" + (d.val : Layout.Expr)))
        ((Layout.Expr.var "params.cu_seqlens_q").ite
            ((Layout.Expr.var "params.cu_seqlens_q").get (b.val : Layout.Expr) * Layout.Expr.var "params.o_row_stride")
            ((b.val : Layout.Expr) * Layout.Expr.var "params.o_batch_stride") +
          (i.val : Layout.Expr) * Layout.Expr.var "params.o_row_stride" +
          (h.val : Layout.Expr) * Layout.Expr.var "params.o_head_stride" +
          (d.val : Layout.Expr))) =
      some (.int (((((sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
        (sz.seqlen_q b : ℤ) + (i.val : ℤ)) * 128 + (d.val : ℤ))) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      F.hp176_i, F.hp96_i, F.hp180_i, F.hp204_i, hsb176, hsb96, hsb180, hsb204]
  exact eval_add_ptr_int hbase hoff rfl

private theorem outputCell_lseaccum {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (sp : Fin sz.Nsplit) (b : Fin sz.B) (h : Fin (sz.Hk * sz.G)) (i : Fin (sz.seqlen_q b)) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 168 .w64 +
        ((((sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
          (sz.seqlen_q b : ℤ) + (i.val : ℤ)) * 4) .w32 := by
  unfold OutputCell
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_kernel_spec]
  rw [F.h_appends, F.h_withSplits]; dsimp only
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.head _), _, rfl, ⟨sp, b, h, i, ()⟩, .float .fp32, ?_, rfl⟩
  dsimp only [Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
  have hsb176 : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by
    have := F.h_b.2; rw [F.h_b.1]; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hsb96 : signedBits .w32 (paramInt L 96 .w32) = (sz.Hk * sz.G : ℤ) := by
    have := F.h_h.2; rw [F.h_h.1]; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hsb180 : signedBits .w32 (paramInt L 180 .w32) = (sz.seqlen_q b : ℤ) := by
    have hB : 0 < sz.B := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
    have hbnd := F.hp180_bnd hB
    rw [F.hseq_eq b]; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hbase : eval binding params L M₀
      (Layout.Expr.var "params.softmax_lseaccum_ptr") =
      some (.pointer (paramInt L 168 .w64) (.float .fp32)) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, F.hp168_i]
  have hoff : eval binding params L M₀
      ((((sp.val : Layout.Expr) * Layout.Expr.var "params.b" + (b.val : Layout.Expr)) *
          Layout.Expr.var "params.h" + (h.val : Layout.Expr)) *
          Layout.Expr.var "params.seqlen_q" + (i.val : Layout.Expr)) =
      some (.int ((((sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
        (sz.seqlen_q b : ℤ) + (i.val : ℤ))) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      F.hp176_i, F.hp96_i, F.hp180_i, hsb176, hsb96, hsb180]
  exact eval_add_ptr_int hbase hoff rfl

private theorem outputCell_inMem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hvim : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀) {addr : ℤ} {w : Width}
    (hc : OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ addr w) :
    0 ≤ addr ∧ addr + (w.bytes : ℤ) ≤ 2 ^ 64 := by
  obtain ⟨layout, hlay, view, hview, fl, hfl, idx, target, hev, htw⟩ := hc
  exact (hvim layout hlay).2 view hview fl hfl idx addr target w hev htw

/-! ## 4. Exact Symbolic Address & Row-Guard Evaluation for All 42 Global Stores -/

private structure OpsEval (L : Launch 𝕜) (sz : Sizes) (F : ConcretePreFacts L sz)
    (cid : Dim3) (t : ℕ) (hcy_lt : cid.y < L.nctaid.y) (hcz_lt : cid.z < L.nctaid.z)
    (env : Var → Option ℤ) : Prop where
  hH_pos     : 0 < sz.Hk * sz.G
  hBidB_lt   : cid.z / (sz.Hk * sz.G) < sz.B
  hBidH_lt   : cid.z % (sz.Hk * sz.G) < sz.Hk * sz.G
  hAssumes   : ∀ p ∈ fixedAssumes, p.1.eval env = some (if p.2 then 1 else 0)
  hLseNorm0  : lseNormAddr.eval env =
      some ((paramInt L 168 .w64 +
        ((((cid.y : ℤ) * (sz.B : ℤ) + ((cid.z / (sz.Hk * sz.G) : ℕ) : ℤ)) * (sz.Hk * sz.G : ℤ) +
          ((cid.z % (sz.Hk * sz.G) : ℕ) : ℤ)) * paramInt L 180 .w32 +
          ((cid.x * 64 + ((t / 32) * 16 + (t % 32) / 4) : ℕ) : ℤ)) * 4) % 2 ^ 64)
  hLseNorm8  : (addB64 lseNormAddr 32).eval env =
      some ((paramInt L 168 .w64 +
        ((((cid.y : ℤ) * (sz.B : ℤ) + ((cid.z / (sz.Hk * sz.G) : ℕ) : ℤ)) * (sz.Hk * sz.G : ℤ) +
          ((cid.z % (sz.Hk * sz.G) : ℕ) : ℤ)) * paramInt L 180 .w32 +
          ((cid.x * 64 + ((t / 32) * 16 + (t % 32) / 4) + 8 : ℕ) : ℤ)) * 4) % 2 ^ 64)
  hLseEarly  : ∀ rStep < 8, (lseEarlyAt rStep).eval env =
      some ((paramInt L 168 .w64 +
        ((((cid.y : ℤ) * (sz.B : ℤ) + ((cid.z / (sz.Hk * sz.G) : ℕ) : ℤ)) * (sz.Hk * sz.G : ℤ) +
          ((cid.z % (sz.Hk * sz.G) : ℕ) : ℤ)) * paramInt L 180 .w32 +
          ((cid.x * 64 + (t / 16 + 8 * rStep) : ℕ) : ℤ)) * 4) % 2 ^ 64)
  hOaccum    : ∀ rStep < 8, ∀ cHalf : Bool, (oaccumAddr rStep cHalf).eval env =
      some ((paramInt L 120 .w64 +
        (((((cid.y : ℤ) * (sz.B : ℤ) + ((cid.z / (sz.Hk * sz.G) : ℕ) : ℤ)) * (sz.Hk * sz.G : ℤ) +
          ((cid.z % (sz.Hk * sz.G) : ℕ) : ℤ)) * paramInt L 180 .w32 +
          ((cid.x * 64 + (t / 16 + 8 * rStep) : ℕ) : ℤ)) * 128 +
          (((t % 16) * 4 + (if cHalf then 64 else 0) : ℕ) : ℤ)) * 4) % 2 ^ 64)
  hGLseNorm0 : guardLseNorm0.eval env ≠ some 0 →
      ((cid.x * 64 + ((t / 32) * 16 + (t % 32) / 4) : ℕ) : ℤ) < paramInt L 180 .w32
  hGLseNorm8 : guardLseNorm8.eval env ≠ some 0 →
      ((cid.x * 64 + ((t / 32) * 16 + (t % 32) / 4) + 8 : ℕ) : ℤ) < paramInt L 180 .w32
  hGOaccum   : ∀ rStep < 8, (guardOaccum rStep).eval env ≠ some 0 →
      ((cid.x * 64 + (t / 16 + 8 * rStep) : ℕ) : ℤ) < paramInt L 180 .w32
  hGLseEarly : ∀ rStep < 8, (guardLseEarly rStep).eval env ≠ some 0 →
      ((cid.x * 64 + (t / 16 + 8 * rStep) : ℕ) : ℤ) < paramInt L 180 .w32

set_option maxHeartbeats 600000 in
private theorem eval_all_ops {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) (hSafe : SafeSplitKvSplit L sz)
    (cid : Dim3) (t : ℕ)
    (hcx_lt : cid.x < L.nctaid.x) (hcy_lt : cid.y < L.nctaid.y) (hcz_lt : cid.z < L.nctaid.z)
    (ht : t < 128)
    (env : Var → Option ℤ)
    (htx : env (.sreg .tidX) = some (t : ℤ))
    (hcx : env (.sreg .ctaidX) = some (cid.x : ℤ))
    (hcy : env (.sreg .ctaidY) = some (cid.y : ℤ))
    (hcz : env (.sreg .ctaidZ) = some (cid.z : ℤ))
    (hp96  : env (.param 96 .w32)  = some (paramInt L 96 .w32))
    (hp120 : env (.param 120 .w64) = some (paramInt L 120 .w64))
    (hp168 : env (.param 168 .w64) = some (paramInt L 168 .w64))
    (hp176 : env (.param 176 .w32) = some (paramInt L 176 .w32))
    (hp180 : env (.param 180 .w32) = some (paramInt L 180 .w32))
    (hp204 : env (.param 204 .w32) = some (paramInt L 204 .w32))
    (hp224 : env (.param 224 .w64) = some 0)
    (hp232 : env (.param 232 .w64) = some 0)
    (hp240 : env (.param 240 .w64) = some 0)
    (hp248 : env (.param 248 .w64) = some 0)
    (hp264 : env (.param 264 .w64) = some 0)
    (hp464 : env (.param 464 .w8)  = some 0)
    (hp465 : env (.param 465 .w8)  = some 0) :
    OpsEval L sz F cid t hcy_lt hcz_lt env := by
  have hcz' : cid.z < sz.B * (sz.Hk * sz.G) := F.hgz ▸ hcz_lt
  have hH_pos : 0 < sz.Hk * sz.G := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hcz'
  have hB_pos : 0 < sz.B := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hcz'
  have hBidB_lt : cid.z / (sz.Hk * sz.G) < sz.B :=
    (Nat.div_lt_iff_lt_mul hH_pos).mpr (by simpa [Nat.mul_comm] using hcz')
  have hBidH_lt : cid.z % (sz.Hk * sz.G) < sz.Hk * sz.G := Nat.mod_lt _ hH_pos
  let sp : Fin sz.Nsplit := ⟨cid.y, F.hgy ▸ hcy_lt⟩
  let b : Fin sz.B := ⟨cid.z / (sz.Hk * sz.G), hBidB_lt⟩
  let h : Fin (sz.Hk * sz.G) := ⟨cid.z % (sz.Hk * sz.G), hBidH_lt⟩
  let rowNorm : ℕ := (t / 32) * 16 + (t % 32) / 4
  let rowEarly : ℕ := t / 16
  let venv : Var → Option (Val 𝕜) := fun v => (env v).map Val.int
  have hp180_bnd := F.hp180_bnd hB_pos
  have hsb180 : signedBits .w32 (paramInt L 180 .w32) = paramInt L 180 .w32 := by
    dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hLq_eq : (sz.seqlen_q b : ℤ) = paramInt L 180 .w32 := F.hseq_eq b
  have hgx_eq : (L.nctaid.x : ℤ) = (paramInt L 180 .w32 + 63) / 64 := by
    have hg := F.hgx; rw [hsb180] at hg
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at hg
    omega
  have hcx64_lt_Lq : cid.x * 64 < sz.seqlen_q b := by
    have hcx' : (cid.x : ℤ) < (paramInt L 180 .w32 + 63) / 64 := by
      exact_mod_cast (hgx_eq ▸ (Int.ofNat_lt.mpr hcx_lt))
    omega
  have hLq_pos : 0 < sz.seqlen_q b := Nat.lt_of_le_of_lt (Nat.zero_le _) hcx64_lt_Lq
  have hNsplit_pos : 0 < sz.Nsplit := Nat.lt_of_le_of_lt (Nat.zero_le _) sp.isLt
  have hSB_le : (sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ) + 1 ≤ (sz.Nsplit : ℤ) * (sz.B : ℤ) := by
    have hs1 : (sp.val : ℤ) + 1 ≤ (sz.Nsplit : ℤ) := by exact_mod_cast sp.isLt
    have hb1 : (b.val : ℤ) + 1 ≤ (sz.B : ℤ) := by exact_mod_cast b.isLt
    have hm := mul_le_mul_of_nonneg_right hs1 (Nat.cast_nonneg sz.B)
    linarith
  have hSBH_le : ((sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ) + 1 ≤
      (sz.Nsplit : ℤ) * (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) := by
    have hh1 : (h.val : ℤ) + 1 ≤ (sz.Hk * sz.G : ℤ) := by exact_mod_cast h.isLt
    have hm := mul_le_mul_of_nonneg_right hSB_le (by positivity : (0 : ℤ) ≤ (sz.Hk * sz.G : ℤ))
    linarith
  have hSBHQ_lt : ((((sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
      (sz.seqlen_q b : ℤ) + ((cid.x * 64 : ℕ) : ℤ)) * 128 < 2 ^ 31 := by
    have hrow : ((cid.x * 64 : ℕ) : ℤ) < (sz.seqlen_q b : ℤ) := by exact_mod_cast hcx64_lt_Lq
    have hsafe' : (sz.Nsplit : ℤ) * (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) * (sz.seqlen_q b : ℤ) * 128 < 2 ^ 31 := by
      rw [hLq_eq]; exact hSafe
    have hm := mul_le_mul_of_nonneg_right hSBH_le (Nat.cast_nonneg (sz.seqlen_q b))
    linarith
  have hSBHQ_lt31 : (((sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
      (sz.seqlen_q b : ℤ) + ((cid.x * 64 : ℕ) : ℤ) < 2 ^ 31 := by
    have hnn : 0 ≤ (((sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
        (sz.seqlen_q b : ℤ) + ((cid.x * 64 : ℕ) : ℤ) := by positivity
    omega
  have hSBH_lt31 : ((sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ) < 2 ^ 31 := by
    have h1 : (1 : ℤ) ≤ (sz.seqlen_q b : ℤ) := by omega
    have hnn : 0 ≤ ((sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ) := by positivity
    have hm := mul_le_mul_of_nonneg_left h1 hnn
    linarith
  have hSB_lt31 : (sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ) < 2 ^ 31 := by
    have h1 : (1 : ℤ) ≤ (sz.Hk * sz.G : ℤ) := by omega
    have hnn : 0 ≤ (sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ) := by positivity
    have hm := mul_le_mul_of_nonneg_left h1 hnn
    linarith
  have hcz_lt31 : (cid.z : ℤ) < 2 ^ 31 := by
    have hns1 : (1 : ℤ) ≤ (sz.Nsplit : ℤ) := by omega
    have h1 : (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) ≤ (sz.Nsplit : ℤ) * (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) := by
      have hm := mul_le_mul_of_nonneg_right hns1 (by positivity : (0 : ℤ) ≤ (sz.B : ℤ) * (sz.Hk * sz.G : ℤ))
      linarith
    have h2 : (sz.Nsplit : ℤ) * (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) * 128 < 2 ^ 31 := by
      have hLq1 : (1 : ℤ) ≤ paramInt L 180 .w32 := by omega
      have hnn : 0 ≤ (sz.Nsplit : ℤ) * (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) := by positivity
      have hm := mul_le_mul_of_nonneg_left hLq1 hnn
      dsimp only [SafeSplitKvSplit] at hSafe
      linarith
    have hcz_z : (cid.z : ℤ) < (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) := by exact_mod_cast hcz'
    omega
  have hcx64_lt31 : (cid.x : ℤ) * 64 < 2 ^ 31 := by omega
  -- Variable evaluations
  have htid_ev : evalInt venv M₀ (.var (.sreg .tidX)) = some (t : ℤ) := evalInt_var htx
  have hcx_ev  : evalInt venv M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := evalInt_var hcx
  have hcy_ev  : evalInt venv M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := evalInt_var hcy
  have hcz_ev  : evalInt venv M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := evalInt_var hcz
  have hp96_ev : evalInt venv M₀ (.var (.param 96 .w32)) = some (sz.Hk * sz.G : ℤ) := by
    rw [← F.h_h.1]; exact evalInt_var hp96
  have hp120_ev : evalInt venv M₀ (.var (.param 120 .w64)) = some (paramInt L 120 .w64) := evalInt_var hp120
  have hp168_ev : evalInt venv M₀ (.var (.param 168 .w64)) = some (paramInt L 168 .w64) := evalInt_var hp168
  have hp176_ev : evalInt venv M₀ (.var (.param 176 .w32)) = some (sz.B : ℤ) := by
    rw [← F.h_b.1]; exact evalInt_var hp176
  have hp180_ev : evalInt venv M₀ (.var (.param 180 .w32)) = some (sz.seqlen_q b : ℤ) := by
    rw [hLq_eq]; exact evalInt_var hp180
  have hp204_ev : evalInt venv M₀ (.var (.param 204 .w32)) = some 128 := by
    rw [← F.h_dround]; exact evalInt_var hp204
  -- Shared subterms
  have htCx64_ev : evalInt venv M₀ tCx64 = some ((cid.x : ℤ) * 64) := by
    unfold tCx64
    have h1 := evalInt_shl32 (k := 6) (by decide) hcx_ev (Nat.cast_nonneg cid.x) (by norm_num; omega)
    norm_num at h1; exact h1
  have htCx64_pure : tCx64.eval env = some ((cid.x : ℤ) * 64) :=
    eval_of_evalInt_pure (M₀ := M₀) (by rfl) htCx64_ev
  have htRemQ_ev : tRemQ.eval env = some (paramInt L 180 .w32 - (cid.x : ℤ) * 64) :=
    eval_tRemQ hp224 hp180 htCx64_pure (by omega) (by omega)
  have htBidB_ev : evalInt venv M₀ tBidB = some (b.val : ℤ) := by
    unfold tBidB
    have h1 := evalInt_divU32 hcz_ev hp96_ev (Nat.cast_nonneg _) (by omega)
      (by exact_mod_cast hH_pos) (by have := F.h_h.2; omega)
    have hdiv : (cid.z : ℤ) / (sz.Hk * sz.G : ℤ) = (b.val : ℤ) := by
      dsimp only [b]; rw [show (sz.Hk * sz.G : ℤ) = ((sz.Hk * sz.G : ℕ) : ℤ) by push_cast; rfl, ← Int.natCast_ediv]
    rw [hdiv] at h1; exact h1
  have htBidH_ev : evalInt venv M₀ tBidH = some (h.val : ℤ) := by
    unfold tBidH
    have hmul_le : (b.val : ℤ) * (sz.Hk * sz.G : ℤ) ≤ (cid.z : ℤ) := by
      dsimp only [b]; exact_mod_cast Nat.div_mul_le_self cid.z (sz.Hk * sz.G)
    have hmul_nn : (0 : ℤ) ≤ (b.val : ℤ) * (sz.Hk * sz.G : ℤ) := by positivity
    have hm := evalInt_mulLo32 htBidB_ev hp96_ev hmul_nn (by omega)
    have hs := evalInt_sub32 hcz_ev hm (by omega) (by omega)
    have hmod : (cid.z : ℤ) - (b.val : ℤ) * (sz.Hk * sz.G : ℤ) = (h.val : ℤ) := by
      dsimp only [b, h]
      have hdm := Nat.div_add_mod cid.z (sz.Hk * sz.G)
      have hdm' : (sz.Hk * sz.G : ℤ) * (cid.z / (sz.Hk * sz.G) : ℕ) + (cid.z % (sz.Hk * sz.G) : ℕ) = (cid.z : ℤ) := by
        exact_mod_cast hdm
      linarith
    rw [hmod] at hs; exact hs
  have htSplitBHQ_ev : evalInt venv M₀ tSplitBHQ =
      some ((((sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
        (sz.seqlen_q b : ℤ) + (cid.x : ℤ) * 64) := by
    unfold tSplitBHQ
    have hm1 := evalInt_madLo32 hp176_ev hcy_ev htBidB_ev (by positivity) (by dsimp only [sp] at hSB_lt31; linarith)
    have hm1' : evalInt venv M₀ (.app3 (.madLo ⟨.s, .w32⟩) (.var (.param 176 .w32)) (.var (.sreg .ctaidY)) tBidB) =
        some ((sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) := by
      convert hm1 using 2; dsimp only [sp]; ring
    have hm2 := evalInt_madLo32 hm1' hp96_ev htBidH_ev (by positivity) hSBH_lt31
    exact evalInt_madLo32 hm2 hp180_ev htCx64_ev (by positivity) (by push_cast at hSBHQ_lt31; exact hSBHQ_lt31)
  have htRowNorm_ev : evalInt venv M₀ tRowNorm = some (rowNorm : ℤ) := by
    unfold tRowNorm
    have hs1 := evalInt_shrU32_nat (k := 1) (by decide) htid_ev (by omega)
    have ha1 := evalInt_and32_nat (mask := 48) hs1 (by omega)
    have hs2 := evalInt_shrU32_nat (k := 2) (by decide) htid_ev (by omega)
    have ha2 := evalInt_and32_nat (mask := 7) hs2 (by omega)
    have hor := evalInt_or32_nat ha1 ha2
      (by have : (t / 2 ^ 1) &&& (48 % 2 ^ 32) ≤ 48 := Nat.le_trans Nat.and_le_right (by decide); omega)
      (by have : (t / 2 ^ 2) &&& (7 % 2 ^ 32) ≤ 7 := Nat.le_trans Nat.and_le_right (by decide); omega)
    have hbits : ∀ n < 128, ((n / 2 ^ 1) &&& (48 % 2 ^ 32)) ||| ((n / 2 ^ 2) &&& (7 % 2 ^ 32)) =
        (n / 32) * 16 + (n % 32) / 4 := by decide
    rw [hbits t ht] at hor; exact hor
  have htRowEarly_ev : evalInt venv M₀ tRowEarly = some (rowEarly : ℤ) := by
    unfold tRowEarly
    have h1 := evalInt_shrU32_nat (k := 4) (by decide) htid_ev (by omega)
    simpa [rowEarly] using h1
  have htOaccumTid_ev : evalInt venv M₀ tOaccumTid = some (((rowEarly * 128 + (t % 16) * 4 : ℕ) : ℤ)) := by
    unfold tOaccumTid
    have hs1 := evalInt_shl32 (k := 3) (by decide) htid_ev (Nat.cast_nonneg t) (by omega)
    have hs1' : evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 3)) =
        some (((t * 8 : ℕ) : ℤ)) := by simpa [Nat.cast_mul] using hs1
    have ha1 := evalInt_and32_nat (mask := 8064) hs1' (by omega)
    have hs2 := evalInt_shl32 (k := 2) (by decide) htid_ev (Nat.cast_nonneg t) (by omega)
    have hs2' : evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 2)) =
        some (((t * 4 : ℕ) : ℤ)) := by simpa [Nat.cast_mul] using hs2
    have ha2 := evalInt_and32_nat (mask := 60) hs2' (by omega)
    have hor := evalInt_or32_nat ha1 ha2
      (by have : (t * 8) &&& (8064 % 2 ^ 32) ≤ 8064 := Nat.le_trans Nat.and_le_right (by decide); omega)
      (by have : (t * 4) &&& (60 % 2 ^ 32) ≤ 60 := Nat.le_trans Nat.and_le_right (by decide); omega)
    have hbits : ∀ n < 128, ((n * 8) &&& (8064 % 2 ^ 32)) ||| ((n * 4) &&& (60 % 2 ^ 32)) =
        (n / 16) * 128 + (n % 16) * 4 := by decide
    rw [hbits t ht] at hor; exact hor
  have hLane16_some : ∃ z, tLane16Ne0.eval env = some z := by
    have ha := evalInt_and32_nat (mask := 15) htid_ev (by omega)
    have hap : (SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 15)).eval env =
        some (((t &&& (15 % 2 ^ 32) : ℕ) : ℤ)) :=
      eval_of_evalInt_pure (M₀ := M₀) (by rfl) ha
    refine ⟨if toSigned .w32 ((t &&& (15 % 2 ^ 32) : ℕ) : ℤ) ≠ toSigned .w32 0 then 1 else 0, ?_⟩
    unfold tLane16Ne0
    rw [SymTerm.eval, hap]
    simp [SymTerm.eval, Fn2.eval, ITy.read, Width.bits, Cmp.eval]
  have hGuardRow_ev : ∀ rStep < 8, (guardRowEarly rStep).eval env = some ((rowEarly + 8 * rStep : ℕ) : ℤ) := by
    intro rStep hrStep
    cases rStep with
    | zero =>
      simpa [guardRowEarly] using eval_of_evalInt_pure (M₀ := M₀) (by rfl) htRowEarly_ev
    | succ r =>
      have hc : evalInt venv M₀ (.const ((8 * (r + 1) : ℕ) : ℤ)) = some ((8 * (r + 1) : ℕ) : ℤ) := rfl
      have hadd := evalInt_add32 htRowEarly_ev hc (by dsimp only [rowEarly]; omega) (by dsimp only [rowEarly]; omega)
      have hpure : isPureSymTerm (guardRowEarly (r + 1)) = true := by
        have h1 : isPureSymTerm tRowEarly = true := by rfl
        simp only [guardRowEarly, isPureSymTerm, Fn2.isData, Bool.not_false, Bool.and_true, h1]
      have he := eval_of_evalInt_pure (M₀ := M₀) hpure hadd
      simpa [Nat.cast_add] using he
  -- Evaluate `lseNormAddr`, `lseEarlyAddr`, `oaccumBaseAddr`
  have hlseNorm_ev : evalInt venv M₀ lseNormAddr =
      some ((paramInt L 168 .w64 +
        ((((cid.y : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
          paramInt L 180 .w32 + ((cid.x * 64 + rowNorm : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    unfold lseNormAddr
    have hc1 := evalInt_cvt_u32_u64 htRowNorm_ev (Nat.cast_nonneg _) (by dsimp only [rowNorm]; omega)
    have hc2 := evalInt_cvt_s32_s64 htSplitBHQ_ev (by positivity) (by push_cast at hSBHQ_lt31; exact hSBHQ_lt31)
    have ha64 := evalInt_add64 (bas := .s) hc1 hc2
    have hsh := evalInt_shl64 (k := 2) (by decide) ha64
    simp only [show (2 : ℤ) ^ 2 = 4 by decide, Nat.cast_ofNat] at hsh
    rw [evalInt_add64 (bas := .s) hp168_ev hsh]
    congr 1
    rw [Int.add_emod, Int.emod_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
    congr 1; rw [hLq_eq]; dsimp only [sp]; push_cast; ring
  have hlseEarly_ev : evalInt venv M₀ lseEarlyAddr =
      some ((paramInt L 168 .w64 +
        ((((cid.y : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
          paramInt L 180 .w32 + ((cid.x * 64 + rowEarly : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    unfold lseEarlyAddr
    have hc1 := evalInt_cvt_u32_u64 htRowEarly_ev (Nat.cast_nonneg _) (by dsimp only [rowEarly]; omega)
    have hc2 := evalInt_cvt_s32_s64 htSplitBHQ_ev (by positivity) (by push_cast at hSBHQ_lt31; exact hSBHQ_lt31)
    have ha64 := evalInt_add64 (bas := .s) hc1 hc2
    have hsh := evalInt_shl64 (k := 2) (by decide) ha64
    simp only [show (2 : ℤ) ^ 2 = 4 by decide, Nat.cast_ofNat] at hsh
    rw [evalInt_add64 (bas := .s) hp168_ev hsh]
    congr 1
    rw [Int.add_emod, Int.emod_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
    congr 1; rw [hLq_eq]; dsimp only [sp]; push_cast; ring
  have hoaccumBase_ev : evalInt venv M₀ oaccumBaseAddr =
      some ((paramInt L 120 .w64 +
        (((((cid.y : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
          paramInt L 180 .w32 + ((cid.x * 64 + rowEarly : ℕ) : ℤ)) * 128 +
          (((t % 16) * 4 : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    unfold oaccumBaseAddr
    have hm := evalInt_mulLo32 htSplitBHQ_ev hp204_ev (by positivity) (by push_cast at hSBHQ_lt; exact hSBHQ_lt)
    have hc1 := evalInt_cvt_s32_s64 hm (by positivity) (by push_cast at hSBHQ_lt; exact hSBHQ_lt)
    have hc2 := evalInt_cvt_u32_u64 htOaccumTid_ev (Nat.cast_nonneg _) (by dsimp only [rowEarly]; omega)
    have ha64 := evalInt_add64 (bas := .s) hc1 hc2
    have hsh := evalInt_shl64 (k := 2) (by decide) ha64
    simp only [show (2 : ℤ) ^ 2 = 4 by decide, Nat.cast_ofNat] at hsh
    rw [evalInt_add64 (bas := .s) hp120_ev hsh]
    congr 1
    rw [Int.add_emod, Int.emod_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
    congr 1; rw [hLq_eq]; dsimp only [sp]; push_cast; ring
  refine ⟨hH_pos, hBidB_lt, hBidH_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [fixedAssumes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact evalInt_eq64_zero (M := M₀) hp224
    · exact evalInt_eq64_zero (M := M₀) hp232
    · exact evalInt_eq64_zero (M := M₀) hp240
    · exact evalInt_eq64_zero (M := M₀) hp248
    · exact evalInt_eq64_zero (M := M₀) hp264
    · exact evalInt_eq8_zero  (M := M₀) hp464
    · exact evalInt_eq8_zero  (M := M₀) hp465
  · exact eval_of_evalInt_pure (M₀ := M₀) (by rfl) hlseNorm_ev
  · apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
    unfold addB64
    have hc32 : evalInt venv M₀ (.const 32) = some 32 := rfl
    rw [evalInt_add64 (bas := .b) hlseNorm_ev hc32]
    congr 1
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; dsimp only [b, h, rowNorm]; push_cast; ring
  · intro rStep _
    cases rStep with
    | zero =>
      simp only [lseEarlyAt, Nat.mul_zero, Nat.add_zero]
      exact eval_of_evalInt_pure (M₀ := M₀) (by rfl) hlseEarly_ev
    | succ r =>
      have hpure : isPureSymTerm (lseEarlyAt (r + 1)) = true := by
        have h1 : isPureSymTerm lseEarlyAddr = true := by rfl
        simp only [lseEarlyAt, addB64, isPureSymTerm, Fn2.isData, Bool.not_false, Bool.and_true, h1]
      apply eval_of_evalInt_pure (M₀ := M₀) hpure
      simp only [lseEarlyAt, addB64]
      have hc : evalInt venv M₀ (.const (((r + 1) * 32 : ℕ) : ℤ)) = some (((r + 1) * 32 : ℕ) : ℤ) := rfl
      rw [evalInt_add64 (bas := .b) hlseEarly_ev hc]
      congr 1
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; dsimp only [b, h, rowEarly]; push_cast; ring
  · intro rStep _ cHalf
    by_cases h0 : (rStep == 0 && !cHalf) = true
    · have hr0 : rStep = 0 := by simp at h0; exact h0.1
      have hc0 : cHalf = false := by simp at h0; exact h0.2
      subst hr0; subst hc0
      simp only [oaccumAddr, beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte,
        Nat.mul_zero, Nat.add_zero, Bool.false_eq_true]
      exact eval_of_evalInt_pure (M₀ := M₀) (by rfl) hoaccumBase_ev
    · have h0f : (rStep == 0 && !cHalf) = false := Bool.eq_false_iff.mpr h0
      have hpure : isPureSymTerm (oaccumAddr rStep cHalf) = true := by
        have h1 : isPureSymTerm oaccumBaseAddr = true := by rfl
        simp only [oaccumAddr, h0f, Bool.false_eq_true, ↓reduceIte, addB64, isPureSymTerm, Fn2.isData,
          Bool.not_false, Bool.and_true, h1]
      apply eval_of_evalInt_pure (M₀ := M₀) hpure
      simp only [oaccumAddr, h0f, Bool.false_eq_true, ↓reduceIte, addB64]
      have hc : evalInt venv M₀ (.const ((rStep * 4096 + if cHalf then 256 else 0 : ℕ) : ℤ)) =
          some ((rStep * 4096 + if cHalf then 256 else 0 : ℕ) : ℤ) := rfl
      rw [evalInt_add64 (bas := .b) hoaccumBase_ev hc]
      congr 1
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; cases cHalf <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> dsimp only [b, h, rowEarly] <;> push_cast <;> ring
  · intro hg
    have hlhs : tRowNorm.eval env = some (rowNorm : ℤ) := eval_of_evalInt_pure (M₀ := M₀) (by rfl) htRowNorm_ev
    have hlt := lt_of_guardNotGe hlhs htRemQ_ev (Nat.cast_nonneg _) (by dsimp only [rowNorm]; omega) (by omega) (by omega) hg
    dsimp only [rowNorm] at hlt ⊢; push_cast; omega
  · intro hg
    have hc8 : evalInt venv M₀ (.const 8) = some 8 := rfl
    have hadd := evalInt_add32 htRowNorm_ev hc8 (by dsimp only [rowNorm]; omega) (by dsimp only [rowNorm]; omega)
    have hlhs : (SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) tRowNorm (.const 8)).eval env = some ((rowNorm : ℤ) + 8) :=
      eval_of_evalInt_pure (M₀ := M₀) (by rfl) hadd
    have hlt := lt_of_guardNotGe hlhs htRemQ_ev (by dsimp only [rowNorm]; omega) (by dsimp only [rowNorm]; omega) (by omega) (by omega) hg
    dsimp only [rowNorm] at hlt ⊢; push_cast; omega
  · intro rStep hrStep hg
    have hlhs := hGuardRow_ev rStep hrStep
    have hlt := lt_of_guardNotGe hlhs htRemQ_ev (Nat.cast_nonneg _) (by dsimp only [rowEarly]; omega) (by omega) (by omega) hg
    dsimp only [rowEarly] at hlt ⊢; push_cast; omega
  · intro rStep hrStep hg
    have hlhs := hGuardRow_ev rStep hrStep
    have hlt := lt_of_guardOrNotGe hLane16_some hlhs htRemQ_ev (Nat.cast_nonneg _) (by dsimp only [rowEarly]; omega) (by omega) (by omega) hg
    dsimp only [rowEarly] at hlt ⊢; push_cast; omega

/-! ## 5. Top-Level Concrete Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

/-- **Main Concrete Theorem** for FA-2 `flash_fwd_splitkv_kernel` (`sm100_52e23ef9e4`). -/
theorem sgrid_frame_and_footprint
    {m n : Nat} {L : Launch 𝕜} {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hcuQ0 : MemRead.load L.param 224 .w64 = some (.int 0))
    (hcuK0 : MemRead.load L.param 232 .w64 = some (.int 0))
    (hlp0  : MemRead.load L.param 240 .w64 = some (.int 0))
    (hsuk0 : MemRead.load L.param 248 .w64 = some (.int 0))
    (hm : m ≤ L.nctaid.x * L.nctaid.y * L.nctaid.z)
    (hn : n = 128)
    (hm8 : M₀.CellsLe8)
    (hnp : ∀ a : Addr,
      ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hpre_all : ∀ sz (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz),
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      SafeSplitKvSplit L sz ∧ ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    (hex : ∃ (sz : Sizes) (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz),
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op) := by
  obtain ⟨out, hfp, hloops_eq, hops_mem⟩ := fpExec_spec
  obtain ⟨sz₀, s₀, i₀, hpre₀⟩ := hex
  obtain ⟨hSafe₀, hvim₀⟩ := hpre_all sz₀ s₀ i₀ hpre₀
  have F₀ := extract_pre_facts hC hcuQ0 hcuK0 hlp0 hsuk0 hpre₀
  have hcta_bounds : ∀ c : Fin m,
      (L.cta c.val).ctaid.x < L.nctaid.x ∧
      (L.cta c.val).ctaid.y < L.nctaid.y ∧
      (L.cta c.val).ctaid.z < L.nctaid.z := by
    intro c
    have hcm : c.val < L.nctaid.x * L.nctaid.y * L.nctaid.z := lt_of_lt_of_le c.isLt hm
    have hxy_pos : 0 < L.nctaid.x * L.nctaid.y := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hcm
    have hx_pos : 0 < L.nctaid.x := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hxy_pos
    have hy_pos : 0 < L.nctaid.y := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hxy_pos
    have hctaid : (L.cta c.val).ctaid = L.nctaid.pos c.val := by
      unfold Launch.cta; simp [hcluster, Dim3.size]
    rw [hctaid]; dsimp only [Dim3.pos]
    refine ⟨Nat.mod_lt _ hx_pos, Nat.mod_lt _ hy_pos, ?_⟩
    exact (Nat.div_lt_iff_lt_mul hxy_pos).mpr (by simpa [Nat.mul_comm] using hcm)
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
            match MemRead.load L.param off w with
            | some (.int z) => if 0 ≤ z ∧ z < 2 ^ w.bits then some z else none
            | _ => none
          | _ => none
        obtain ⟨hcx_lt, hcy_lt, hcz_lt⟩ := hcta_bounds c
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
        have hcy_lt32 : cid.y < 2 ^ 32 := lt_trans hcy_lt (lt_trans hC.2.2.1 (by decide))
        have hcz_lt32 : cid.z < 2 ^ 32 := lt_trans hcz_lt (lt_trans hC.2.2.2.1 (by decide))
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
        have mk_p0 : ∀ nm off ty w,
            binding nm = some (.param (params[0]'(by decide)).name off ty) →
            ty.ptxWidth = some w → (∀ fmt, ty ≠ .float fmt) →
            MemRead.intAt? L.param off w = some 0 →
            env (.param off w) = some 0 := by
          intro nm off ty w hb hw hnf h0
          have hf := cuda_param_facts hC nm off ty w hb hw hnf
          have hp0 : paramInt L off w = 0 := by
            have := hf.2.1; rw [h0] at this; exact Option.some.inj this.symm
          rw [← hp0]; exact mk_p nm off ty w hb hw hnf
        have hp96  := mk_p "params.h" 96 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp120 := mk_p "params.oaccum_ptr" 120 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
        have hp168 := mk_p "params.softmax_lseaccum_ptr" 168 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
        have hp176 := mk_p "params.b" 176 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp180 := mk_p "params.seqlen_q" 180 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp204 := mk_p "params.d_rounded" 204 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp224 := mk_p0 "params.cu_seqlens_q" 224 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h) F₀.hp224_0
        have hp232 := mk_p0 "params.cu_seqlens_k" 232 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h) F₀.hp232_0
        have hp240 := mk_p0 "params.leftpad_k" 240 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h) F₀.hp240_0
        have hp248 := mk_p0 "params.seqused_k" 248 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h) F₀.hp248_0
        have hp264 := mk_p0 "params.knew_ptr" 264 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h) F₀.hp264_0
        have hp464 := mk_p0 "params.unpadded_lse" 464 .bool .w8 rfl rfl (fun _ h => nomatch h) F₀.hp464_0
        have hp465 := mk_p0 "params.seqlenq_ngroups_swapped" 465 .bool .w8 rfl rfl (fun _ h => nomatch h) F₀.hp465_0
        have hev₀ := eval_all_ops (M₀ := M₀) F₀ hSafe₀ cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
          rfl rfl rfl rfl hp96 hp120 hp168 hp176 hp180 hp204
          hp224 hp232 hp240 hp248 hp264 hp464 hp465
        have mk_lse : ∀ (g0 tAddr : SymTerm) (rOff : ℕ),
            (g0.eval env ≠ some 0 → ((cid.x * 64 + rOff : ℕ) : ℤ) < paramInt L 180 .w32) →
            tAddr.eval env = some ((paramInt L 168 .w64 +
              ((((cid.y : ℤ) * (sz₀.B : ℤ) + ((cid.z / (sz₀.Hk * sz₀.G) : ℕ) : ℤ)) * (sz₀.Hk * sz₀.G : ℤ) +
                ((cid.z % (sz₀.Hk * sz₀.G) : ℕ) : ℤ)) * paramInt L 180 .w32 +
                ((cid.x * 64 + rOff : ℕ) : ℤ)) * 4) % 2 ^ 64) →
            ∀ s rest, SymTmaOp.Valid env (L.cta c.val) (AllowedWrite L M₀) (fun _ _ => True)
              (.memStore s (g0 :: rest) tAddr .w32 1) := by
          intro g0 tAddr rOff hg_lt hevA s rest hpc
          have hg0 : g0.eval env ≠ some 0 := hpc g0 (List.Mem.head _)
          have hrow_p180 : ((cid.x * 64 + rOff : ℕ) : ℤ) < paramInt L 180 .w32 := hg_lt hg0
          refine ⟨by decide, _, hevA, fun j hj => ?_⟩
          have hj0 : j = 0 := by omega
          subst hj0
          refine ⟨rfl, fun sz s i hpre => ?_⟩
          obtain ⟨hSafe, hvim⟩ := hpre_all sz s i hpre
          have F := extract_pre_facts hC hcuQ0 hcuK0 hlp0 hsuk0 hpre
          have hev := eval_all_ops (M₀ := M₀) F hSafe cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
            rfl rfl rfl rfl hp96 hp120 hp168 hp176 hp180 hp204
            hp224 hp232 hp240 hp248 hp264 hp464 hp465
          let sp : Fin sz.Nsplit := ⟨cid.y, F.hgy ▸ hcy_lt⟩
          let b : Fin sz.B := ⟨cid.z / (sz.Hk * sz.G), hev.hBidB_lt⟩
          let h : Fin (sz.Hk * sz.G) := ⟨cid.z % (sz.Hk * sz.G), hev.hBidH_lt⟩
          have hrow_lt : cid.x * 64 + rOff < sz.seqlen_q b := by
            have := F.hseq_eq b; omega
          let iIdx : Fin (sz.seqlen_q b) := ⟨cid.x * 64 + rOff, hrow_lt⟩
          have hoc := outputCell_lseaccum (M₀ := M₀) F sp b h iIdx
          have hmem := outputCell_inMem hvim hoc
          have hB_eq : sz₀.B = sz.B := by
            have : (sz₀.B : ℤ) = (sz.B : ℤ) := by rw [← F₀.h_b.1, ← F.h_b.1]
            exact_mod_cast this
          have hH_z : (sz₀.Hk * sz₀.G : ℤ) = (sz.Hk * sz.G : ℤ) := by rw [← F₀.h_h.1, ← F.h_h.1]
          have hH_eq : sz₀.Hk * sz₀.G = sz.Hk * sz.G := by exact_mod_cast hH_z
          have hmod : (paramInt L 168 .w64 +
              ((((cid.y : ℤ) * (sz₀.B : ℤ) + ((cid.z / (sz₀.Hk * sz₀.G) : ℕ) : ℤ)) * (sz₀.Hk * sz₀.G : ℤ) +
                ((cid.z % (sz₀.Hk * sz₀.G) : ℕ) : ℤ)) * paramInt L 180 .w32 +
                ((cid.x * 64 + rOff : ℕ) : ℤ)) * 4) % 2 ^ 64 =
              paramInt L 168 .w64 +
              ((((sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
                (sz.seqlen_q b : ℤ) + (iIdx.val : ℤ)) * 4 := by
            have hsame : paramInt L 168 .w64 +
                ((((cid.y : ℤ) * (sz₀.B : ℤ) + ((cid.z / (sz₀.Hk * sz₀.G) : ℕ) : ℤ)) * (sz₀.Hk * sz₀.G : ℤ) +
                  ((cid.z % (sz₀.Hk * sz₀.G) : ℕ) : ℤ)) * paramInt L 180 .w32 +
                  ((cid.x * 64 + rOff : ℕ) : ℤ)) * 4 =
                paramInt L 168 .w64 +
                ((((sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
                  (sz.seqlen_q b : ℤ) + (iIdx.val : ℤ)) * 4 := by
              rw [hB_eq, hH_eq, hH_z, F.hseq_eq b]
            rw [hsame]
            have hw : Width.w32.bytes = 4 := rfl; rw [hw] at hmem
            exact Int.emod_eq_of_lt hmem.1 (by omega)
          have haddr_eq : ((((paramInt L 168 .w64 +
              ((((cid.y : ℤ) * (sz₀.B : ℤ) + ((cid.z / (sz₀.Hk * sz₀.G) : ℕ) : ℤ)) * (sz₀.Hk * sz₀.G : ℤ) +
                ((cid.z % (sz₀.Hk * sz₀.G) : ℕ) : ℤ)) * paramInt L 180 .w32 +
                ((cid.x * 64 + rOff : ℕ) : ℤ)) * 4) % 2 ^ 64).toNat + 0 * Width.w32.bytes : ℕ) : ℤ) =
              paramInt L 168 .w64 +
              ((((sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
                (sz.seqlen_q b : ℤ) + (iIdx.val : ℤ)) * 4 := by
            rw [Nat.zero_mul, Nat.add_zero, hmod, Int.toNat_of_nonneg hmem.1]
          rwa [haddr_eq]
        refine ⟨env, hok, hev₀.hAssumes, ?_, by rw [hloops_eq]; intro vc hvc; cases hvc⟩
        intro op hop
        rcases hops_mem op hop with
            ⟨s, rest, rfl⟩ | ⟨s, rest, rfl⟩ | ⟨s, rest, rStep, hrStep, rfl⟩ | ⟨s, rest, rStep, cHalf, hrStep, rfl⟩
        · exact mk_lse guardLseNorm0 lseNormAddr ((tid.val / 32) * 16 + (tid.val % 32) / 4)
            hev₀.hGLseNorm0 hev₀.hLseNorm0 s rest
        · exact mk_lse guardLseNorm8 (addB64 lseNormAddr 32) ((tid.val / 32) * 16 + (tid.val % 32) / 4 + 8)
            (fun hg => by simpa [Nat.add_assoc] using hev₀.hGLseNorm8 hg)
            (by simpa [Nat.add_assoc] using hev₀.hLseNorm8) s rest
        · exact mk_lse (guardLseEarly rStep) (lseEarlyAt rStep) (tid.val / 16 + 8 * rStep)
            (hev₀.hGLseEarly rStep hrStep) (hev₀.hLseEarly rStep hrStep) s rest
        · intro hpc
          have hg0 : (guardOaccum rStep).eval env ≠ some 0 := hpc (guardOaccum rStep) (List.Mem.head _)
          have hrow_p180 : ((cid.x * 64 + (tid.val / 16 + 8 * rStep) : ℕ) : ℤ) < paramInt L 180 .w32 :=
            hev₀.hGOaccum rStep hrStep hg0
          refine ⟨by decide, _, hev₀.hOaccum rStep hrStep cHalf, fun j hj => ?_⟩
          refine ⟨rfl, fun sz s i hpre => ?_⟩
          obtain ⟨hSafe, hvim⟩ := hpre_all sz s i hpre
          have F := extract_pre_facts hC hcuQ0 hcuK0 hlp0 hsuk0 hpre
          have hev := eval_all_ops (M₀ := M₀) F hSafe cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
            rfl rfl rfl rfl hp96 hp120 hp168 hp176 hp180 hp204
            hp224 hp232 hp240 hp248 hp264 hp464 hp465
          let sp : Fin sz.Nsplit := ⟨cid.y, F.hgy ▸ hcy_lt⟩
          let b : Fin sz.B := ⟨cid.z / (sz.Hk * sz.G), hev.hBidB_lt⟩
          let h : Fin (sz.Hk * sz.G) := ⟨cid.z % (sz.Hk * sz.G), hev.hBidH_lt⟩
          have hrow_lt : cid.x * 64 + (tid.val / 16 + 8 * rStep) < sz.seqlen_q b := by
            have := F.hseq_eq b; omega
          let iIdx : Fin (sz.seqlen_q b) := ⟨cid.x * 64 + (tid.val / 16 + 8 * rStep), hrow_lt⟩
          let d0 : Fin sz.D := ⟨(tid.val % 16) * 4 + (if cHalf then 64 else 0),
            by rw [F.h_d]; cases cHalf <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
          let dJ : Fin sz.D := ⟨(tid.val % 16) * 4 + (if cHalf then 64 else 0) + j,
            by rw [F.h_d]; cases cHalf <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
          have hoc0 := outputCell_oaccum (M₀ := M₀) F sp b h iIdx d0
          have hocJ := outputCell_oaccum (M₀ := M₀) F sp b h iIdx dJ
          have hmem0 := outputCell_inMem hvim hoc0
          have hB_eq : sz₀.B = sz.B := by
            have : (sz₀.B : ℤ) = (sz.B : ℤ) := by rw [← F₀.h_b.1, ← F.h_b.1]
            exact_mod_cast this
          have hH_z : (sz₀.Hk * sz₀.G : ℤ) = (sz.Hk * sz.G : ℤ) := by rw [← F₀.h_h.1, ← F.h_h.1]
          have hH_eq : sz₀.Hk * sz₀.G = sz.Hk * sz.G := by exact_mod_cast hH_z
          have hmod : (paramInt L 120 .w64 +
              (((((cid.y : ℤ) * (sz₀.B : ℤ) + ((cid.z / (sz₀.Hk * sz₀.G) : ℕ) : ℤ)) * (sz₀.Hk * sz₀.G : ℤ) +
                ((cid.z % (sz₀.Hk * sz₀.G) : ℕ) : ℤ)) * paramInt L 180 .w32 +
                ((cid.x * 64 + (tid.val / 16 + 8 * rStep) : ℕ) : ℤ)) * 128 +
                (((tid.val % 16) * 4 + (if cHalf then 64 else 0) : ℕ) : ℤ)) * 4) % 2 ^ 64 =
              paramInt L 120 .w64 +
              (((((sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
                (sz.seqlen_q b : ℤ) + (iIdx.val : ℤ)) * 128 + (d0.val : ℤ)) * 4 := by
            have hsame : paramInt L 120 .w64 +
                (((((cid.y : ℤ) * (sz₀.B : ℤ) + ((cid.z / (sz₀.Hk * sz₀.G) : ℕ) : ℤ)) * (sz₀.Hk * sz₀.G : ℤ) +
                  ((cid.z % (sz₀.Hk * sz₀.G) : ℕ) : ℤ)) * paramInt L 180 .w32 +
                  ((cid.x * 64 + (tid.val / 16 + 8 * rStep) : ℕ) : ℤ)) * 128 +
                  (((tid.val % 16) * 4 + (if cHalf then 64 else 0) : ℕ) : ℤ)) * 4 =
                paramInt L 120 .w64 +
                (((((sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
                  (sz.seqlen_q b : ℤ) + (iIdx.val : ℤ)) * 128 + (d0.val : ℤ)) * 4 := by
              rw [hB_eq, hH_eq, hH_z, F.hseq_eq b]
            rw [hsame]
            have hw : Width.w32.bytes = 4 := rfl; rw [hw] at hmem0
            exact Int.emod_eq_of_lt hmem0.1 (by omega)
          have haddr_eq : ((((paramInt L 120 .w64 +
              (((((cid.y : ℤ) * (sz₀.B : ℤ) + ((cid.z / (sz₀.Hk * sz₀.G) : ℕ) : ℤ)) * (sz₀.Hk * sz₀.G : ℤ) +
                ((cid.z % (sz₀.Hk * sz₀.G) : ℕ) : ℤ)) * paramInt L 180 .w32 +
                ((cid.x * 64 + (tid.val / 16 + 8 * rStep) : ℕ) : ℤ)) * 128 +
                (((tid.val % 16) * 4 + (if cHalf then 64 else 0) : ℕ) : ℤ)) * 4) % 2 ^ 64).toNat +
              j * Width.w32.bytes : ℕ) : ℤ) =
              paramInt L 120 .w64 +
              (((((sp.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
                (sz.seqlen_q b : ℤ) + (iIdx.val : ℤ)) * 128 + (dJ.val : ℤ)) * 4 := by
            have hw32 : Width.w32.bytes = 4 := rfl
            rw [hw32, Nat.cast_add, hmod, Int.toNat_of_nonneg hmem0.1]
            dsimp only [d0, dJ]; push_cast; ring
          rwa [haddr_eq])
      hm8
      ⟨2 ^ 64 + 16,
        fun b w haw => by
          rcases haw with ⟨rfl, hcell⟩
          have hm := outputCell_inMem hvim₀ (hcell sz₀ s₀ i₀ hpre₀)
          have hw : Width.w32.bytes = 4 := rfl; rw [hw] at hm
          have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
          left; exact Nat.le_trans hm2 (Nat.le_add_right _ _),
        fun b w d haw _ _ _ => by
          rcases haw with ⟨rfl, hcell⟩
          have hm := outputCell_inMem hvim₀ (hcell sz₀ s₀ i₀ hpre₀)
          have hw : Width.w32.bytes = 4 := rfl; rw [hw] at hm
          have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
          exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hm2 (Nat.lt_add_of_pos_right (by decide)))⟩
      hsteps
  refine ⟨?_, hmain.2⟩
  intro a ha
  have hfar : ∀ b w, AllowedWrite L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
    intro b w haw
    rcases haw with ⟨rfl, hcell⟩
    have hw32 : Width.w32.bytes = 4 := rfl
    rw [hw32]
    have hdisj := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (Or.inl (hcell sz₀ s₀ i₀ hpre₀))
    rw [hw32] at hdisj
    rcases hdisj with h1 | h2
    · right; exact_mod_cast h1
    · left; exact_mod_cast h2
  exact hmain.1 a hfar (hnp a)

#print axioms sgrid_frame_and_footprint

end ConcreteProof

end FA_2.flash_fwd_splitkv_kernel.sm100_52e23ef9e4.Concrete
