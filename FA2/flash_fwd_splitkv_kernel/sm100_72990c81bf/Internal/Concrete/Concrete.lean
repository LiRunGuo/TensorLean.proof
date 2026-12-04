import Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_split_hdim128_bf16_sm80.sm100.flash_fwd_split_hdim128_bf16_sm80
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.FootprintCertT
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for FA-2 `flash_fwd_splitkv_kernel` (`sm100_72990c81bf`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled `sm100` PTX
of `flash::flash_fwd_splitkv_kernel<kHeadDim=128, kBlockM=64, kBlockN=128, bf16, kNWarps=4,
Is_causal=false, Is_local=false, Has_alibi=false, Is_even_MN=false, Is_even_K=true,
Is_softcap=false, Split=false, Append_KV=false>` directly to:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)`
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`

for fixed-length launches (`cu_seqlens_q = cu_seqlens_k = leftpad_k = seqused_k = 0`, arbitrary
`seqlen_q` including non-multiples of 64 via per-store row bounds in `pc`) on the faithful domain
`SafeSplitKv L sz` avoiding upstream Issue #3162 (`B * H * seqlen_q < 2^31`).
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
open _ZN5flash24flash_fwd_splitkv_kernelI23Flash_fwd_kernel_traitsILi128ELi64ELi128ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi4ES3_EELb0ELb0ELb0ELb0ELb1ELb0ELb0ELb0EEEvNS_16Flash_fwd_paramsE
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template
  (flash_fwd_splitkv_kernel_spec)

namespace FA_2.flash_fwd_splitkv_kernel.sm100_72990c81bf.Concrete

/-! ## 1. Compiled PTX & Kernel-Checked `fpExecStmtT` (All 22 Global Stores with Row Guards) -/

def ptx : String :=
  include_str "../../kernel.ptx"

def body : Stmt :=
  stmt_of% ptx "_ZN5flash24flash_fwd_splitkv_kernelI23Flash_fwd_kernel_traitsILi128ELi64ELi128ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi4ES3_EELb0ELb0ELb0ELb0ELb1ELb0ELb0ELb0EEEvNS_16Flash_fwd_paramsE"

private def tEq64 (off : Nat) : SymTerm :=
  .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param off .w64)) (.const 0)

private def tEq8 (off : Nat) : SymTerm :=
  .app2 (.setp .eq ⟨.s, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param off .w8))) (.const 0)

private def fixedAssumes : List (SymTerm × Bool) := [
  (tEq64 224, true), (tEq64 232, true), (tEq64 240, true),
  (tEq64 248, true), (tEq64 264, true),
  (tEq8 464, true), (tEq8 465, true)
]

-- Shared thread/CTA subterms (sm100, Is_even_MN = false)
private def tCx64 : SymTerm :=
  .app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 6)

private def tBH : SymTerm :=
  .app3 (.madLo ⟨.s, .w32⟩) (.var (.param 96 .w32)) (.var (.sreg .ctaidY)) (.var (.sreg .ctaidZ))

private def tSeqQ : SymTerm :=
  .app3 .selp
    (.app2 (.setp .ne ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0))
    .unknown
    (.var (.param 180 .w32))

private def tRemQ : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) tSeqQ tCx64

private def tRowNorm : SymTerm :=
  .app2 (.ibin .or ⟨.b, .w32⟩)
    (.app2 (.ibin .and ⟨.b, .w32⟩)
      (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 1))
      (.const 48))
    (.app2 (.ibin .and ⟨.b, .w32⟩)
      (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 2))
      (.const 7))

private def tLseSelp : SymTerm :=
  .app3 .selp
    (.app2 (.setp .ne ⟨.s, .w16⟩)
      (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 464 .w8)))
      (.const 0))
    (.app3 (.madLo ⟨.s, .w32⟩) (.var (.param 212 .w32)) (.var (.sreg .ctaidZ))
      (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 180 .w32)) (.var (.sreg .ctaidY))))
    (.app2 (.ibin .mulLo ⟨.s, .w32⟩) tBH (.var (.param 180 .w32)))

private def lseNormAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 160 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app1 (.cvt false .w32 false .w64 .w64) tRowNorm)
        (.app1 (.cvt true .w32 true .w64 .w64)
          (.app2 (.ibin .add ⟨.s, .w32⟩) tLseSelp tCx64)))
      (.const 2))

private def tRowEarly : SymTerm :=
  .app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 3)

private def tRowEarlyCvt : SymTerm :=
  .app1 (.cvt false .w64 false .w32 .w32) (.app1 (.cvt false .w32 false .w64 .w64) tRowEarly)

private def tCol0 : SymTerm :=
  .app2 (.ibin .and ⟨.b, .w32⟩)
    (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 3))
    (.const 56)

private def lseEarlyAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 160 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app1 (.cvt false .w32 false .w64 .w64) tRowEarly)
        (.app1 (.cvt true .w32 true .w64 .w64)
          (.app3 (.madLo ⟨.s, .w32⟩) tBH (.var (.param 180 .w32)) tCx64)))
      (.const 2))

private def oElemPrefix : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 136 .w64))
          (.app1 (.cvt false .w32 false .w64 .w64) tCx64))
        (.app1 (.cvt false .w32 false .w64 .w64) tCol0))
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 128 .w64))
        (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidY)))))
    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 144 .w64))
      (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidZ))))

private def oElemIdx : Nat → SymTerm
  | 0 =>
    .app2 (.ibin .add ⟨.s, .w64⟩) oElemPrefix
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 136 .w64))
        (.app1 (.cvt false .w32 false .w64 .w64) tRowEarly))
  | n + 1 =>
    .app2 (.ibin .add ⟨.s, .w64⟩) oElemPrefix
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app1 (.cvt false .w32 false .w64 .w64) tRowEarly)
          (.const ((16 * (n + 1) : ℕ) : ℤ)))
        (.var (.param 136 .w64)))

private def oBaseAddr (rStep : Nat) : SymTerm :=
  let e := oElemIdx rStep
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 112 .w64))
    (.app2 (.ibin .add ⟨.s, .w64⟩) e e)

private def oAddr (rStep : Nat) (colHalf : Bool) : SymTerm :=
  if colHalf then .app2 (.ibin .add ⟨.b, .w64⟩) (oBaseAddr rStep) (.const 128)
  else oBaseAddr rStep

private def addB64 (a : SymTerm) (c : ℤ) : SymTerm :=
  .app2 (.ibin .add ⟨.b, .w64⟩) a (.const c)

-- Row-bound guards at `pc[0]`
private def guardNotGe (lhs : SymTerm) : SymTerm :=
  .app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) lhs tRemQ)

private def guardLseNorm0 : SymTerm := guardNotGe tRowNorm
private def guardLseNorm8 : SymTerm := guardNotGe (.app2 (.ibin .add ⟨.s, .w32⟩) tRowNorm (.const 8))

private def guardO : Nat → SymTerm
  | 0 => guardNotGe tRowEarly
  | n + 1 => guardNotGe (.app2 (.ibin .add ⟨.s, .w32⟩) tRowEarlyCvt (.const ((16 * (n + 1) : ℕ) : ℤ)))

private def tLane8Ne0 : SymTerm :=
  .app2 (.setp .ne ⟨.s, .w32⟩)
    (.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 7))
    (.const 0)

private def guardLseEarly : Nat → SymTerm
  | 0 => .app1 .pnot (.app2 (.pbin .or) tLane8Ne0 (.app2 (.setp .ge ⟨.s, .w32⟩) tRowEarlyCvt tRemQ))
  | n + 1 => .app1 .pnot (.app2 (.pbin .or) tLane8Ne0
      (.app2 (.setp .ge ⟨.s, .w32⟩)
        (.app2 (.ibin .add ⟨.s, .w32⟩) tRowEarlyCvt (.const ((16 * (n + 1) : ℕ) : ℤ))) tRemQ))

private def expectedO (g0 a : SymTerm) : Bool :=
  (symTermEq g0 (guardO 0) && (symTermEq a (oAddr 0 false) || symTermEq a (oAddr 0 true))) ||
  (symTermEq g0 (guardO 1) && (symTermEq a (oAddr 1 false) || symTermEq a (oAddr 1 true))) ||
  (symTermEq g0 (guardO 2) && (symTermEq a (oAddr 2 false) || symTermEq a (oAddr 2 true))) ||
  (symTermEq g0 (guardO 3) && (symTermEq a (oAddr 3 false) || symTermEq a (oAddr 3 true)))

private def expectedOp (op : SymTmaOp) : Bool :=
  match op with
  | .memStore _ (g0 :: _) a .w32 1 =>
    (symTermEq g0 guardLseNorm0 && symTermEq a lseNormAddr) ||
    (symTermEq g0 guardLseNorm8 && symTermEq a (addB64 lseNormAddr 32)) ||
    (symTermEq g0 (guardLseEarly 0) && symTermEq a lseEarlyAddr) ||
    (symTermEq g0 (guardLseEarly 1) && symTermEq a (addB64 lseEarlyAddr 64)) ||
    (symTermEq g0 (guardLseEarly 2) && symTermEq a (addB64 lseEarlyAddr 128)) ||
    (symTermEq g0 (guardLseEarly 3) && symTermEq a (addB64 lseEarlyAddr 192))
  | .memStore _ (g0 :: _) a .w64 2 => expectedO g0 a
  | _ => false

private def checkFp : Bool :=
  match fpExecStmtT (stmtAsyncDsts body) [] fixedAssumes .empty [] body with
  | some out => out.loops.isEmpty && out.ops.all expectedOp
  | none => false

set_option maxHeartbeats 16000000 in
private theorem checkFp_eq : checkFp = true := by rfl

private theorem expectedO_spec {g0 a : SymTerm} (h : expectedO g0 a = true) :
    ∃ rStep cHalf, rStep < 4 ∧ g0 = guardO rStep ∧ a = oAddr rStep cHalf := by
  dsimp only [expectedO] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, symTermEq_iff] at h
  rcases h with (((⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) | ⟨rfl, rfl | rfl⟩) | ⟨rfl, rfl | rfl⟩)
  · exact ⟨0, false, by decide, rfl, rfl⟩
  · exact ⟨0, true,  by decide, rfl, rfl⟩
  · exact ⟨1, false, by decide, rfl, rfl⟩
  · exact ⟨1, true,  by decide, rfl, rfl⟩
  · exact ⟨2, false, by decide, rfl, rfl⟩
  · exact ⟨2, true,  by decide, rfl, rfl⟩
  · exact ⟨3, false, by decide, rfl, rfl⟩
  · exact ⟨3, true,  by decide, rfl, rfl⟩

private theorem fpExec_spec :
    ∃ out, fpExecStmtT (stmtAsyncDsts body) [] fixedAssumes .empty [] body = some out ∧
      out.loops = [] ∧
      ∀ op ∈ out.ops,
        (∃ s rest, op = .memStore s (guardLseNorm0 :: rest) lseNormAddr .w32 1) ∨
        (∃ s rest, op = .memStore s (guardLseNorm8 :: rest) (addB64 lseNormAddr 32) .w32 1) ∨
        (∃ s rest, op = .memStore s (guardLseEarly 0 :: rest) lseEarlyAddr .w32 1) ∨
        (∃ s rest, op = .memStore s (guardLseEarly 1 :: rest) (addB64 lseEarlyAddr 64) .w32 1) ∨
        (∃ s rest, op = .memStore s (guardLseEarly 2 :: rest) (addB64 lseEarlyAddr 128) .w32 1) ∨
        (∃ s rest, op = .memStore s (guardLseEarly 3 :: rest) (addB64 lseEarlyAddr 192) .w32 1) ∨
        (∃ s rest rStep cHalf, rStep < 4 ∧ op = .memStore s (guardO rStep :: rest) (oAddr rStep cHalf) .w64 2) := by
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
            cases cnt with
            | zero => cases h1
            | succ c1 =>
              cases c1 with
              | succ _ => cases h1
              | zero =>
                dsimp only [expectedOp] at h1
                simp only [Bool.or_eq_true, Bool.and_eq_true, symTermEq_iff] at h1
                rcases h1 with (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
                · exact Or.inl ⟨s, rest, rfl⟩
                · exact Or.inr (Or.inl ⟨s, rest, rfl⟩)
                · exact Or.inr (Or.inr (Or.inl ⟨s, rest, rfl⟩))
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rest, rfl⟩)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rest, rfl⟩))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rest, rfl⟩)))))
          | w64 =>
            cases cnt with
            | zero => cases h1
            | succ c1 =>
              cases c1 with
              | zero => cases h1
              | succ c2 =>
                cases c2 with
                | succ _ => cases h1
                | zero =>
                  dsimp only [expectedOp] at h1
                  obtain ⟨rStep, cHalf, hr, rfl, rfl⟩ := expectedO_spec h1
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, rest, rStep, cHalf, hr, rfl⟩)))))
          | _ => cases h1

/-! ## 2. Pure `SymTerm` Evaluation, Row-Guard Extraction & Modular Helpers -/

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Faithful safe domain avoiding upstream Issue #3162 (`B * H * seqlen_q < 2^31`). -/
def SafeSplitKv (L : Launch 𝕜) (sz : Sizes) : Prop :=
  (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) * paramInt L 180 .w32 < 2 ^ 31

/-- Allowed global writes: either a `.w32` `softmax_lse` output cell, or a `.w64` aligned pack of
4 consecutive `.w16` (`bf16`) `o` output cells. -/
def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (a : Addr) (w : Width) : Prop :=
  (w = .w32 ∧ ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (a : ℤ) .w32) ∨
  (w = .w64 ∧ ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ∀ k < 4, OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ((a + 2 * k : ℕ) : ℤ) .w16)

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

private theorem evalInt_cvt_u64_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) :
    evalInt env M (.app1 (.cvt false .w64 false .w32 .w32) a) = some x := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    Option.map_some, Option.some.injEq]
  have hx64 : x % 2 ^ Width.w64.bits = x := Int.emod_eq_of_lt hx0 (by simp only [Width.bits]; omega)
  simp only [hx64, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, and_false]
  rw [Int.emod_emod]
  exact Int.emod_eq_of_lt hx0 (by simp only [Width.bits]; omega)

private theorem evalInt_selp_false {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c t f : SymTerm} {z : ℤ}
    (hc : evalInt env M c = some 0) (hf : evalInt env M f = some z) :
    evalInt env M (.app3 .selp c t f) = some z := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt hc, evalVal_of_evalInt hf,
    Option.bind_some, Val.int.injEq, zero_ne_one, ↓reduceIte]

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

private theorem evalInt_mulLo64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a1 a2 : SymTerm} {x y : ℤ}
    (h1 : evalInt env M a1 = some x) (h2 : evalInt env M a2 = some y) :
    evalInt env M (.app2 (.ibin .mulLo ⟨.s, .w64⟩) a1 a2) = some ((x * y) % 2 ^ 64) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt h1, evalVal_of_evalInt h2,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.mul_emod, toSigned_w64_mod, toSigned_w64_mod, ← Int.mul_emod]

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

private theorem evalInt_ne8_zero {env : Var → Option ℤ} {M : Mem 𝕜} {off : Nat}
    (h : env (.param off .w8) = some 0) :
    evalInt (fun v => (env v).map Val.int) M
      (.app2 (.setp .ne ⟨.s, .w16⟩)
        (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param off .w8))) (.const 0)) = some 0 := by
  dsimp only [evalInt, SymTerm.evalVal]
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
    (hlane : ∃ z, tLane8Ne0.eval env = some z)
    (hlhs : lhs.eval env = some x) (hrem : tRemQ.eval env = some rem)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hr0 : 0 ≤ rem) (hr1 : rem < 2 ^ 31)
    (hg : (SymTerm.app1 .pnot (.app2 (.pbin .or) tLane8Ne0 (.app2 (.setp .ge ⟨.s, .w32⟩) lhs tRemQ))).eval env ≠ some 0) :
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

private theorem signedBits64_diff (x : ℤ) :
    ∃ k : ℤ, x - signedBits .w64 x = k * 2 ^ 64 := by
  dsimp [signedBits, Width.bits]; split_ifs
  · exact ⟨0, by omega⟩
  · exact ⟨1, by omega⟩

private theorem mod64_o_base2 (p112 p128 p136 p144 cx64 col0 cy cz row : ℤ) :
    let X := ((((p136 * cx64 % 2 ^ 64 + col0) % 2 ^ 64 + p128 * cy % 2 ^ 64) % 2 ^ 64 +
        p144 * cz % 2 ^ 64) % 2 ^ 64 + p136 * row % 2 ^ 64) % 2 ^ 64
    (p112 + (X + X) % 2 ^ 64) % 2 ^ 64 =
      (p112 + (cy * signedBits .w64 p128 + (cx64 + row) * signedBits .w64 p136 +
        cz * signedBits .w64 p144 + col0) * 2) % 2 ^ 64 := by
  intro X
  obtain ⟨k1, hk1⟩ := signedBits64_diff p128
  obtain ⟨k2, hk2⟩ := signedBits64_diff p136
  obtain ⟨k3, hk3⟩ := signedBits64_diff p144
  have hred : (p112 + (X + X) % 2 ^ 64) % 2 ^ 64 =
      (p112 + (p136 * cx64 + col0 + p128 * cy + p144 * cz + p136 * row) * 2) % 2 ^ 64 := by
    dsimp only [X]
    simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
    congr 1; congr 1; ring
  rw [hred, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have hdiff :
      p112 + (p136 * cx64 + col0 + p128 * cy + p144 * cz + p136 * row) * 2 -
        (p112 + (cy * signedBits .w64 p128 + (cx64 + row) * signedBits .w64 p136 +
          cz * signedBits .w64 p144 + col0) * 2) =
      (2 * cy * k1 + 2 * (cx64 + row) * k2 + 2 * cz * k3) * 2 ^ 64 := by
    linear_combination (2 * cy) * hk1 + (2 * (cx64 + row)) * hk2 + (2 * cz) * hk3
  rw [hdiff]; exact Int.mul_emod_left _ _

private theorem mod64_o_base2_comm (p112 p128 p136 p144 cx64 col0 cy cz row : ℤ) :
    let X := ((((p136 * cx64 % 2 ^ 64 + col0) % 2 ^ 64 + p128 * cy % 2 ^ 64) % 2 ^ 64 +
        p144 * cz % 2 ^ 64) % 2 ^ 64 + (row % 2 ^ 64) * p136 % 2 ^ 64) % 2 ^ 64
    (p112 + (X + X) % 2 ^ 64) % 2 ^ 64 =
      (p112 + (cy * signedBits .w64 p128 + (cx64 + row) * signedBits .w64 p136 +
        cz * signedBits .w64 p144 + col0) * 2) % 2 ^ 64 := by
  intro X
  have hmul : (row % 2 ^ 64) * p136 % 2 ^ 64 = p136 * row % 2 ^ 64 := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.mul_comm]
  dsimp only [X]; rw [hmul]
  exact mod64_o_base2 p112 p128 p136 p144 cx64 col0 cy cz row

private theorem mod64_o_col64 (p112 p128 p136 p144 b i h d : ℤ) :
    ((p112 + (b * signedBits .w64 p128 + i * signedBits .w64 p136 +
        h * signedBits .w64 p144 + d) * 2) % 2 ^ 64 + 128) % 2 ^ 64 =
      (p112 + (b * signedBits .w64 p128 + i * signedBits .w64 p136 +
        h * signedBits .w64 p144 + (d + 64)) * 2) % 2 ^ 64 := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  congr 1; ring

/-! ## 3. Precondition Extraction & `OutputCell` Lemmas -/

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  h_appends : sz.appends = false
  h_withSplits : decide (1 < sz.Nsplit) = false
  h_nsplit  : sz.Nsplit = 1
  h_d       : sz.D = 128
  h_h       : paramInt L 96 .w32 = (sz.Hk * sz.G : ℤ) ∧ (sz.Hk * sz.G : ℤ) < 2 ^ 31
  h_b_31    : (sz.B : ℤ) < 2 ^ 31
  hgx       : (L.nctaid.x : ℤ) = (signedBits .w32 (paramInt L 180 .w32) + 64 - 1).tdiv 64
  hgy       : L.nctaid.y = sz.B
  hgz       : L.nctaid.z = sz.Hk * sz.G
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
  hp112_i   : MemRead.intAt? L.param 112 .w64 = some (paramInt L 112 .w64)
  hp128_i   : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64)
  hp136_i   : MemRead.intAt? L.param 136 .w64 = some (paramInt L 136 .w64)
  hp144_i   : MemRead.intAt? L.param 144 .w64 = some (paramInt L 144 .w64)
  hp160_i   : MemRead.intAt? L.param 160 .w64 = some (paramInt L 160 .w64)
  hp180_i   : MemRead.intAt? L.param 180 .w32 = some (paramInt L 180 .w32)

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
  have p112 := cuda_param_facts hC "params.o_ptr" 112 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
  have p128 := cuda_param_facts hC "params.o_batch_stride" 128 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have p136 := cuda_param_facts hC "params.o_row_stride" 136 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have p144 := cuda_param_facts hC "params.o_head_stride" 144 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have p160 := cuda_param_facts hC "params.softmax_lse_ptr" 160 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
  have p180 := cuda_param_facts hC "params.seqlen_q" 180 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p184 := cuda_param_facts hC "params.seqlen_k" 184 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p188 := cuda_param_facts hC "params.seqlen_knew" 188 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p264 := cuda_param_facts hC "params.knew_ptr" 264 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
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
  have hSplit_pre : decide (1 < sz.Nsplit) = false := by
    cases hs : decide (1 < sz.Nsplit)
    · rfl
    · rw [hApp_pre, hs] at hpre; dsimp only at hpre
      rcases hpre with ⟨_, hLow⟩
      have h79 := hLow _ (List.mem_of_getElem? (i := 79) rfl)
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at h79
  rw [hApp_pre, hSplit_pre] at hpre; dsimp only at hpre
  rcases hpre with ⟨_, hLow⟩
  have c1  := hLow _ (List.mem_of_getElem? (i := 1)  rfl)
  have c17 := hLow _ (List.mem_of_getElem? (i := 17) rfl)
  have c18 := hLow _ (List.mem_of_getElem? (i := 18) rfl)
  have c21 := hLow _ (List.mem_of_getElem? (i := 21) rfl)
  have c35 := hLow _ (List.mem_of_getElem? (i := 35) rfl)
  have c37 := hLow _ (List.mem_of_getElem? (i := 37) rfl)
  have c43 := hLow _ (List.mem_of_getElem? (i := 43) rfl)
  have c46 := hLow _ (List.mem_of_getElem? (i := 46) rfl)
  have c56 := hLow _ (List.mem_of_getElem? (i := 56) rfl)
  have c77 := hLow _ (List.mem_of_getElem? (i := 77) rfl)
  clear hLow
  have h176_some : ∃ z, MemRead.intAt? L.param 176 .w32 = some z := by
    rcases h : MemRead.intAt? L.param 176 .w32 with _ | z
    · exfalso; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h] at c17
    · exact ⟨z, rfl⟩
  obtain ⟨z176, h176⟩ := h176_some
  have h192_some : ∃ z, MemRead.intAt? L.param 192 .w32 = some z := by
    rcases h : MemRead.intAt? L.param 192 .w32 with _ | z
    · exfalso; lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h] at c21
    · exact ⟨z, rfl⟩
  obtain ⟨z192, h192⟩ := h192_some
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    h176, p96.2.1, h192, p184.2.1, p180.2.1, p188.2.1, p264.2.1]
    at c17 c18 c21 c35 c37 c56 c77
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    h224_0, h232_0, h240_0, h248_0, p184.2.1, p180.2.1, p464.2.1, p465.2.1]
    at c43 c46
  have c18' : signedBits .w32 (paramInt L 96 .w32) = (sz.Hk * sz.G : ℤ) := by push_cast at c18 ⊢; exact c18
  obtain ⟨h_h_31, h_h_eq⟩ := signedBits_eq_of_nonneg p96.2.2.1 p96.2.2.2 (by positivity) c18'
  simp only [Width.bits, Nat.reduceSub] at h_h_31
  rw [h_h_eq] at h_h_31
  have h464_0 : paramInt L 464 .w8 = 0 := by
    by_contra hne
    simp only [hne, ↓reduceIte, ne_eq, not_true_eq_false, false_and] at c43
  have h465_0 : paramInt L 465 .w8 = 0 := by
    by_contra hne
    simp only [hne, ↓reduceIte, h464_0, zero_ne_one, false_and, not_false_eq_true] at c46
    simp at c46
  rw [c17, c18] at c77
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
    h_nsplit  := by omega
    h_d       := by omega
    h_h       := ⟨h_h_eq, h_h_31⟩
    h_b_31    := by have := hC.2.2.1; omega
    hgx       := by omega
    hgy       := by omega
    hgz       := by omega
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
    hp112_i   := p112.2.1
    hp128_i   := p128.2.1
    hp136_i   := p136.2.1
    hp144_i   := p144.2.1
    hp160_i   := p160.2.1
    hp180_i   := p180.2.1
  }

private theorem outputCell_o {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (b : Fin sz.B) (h : Fin (sz.Hk * sz.G)) (i : Fin (sz.seqlen_q b)) (d : Fin sz.D) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 112 .w64 +
        ((b.val : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
         (i.val : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
         (h.val : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
         (d.val : ℤ)) * 2) .w16 := by
  unfold OutputCell
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_kernel_spec]
  rw [F.h_appends, F.h_withSplits]; dsimp only
  refine ⟨_, rfl, _, List.Mem.head _, _, rfl, ⟨⟨0, by have := F.h_nsplit; omega⟩, b, h, i, d, ()⟩, .float .bf16, ?_, rfl⟩
  dsimp only [Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
  have hbase : eval binding params L M₀
      ((Layout.Expr.var "Split").ite (Layout.Expr.var "params.oaccum_ptr") (Layout.Expr.var "params.o_ptr")) =
      some (.pointer (paramInt L 112 .w64) (.float .bf16)) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, F.hp112_i]
  have hoff : eval binding params L M₀
      ((Layout.Expr.var "Split").ite
        ((((((0 : ℕ) : Layout.Expr) * Layout.Expr.var "params.b" + (b.val : Layout.Expr)) *
            Layout.Expr.var "params.h" + (h.val : Layout.Expr)) *
            Layout.Expr.var "params.seqlen_q" + (i.val : Layout.Expr)) *
            Layout.Expr.var "params.d_rounded" + (d.val : Layout.Expr))
        ((Layout.Expr.var "params.cu_seqlens_q").ite
            ((Layout.Expr.var "params.cu_seqlens_q").get (b.val : Layout.Expr) * Layout.Expr.var "params.o_row_stride")
            ((b.val : Layout.Expr) * Layout.Expr.var "params.o_batch_stride") +
          (i.val : Layout.Expr) * Layout.Expr.var "params.o_row_stride" +
          (h.val : Layout.Expr) * Layout.Expr.var "params.o_head_stride" +
          (d.val : Layout.Expr))) =
      some (.int ((b.val : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
        (i.val : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
        (h.val : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (d.val : ℤ))) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      F.hp224_0, F.hp128_i, F.hp136_i, F.hp144_i]
  exact eval_add_ptr_int hbase hoff rfl

private theorem outputCell_lse {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (b : Fin sz.B) (h : Fin (sz.Hk * sz.G)) (i : Fin (sz.seqlen_q b)) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 160 .w64 +
        (((b.val : ℤ) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) * (sz.seqlen_q b : ℤ) +
         (i.val : ℤ)) * 4) .w32 := by
  unfold OutputCell
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_kernel_spec]
  rw [F.h_appends, F.h_withSplits]; dsimp only
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.head _), _, rfl, ⟨b, h, i, ()⟩, .float .fp32, ?_, rfl⟩
  dsimp only [Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
  have hsb96 : signedBits .w32 (paramInt L 96 .w32) = (sz.Hk * sz.G : ℤ) := by
    have hHlt := F.h_h.2
    rw [F.h_h.1]; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hsb180 : signedBits .w32 (paramInt L 180 .w32) = (sz.seqlen_q b : ℤ) := by
    have hB : 0 < sz.B := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
    have hbnd := F.hp180_bnd hB
    rw [F.hseq_eq b]; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hbase : eval binding params L M₀
      (Layout.Expr.var "params.softmax_lse_ptr") =
      some (.pointer (paramInt L 160 .w64) (.float .fp32)) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, F.hp160_i]
  have hoff : eval binding params L M₀
      ((Layout.Expr.var "params.seqlenq_ngroups_swapped").ite
        (((h.val : Layout.Expr) * Layout.Expr.var "params.seqlen_q" + (i.val : Layout.Expr)) *
          Layout.Expr.var "params.b" + (b.val : Layout.Expr))
        ((Layout.Expr.var "params.unpadded_lse").ite
          ((h.val : Layout.Expr) * Layout.Expr.var "params.total_q" + (i.val : Layout.Expr) +
            (Layout.Expr.var "params.cu_seqlens_q").ite
              ((Layout.Expr.var "params.cu_seqlens_q").get (b.val : Layout.Expr))
              ((b.val : Layout.Expr) * Layout.Expr.var "params.seqlen_q"))
          (((b.val : Layout.Expr) * Layout.Expr.var "params.h" + (h.val : Layout.Expr)) *
            Layout.Expr.var "params.seqlen_q" + (i.val : Layout.Expr)))) =
      some (.int (((b.val : ℤ) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) * (sz.seqlen_q b : ℤ) + (i.val : ℤ))) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      F.hp96_i, F.hp180_i, F.hp464_0, F.hp465_0, hsb96, hsb180]
  exact eval_add_ptr_int hbase hoff rfl

private theorem outputCell_inMem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hvim : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀) {addr : ℤ} {w : Width}
    (hc : OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ addr w) :
    0 ≤ addr ∧ addr + (w.bytes : ℤ) ≤ 2 ^ 64 := by
  obtain ⟨layout, hlay, view, hview, fl, hfl, idx, target, hev, htw⟩ := hc
  exact (hvim layout hlay).2 view hview fl hfl idx addr target w hev htw

/-! ## 4. Exact Symbolic Address & Row-Guard Evaluation for All 22 Global Stores -/

private structure OpsEval (L : Launch 𝕜) (sz : Sizes) (F : ConcretePreFacts L sz)
    (cid : Dim3) (t : ℕ) (hcy_lt : cid.y < L.nctaid.y) (hcz_lt : cid.z < L.nctaid.z)
    (env : Var → Option ℤ) : Prop where
  hAssumes   : ∀ p ∈ fixedAssumes, p.1.eval env = some (if p.2 then 1 else 0)
  hLseNorm0  : lseNormAddr.eval env =
      some ((paramInt L 160 .w64 +
        (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * (sz.seqlen_q ⟨cid.y, F.hgy ▸ hcy_lt⟩ : ℤ) +
          ((cid.x * 64 + ((t / 32) * 16 + (t % 32) / 4) : ℕ) : ℤ)) * 4) % 2 ^ 64)
  hLseNorm8  : (addB64 lseNormAddr 32).eval env =
      some ((paramInt L 160 .w64 +
        (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * (sz.seqlen_q ⟨cid.y, F.hgy ▸ hcy_lt⟩ : ℤ) +
          ((cid.x * 64 + ((t / 32) * 16 + (t % 32) / 4) + 8 : ℕ) : ℤ)) * 4) % 2 ^ 64)
  hLseEarly0 : lseEarlyAddr.eval env =
      some ((paramInt L 160 .w64 +
        (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * (sz.seqlen_q ⟨cid.y, F.hgy ▸ hcy_lt⟩ : ℤ) +
          ((cid.x * 64 + t / 8 : ℕ) : ℤ)) * 4) % 2 ^ 64)
  hLseEarlyR : ∀ rStep : ℕ, rStep < 4 →
      (addB64 lseEarlyAddr ((rStep * 64 : ℕ) : ℤ)).eval env =
        some ((paramInt L 160 .w64 +
          (((cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)) * (sz.seqlen_q ⟨cid.y, F.hgy ▸ hcy_lt⟩ : ℤ) +
            ((cid.x * 64 + t / 8 + 16 * rStep : ℕ) : ℤ)) * 4) % 2 ^ 64)
  hOAddr     : ∀ rStep : ℕ, ∀ cHalf : Bool, rStep < 4 →
      (oAddr rStep cHalf).eval env =
        some ((paramInt L 112 .w64 +
          ((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
           ((cid.x * 64 + t / 8 + 16 * rStep : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
           (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
           (((t % 8) * 8 + (if cHalf then 64 else 0) : ℕ) : ℤ)) * 2) % 2 ^ 64)
  hGLseNorm0 : guardLseNorm0.eval env ≠ some 0 →
      cid.x * 64 + ((t / 32) * 16 + (t % 32) / 4) < sz.seqlen_q ⟨cid.y, F.hgy ▸ hcy_lt⟩
  hGLseNorm8 : guardLseNorm8.eval env ≠ some 0 →
      cid.x * 64 + ((t / 32) * 16 + (t % 32) / 4) + 8 < sz.seqlen_q ⟨cid.y, F.hgy ▸ hcy_lt⟩
  hGO        : ∀ rStep : ℕ, rStep < 4 → (guardO rStep).eval env ≠ some 0 →
      cid.x * 64 + (t / 8 + 16 * rStep) < sz.seqlen_q ⟨cid.y, F.hgy ▸ hcy_lt⟩
  hGLseEarly : ∀ rStep : ℕ, rStep < 4 → (guardLseEarly rStep).eval env ≠ some 0 →
      cid.x * 64 + (t / 8 + 16 * rStep) < sz.seqlen_q ⟨cid.y, F.hgy ▸ hcy_lt⟩

private theorem eval_all_ops {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) (hSafe : SafeSplitKv L sz)
    (cid : Dim3) (t : ℕ)
    (hcx_lt : cid.x < L.nctaid.x) (hcy_lt : cid.y < L.nctaid.y) (hcz_lt : cid.z < L.nctaid.z)
    (ht : t < 128)
    (env : Var → Option ℤ)
    (htx : env (.sreg .tidX) = some (t : ℤ))
    (hcx : env (.sreg .ctaidX) = some (cid.x : ℤ))
    (hcy : env (.sreg .ctaidY) = some (cid.y : ℤ))
    (hcz : env (.sreg .ctaidZ) = some (cid.z : ℤ))
    (hp96  : env (.param 96 .w32)  = some (paramInt L 96 .w32))
    (hp112 : env (.param 112 .w64) = some (paramInt L 112 .w64))
    (hp128 : env (.param 128 .w64) = some (paramInt L 128 .w64))
    (hp136 : env (.param 136 .w64) = some (paramInt L 136 .w64))
    (hp144 : env (.param 144 .w64) = some (paramInt L 144 .w64))
    (hp160 : env (.param 160 .w64) = some (paramInt L 160 .w64))
    (hp180 : env (.param 180 .w32) = some (paramInt L 180 .w32))
    (hp224 : env (.param 224 .w64) = some 0)
    (hp232 : env (.param 232 .w64) = some 0)
    (hp240 : env (.param 240 .w64) = some 0)
    (hp248 : env (.param 248 .w64) = some 0)
    (hp264 : env (.param 264 .w64) = some 0)
    (hp464 : env (.param 464 .w8)  = some 0)
    (hp465 : env (.param 465 .w8)  = some 0) :
    OpsEval L sz F cid t hcy_lt hcz_lt env := by
  let b : Fin sz.B := ⟨cid.y, F.hgy ▸ hcy_lt⟩
  let h : Fin (sz.Hk * sz.G) := ⟨cid.z, F.hgz ▸ hcz_lt⟩
  let rowNorm : ℕ := (t / 32) * 16 + (t % 32) / 4
  let rowEarly : ℕ := t / 8
  let col0 : ℕ := (t % 8) * 8
  let venv : Var → Option (Val 𝕜) := fun v => (env v).map Val.int
  have hB_pos : 0 < sz.B := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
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
  have hbh_lt : ((b.val : ℤ) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) * (sz.seqlen_q b : ℤ) +
      ((cid.x * 64 : ℕ) : ℤ) < 2 ^ 31 := by
    have hbh_le : (b.val : ℤ) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ) + 1 ≤
        (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) := by
      have hb1 : (b.val : ℤ) + 1 ≤ (sz.B : ℤ) := by exact_mod_cast b.isLt
      have hh1 : (h.val : ℤ) + 1 ≤ (sz.Hk * sz.G : ℤ) := by exact_mod_cast h.isLt
      nlinarith
    have hrow : ((cid.x * 64 : ℕ) : ℤ) < (sz.seqlen_q b : ℤ) := by exact_mod_cast hcx64_lt_Lq
    have hsafe' : (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) * (sz.seqlen_q b : ℤ) < 2 ^ 31 := by
      rw [hLq_eq]; exact hSafe
    nlinarith
  have hbh_lt31 : (b.val : ℤ) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ) < 2 ^ 31 := by
    have h1 : 1 ≤ (sz.seqlen_q b : ℤ) := by omega
    have hnn : 0 ≤ (b.val : ℤ) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ) := by positivity
    nlinarith
  have hcx64_lt31 : (cid.x : ℤ) * 64 < 2 ^ 31 := by omega
  -- Variable evaluations
  have htid_ev : evalInt venv M₀ (.var (.sreg .tidX)) = some (t : ℤ) := evalInt_var htx
  have hcx_ev  : evalInt venv M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := evalInt_var hcx
  have hcy_ev  : evalInt venv M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := evalInt_var hcy
  have hcz_ev  : evalInt venv M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := evalInt_var hcz
  have hp96_ev : evalInt venv M₀ (.var (.param 96 .w32)) = some (sz.Hk * sz.G : ℤ) := by
    rw [← F.h_h.1]; exact evalInt_var hp96
  have hp112_ev : evalInt venv M₀ (.var (.param 112 .w64)) = some (paramInt L 112 .w64) := evalInt_var hp112
  have hp128_ev : evalInt venv M₀ (.var (.param 128 .w64)) = some (paramInt L 128 .w64) := evalInt_var hp128
  have hp136_ev : evalInt venv M₀ (.var (.param 136 .w64)) = some (paramInt L 136 .w64) := evalInt_var hp136
  have hp144_ev : evalInt venv M₀ (.var (.param 144 .w64)) = some (paramInt L 144 .w64) := evalInt_var hp144
  have hp160_ev : evalInt venv M₀ (.var (.param 160 .w64)) = some (paramInt L 160 .w64) := evalInt_var hp160
  have hp180_ev : evalInt venv M₀ (.var (.param 180 .w32)) = some (sz.seqlen_q b : ℤ) := by
    rw [hLq_eq]; exact evalInt_var hp180
  -- Shared subterms
  have htCx64_ev : evalInt venv M₀ tCx64 = some ((cid.x : ℤ) * 64) := by
    unfold tCx64
    have h1 := evalInt_shl32 (k := 6) (by decide) hcx_ev (Nat.cast_nonneg cid.x) (by norm_num; omega)
    norm_num at h1; exact h1
  have htCx64_pure : tCx64.eval env = some ((cid.x : ℤ) * 64) :=
    eval_of_evalInt_pure (M₀ := M₀) (by rfl) htCx64_ev
  have htRemQ_ev : tRemQ.eval env = some ((sz.seqlen_q b : ℤ) - (cid.x : ℤ) * 64) := by
    have hp180' : env (.param 180 .w32) = some (sz.seqlen_q b : ℤ) := by rw [hLq_eq]; exact hp180
    exact eval_tRemQ hp224 hp180' htCx64_pure (by omega) (by omega)
  have htBH_ev : evalInt venv M₀ tBH = some ((b.val : ℤ) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) := by
    unfold tBH
    have h1 := evalInt_madLo32 hp96_ev hcy_ev hcz_ev (by positivity) (by dsimp only [b, h] at hbh_lt31; linarith)
    convert h1 using 2; dsimp only [b, h]; ring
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
    have h1 := evalInt_shrU32_nat (k := 3) (by decide) htid_ev (by omega)
    simpa [rowEarly] using h1
  have htRowEarlyCvt_ev : evalInt venv M₀ tRowEarlyCvt = some (rowEarly : ℤ) := by
    unfold tRowEarlyCvt
    have h1 := evalInt_cvt_u32_u64 htRowEarly_ev (Nat.cast_nonneg _) (by dsimp only [rowEarly]; omega)
    exact evalInt_cvt_u64_u32 h1 (Nat.cast_nonneg _) (by dsimp only [rowEarly]; omega)
  have htCol0_ev : evalInt venv M₀ tCol0 = some (col0 : ℤ) := by
    unfold tCol0
    have hsh := evalInt_shl32 (k := 3) (by decide) htid_ev (Nat.cast_nonneg t) (by omega)
    have hsh' : evalInt venv M₀ (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 3)) =
        some (((t * 8 : ℕ) : ℤ)) := by
      simpa [Nat.cast_mul] using hsh
    have hand := evalInt_and32_nat (mask := 56) hsh' (by omega)
    have hbits : ∀ n < 128, (n * 8) &&& (56 % 2 ^ 32) = (n % 8) * 8 := by decide
    rw [hbits t ht] at hand; exact hand
  have hLane8_some : ∃ z, tLane8Ne0.eval env = some z := by
    have ha := evalInt_and32_nat (mask := 7) htid_ev (by omega)
    have hap : (SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 7)).eval env =
        some (((t &&& (7 % 2 ^ 32) : ℕ) : ℤ)) :=
      eval_of_evalInt_pure (M₀ := M₀) (by rfl) ha
    refine ⟨if toSigned .w32 ((t &&& (7 % 2 ^ 32) : ℕ) : ℤ) ≠ toSigned .w32 0 then 1 else 0, ?_⟩
    unfold tLane8Ne0
    rw [SymTerm.eval, hap]
    simp [SymTerm.eval, Fn2.eval, ITy.read, Width.bits, Cmp.eval]
  -- Evaluate `lseNormAddr`
  have hlseNorm_int : evalInt venv M₀ lseNormAddr =
      some ((paramInt L 160 .w64 +
        (((rowNorm : ℤ) +
          (((b.val : ℤ) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) * (sz.seqlen_q b : ℤ) +
            (cid.x : ℤ) * 64)) % 2 ^ 64 * 4) % 2 ^ 64) % 2 ^ 64) := by
    unfold lseNormAddr tLseSelp
    have hc464 := evalInt_ne8_zero (M := M₀) hp464
    have hm := evalInt_mulLo32 htBH_ev hp180_ev (by positivity) (by omega)
    have hsel := evalInt_selp_false
      (t := .app3 (.madLo ⟨.s, .w32⟩) (.var (.param 212 .w32)) (.var (.sreg .ctaidZ))
        (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 180 .w32)) (.var (.sreg .ctaidY))))
      hc464 hm
    have ha := evalInt_add32 hsel htCx64_ev (by positivity) (by omega)
    have hc1 := evalInt_cvt_u32_u64 htRowNorm_ev (Nat.cast_nonneg _) (by dsimp only [rowNorm]; omega)
    have hc2 := evalInt_cvt_s32_s64 ha (by positivity) (by omega)
    have ha64 := evalInt_add64 (bas := .s) hc1 hc2
    have hsh := evalInt_shl64 (k := 2) (by decide) ha64
    simp only [show (2 : ℤ) ^ 2 = 4 by decide] at hsh
    exact evalInt_add64 (bas := .s) hp160_ev hsh
  have hlseNorm_ev : evalInt venv M₀ lseNormAddr =
      some ((paramInt L 160 .w64 +
        (((b.val : ℤ) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) * (sz.seqlen_q b : ℤ) +
          ((cid.x * 64 + rowNorm : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    rw [hlseNorm_int]; congr 1
    rw [Int.add_emod, Int.emod_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
    congr 1; push_cast; ring
  -- Evaluate `lseEarlyAddr`
  have hlseEarly_int : evalInt venv M₀ lseEarlyAddr =
      some ((paramInt L 160 .w64 +
        (((rowEarly : ℤ) +
          (((b.val : ℤ) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) * (sz.seqlen_q b : ℤ) +
            (cid.x : ℤ) * 64)) % 2 ^ 64 * 4) % 2 ^ 64) % 2 ^ 64) := by
    unfold lseEarlyAddr
    have hmad := evalInt_madLo32 htBH_ev hp180_ev htCx64_ev (by positivity) (by omega)
    have hc1 := evalInt_cvt_u32_u64 htRowEarly_ev (Nat.cast_nonneg _) (by dsimp only [rowEarly]; omega)
    have hc2 := evalInt_cvt_s32_s64 hmad (by positivity) (by omega)
    have ha64 := evalInt_add64 (bas := .s) hc1 hc2
    have hsh := evalInt_shl64 (k := 2) (by decide) ha64
    simp only [show (2 : ℤ) ^ 2 = 4 by decide] at hsh
    exact evalInt_add64 (bas := .s) hp160_ev hsh
  have hlseEarly_ev : evalInt venv M₀ lseEarlyAddr =
      some ((paramInt L 160 .w64 +
        (((b.val : ℤ) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) * (sz.seqlen_q b : ℤ) +
          ((cid.x * 64 + rowEarly : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    rw [hlseEarly_int]; congr 1
    rw [Int.add_emod, Int.emod_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
    congr 1; push_cast; ring
  -- Evaluate `oElemPrefix` and `oBaseAddr rStep`
  have hoPrefix_ev : evalInt venv M₀ oElemPrefix =
      some ((((paramInt L 136 .w64 * ((cid.x : ℤ) * 64) % 2 ^ 64 + (col0 : ℤ)) % 2 ^ 64 +
        paramInt L 128 .w64 * (cid.y : ℤ) % 2 ^ 64) % 2 ^ 64 +
        paramInt L 144 .w64 * (cid.z : ℤ) % 2 ^ 64) % 2 ^ 64) := by
    unfold oElemPrefix
    have hc_cx  := evalInt_cvt_u32_u64 htCx64_ev (by positivity) (by omega)
    have hc_col := evalInt_cvt_u32_u64 htCol0_ev (Nat.cast_nonneg _) (by dsimp only [col0]; omega)
    have hc_cy  := evalInt_cvt_u32_u64 hcy_ev (Nat.cast_nonneg _) (by have := b.isLt; have := F.h_b_31; dsimp only [b] at *; omega)
    have hc_cz  := evalInt_cvt_u32_u64 hcz_ev (Nat.cast_nonneg _) (by have := h.isLt; have := F.h_h.2; dsimp only [h] at *; omega)
    have hm1 := evalInt_mulLo64 hp136_ev hc_cx
    have ha1 := evalInt_add64 (bas := .s) hm1 hc_col
    have hm2 := evalInt_mulLo64 hp128_ev hc_cy
    have ha2 := evalInt_add64 (bas := .s) ha1 hm2
    have hm3 := evalInt_mulLo64 hp144_ev hc_cz
    exact evalInt_add64 (bas := .s) ha2 hm3
  have hoBase_ev : ∀ rStep : ℕ, evalInt venv M₀ (oBaseAddr rStep) =
      some ((paramInt L 112 .w64 +
        ((b.val : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
         ((cid.x * 64 + rowEarly + 16 * rStep : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
         (h.val : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
         (col0 : ℤ)) * 2) % 2 ^ 64) := by
    intro rStep
    have hc_r0 := evalInt_cvt_u32_u64 htRowEarly_ev (Nat.cast_nonneg _) (by dsimp only [rowEarly]; omega)
    cases rStep with
    | zero =>
      unfold oBaseAddr oElemIdx
      have hm4 := evalInt_mulLo64 hp136_ev hc_r0
      have ha4 := evalInt_add64 (bas := .s) hoPrefix_ev hm4
      have hdbl := evalInt_add64 (bas := .s) ha4 ha4
      rw [evalInt_add64 (bas := .s) hp112_ev hdbl]
      congr 1
      have hmod := mod64_o_base2 (paramInt L 112 .w64) (paramInt L 128 .w64) (paramInt L 136 .w64)
        (paramInt L 144 .w64) ((cid.x : ℤ) * 64) (col0 : ℤ) (cid.y : ℤ) (cid.z : ℤ) (rowEarly : ℤ)
      convert hmod using 2; dsimp only [b, h]; push_cast; ring
    | succ r =>
      unfold oBaseAddr oElemIdx
      have hcOff : evalInt venv M₀ (.const ((16 * (r + 1) : ℕ) : ℤ)) = some ((16 * (r + 1) : ℕ) : ℤ) := rfl
      have hrAdd := evalInt_add64 (bas := .s) hc_r0 hcOff
      have hm4 := evalInt_mulLo64 hrAdd hp136_ev
      have ha4 := evalInt_add64 (bas := .s) hoPrefix_ev hm4
      have hdbl := evalInt_add64 (bas := .s) ha4 ha4
      rw [evalInt_add64 (bas := .s) hp112_ev hdbl]
      congr 1
      have hmod := mod64_o_base2_comm (paramInt L 112 .w64) (paramInt L 128 .w64) (paramInt L 136 .w64)
        (paramInt L 144 .w64) ((cid.x : ℤ) * 64) (col0 : ℤ) (cid.y : ℤ) (cid.z : ℤ)
        ((rowEarly : ℤ) + ((16 * (r + 1) : ℕ) : ℤ))
      convert hmod using 2; dsimp only [b, h]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · exact eval_of_evalInt_pure (M₀ := M₀) (by rfl) hlseEarly_ev
  · intro rStep _
    have hpure : isPureSymTerm (addB64 lseEarlyAddr ((rStep * 64 : ℕ) : ℤ)) = true := by
      have h1 : isPureSymTerm lseEarlyAddr = true := by rfl
      simp only [addB64, isPureSymTerm, Fn2.isData, Bool.not_false, Bool.and_true, h1]
    apply eval_of_evalInt_pure (M₀ := M₀) hpure
    unfold addB64
    have hc : evalInt venv M₀ (.const ((rStep * 64 : ℕ) : ℤ)) = some ((rStep * 64 : ℕ) : ℤ) := rfl
    rw [evalInt_add64 (bas := .b) hlseEarly_ev hc]
    congr 1
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; dsimp only [b, h, rowEarly]; push_cast; ring
  · intro rStep cHalf _
    have hpure_b : isPureSymTerm (oBaseAddr rStep) = true := by
      cases rStep with
      | zero => rfl
      | succ r =>
        have h1 : isPureSymTerm oElemPrefix = true := by rfl
        have h2 : isPureSymTerm tRowEarly = true := by rfl
        simp only [oBaseAddr, oElemIdx, isPureSymTerm, Fn1.isData, Fn2.isData,
          Bool.not_false, Bool.and_true, h1, h2]
    have hpure : isPureSymTerm (oAddr rStep cHalf) = true := by
      cases cHalf
      · simp only [oAddr, Bool.false_eq_true, ↓reduceIte, hpure_b]
      · simp only [oAddr, ↓reduceIte, isPureSymTerm, Fn2.isData, Bool.not_false, Bool.and_true, hpure_b]
    apply eval_of_evalInt_pure (M₀ := M₀) hpure
    cases cHalf with
    | false =>
      simp only [oAddr, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact hoBase_ev rStep
    | true =>
      simp only [oAddr, ↓reduceIte]
      have hc128 : evalInt venv M₀ (.const 128) = some 128 := rfl
      rw [evalInt_add64 (bas := .b) (hoBase_ev rStep) hc128]
      congr 1
      have hcol := mod64_o_col64 (paramInt L 112 .w64) (paramInt L 128 .w64) (paramInt L 136 .w64)
        (paramInt L 144 .w64) (b.val : ℤ) ((cid.x * 64 + rowEarly + 16 * rStep : ℕ) : ℤ)
        (h.val : ℤ) (col0 : ℤ)
      convert hcol using 2; dsimp only [b, h, rowEarly, col0]; push_cast; ring
  · intro hg
    have hlhs : tRowNorm.eval env = some (rowNorm : ℤ) := eval_of_evalInt_pure (M₀ := M₀) (by rfl) htRowNorm_ev
    have hlt := lt_of_guardNotGe hlhs htRemQ_ev (Nat.cast_nonneg _) (by dsimp only [rowNorm]; omega) (by omega) (by omega) hg
    dsimp only [b, rowNorm] at hlt ⊢; omega
  · intro hg
    have hc8 : evalInt venv M₀ (.const 8) = some 8 := rfl
    have hadd := evalInt_add32 htRowNorm_ev hc8 (by dsimp only [rowNorm]; omega) (by dsimp only [rowNorm]; omega)
    have hlhs : (SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) tRowNorm (.const 8)).eval env = some ((rowNorm : ℤ) + 8) :=
      eval_of_evalInt_pure (M₀ := M₀) (by rfl) hadd
    have hlt := lt_of_guardNotGe hlhs htRemQ_ev (by dsimp only [rowNorm]; omega) (by dsimp only [rowNorm]; omega) (by omega) (by omega) hg
    dsimp only [b, rowNorm] at hlt ⊢; omega
  · intro rStep hrStep hg
    cases rStep with
    | zero =>
      have hlhs : tRowEarly.eval env = some (rowEarly : ℤ) := eval_of_evalInt_pure (M₀ := M₀) (by rfl) htRowEarly_ev
      have hlt := lt_of_guardNotGe hlhs htRemQ_ev (Nat.cast_nonneg _) (by dsimp only [rowEarly]; omega) (by omega) (by omega) hg
      dsimp only [b, rowEarly] at hlt ⊢; omega
    | succ r =>
      have hcOff : evalInt venv M₀ (.const ((16 * (r + 1) : ℕ) : ℤ)) = some ((16 * (r + 1) : ℕ) : ℤ) := rfl
      have hadd := evalInt_add32 htRowEarlyCvt_ev hcOff (by dsimp only [rowEarly]; omega) (by dsimp only [rowEarly]; omega)
      have hpure : isPureSymTerm (.app2 (.ibin .add ⟨.s, .w32⟩) tRowEarlyCvt (.const ((16 * (r + 1) : ℕ) : ℤ))) = true := by
        have h1 : isPureSymTerm tRowEarlyCvt = true := by rfl
        simp only [isPureSymTerm, Fn2.isData, Bool.not_false, Bool.and_true, h1]
      have hlhs := eval_of_evalInt_pure (M₀ := M₀) hpure hadd
      have hlt := lt_of_guardNotGe hlhs htRemQ_ev (by dsimp only [rowEarly]; omega) (by dsimp only [rowEarly]; omega) (by omega) (by omega) hg
      dsimp only [b, rowEarly] at hlt ⊢; omega
  · intro rStep hrStep hg
    cases rStep with
    | zero =>
      have hlhs : tRowEarlyCvt.eval env = some (rowEarly : ℤ) := eval_of_evalInt_pure (M₀ := M₀) (by rfl) htRowEarlyCvt_ev
      have hlt := lt_of_guardOrNotGe hLane8_some hlhs htRemQ_ev (Nat.cast_nonneg _) (by dsimp only [rowEarly]; omega) (by omega) (by omega) hg
      dsimp only [b, rowEarly] at hlt ⊢; omega
    | succ r =>
      have hcOff : evalInt venv M₀ (.const ((16 * (r + 1) : ℕ) : ℤ)) = some ((16 * (r + 1) : ℕ) : ℤ) := rfl
      have hadd := evalInt_add32 htRowEarlyCvt_ev hcOff (by dsimp only [rowEarly]; omega) (by dsimp only [rowEarly]; omega)
      have hpure : isPureSymTerm (.app2 (.ibin .add ⟨.s, .w32⟩) tRowEarlyCvt (.const ((16 * (r + 1) : ℕ) : ℤ))) = true := by
        have h1 : isPureSymTerm tRowEarlyCvt = true := by rfl
        simp only [isPureSymTerm, Fn2.isData, Bool.not_false, Bool.and_true, h1]
      have hlhs := eval_of_evalInt_pure (M₀ := M₀) hpure hadd
      have hlt := lt_of_guardOrNotGe hLane8_some hlhs htRemQ_ev (by dsimp only [rowEarly]; omega) (by dsimp only [rowEarly]; omega) (by omega) (by omega) hg
      dsimp only [b, rowEarly] at hlt ⊢; omega

/-! ## 5. Top-Level Concrete Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

/-- **Main Concrete Theorem** for FA-2 `flash_fwd_splitkv_kernel` (`sm100_72990c81bf`). -/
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
      SafeSplitKv L sz ∧ ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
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
        have hp112 := mk_p "params.o_ptr" 112 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
        have hp128 := mk_p "params.o_batch_stride" 128 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
        have hp136 := mk_p "params.o_row_stride" 136 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
        have hp144 := mk_p "params.o_head_stride" 144 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
        have hp160 := mk_p "params.softmax_lse_ptr" 160 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
        have hp180 := mk_p "params.seqlen_q" 180 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp224 := mk_p0 "params.cu_seqlens_q" 224 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h) F₀.hp224_0
        have hp232 := mk_p0 "params.cu_seqlens_k" 232 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h) F₀.hp232_0
        have hp240 := mk_p0 "params.leftpad_k" 240 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h) F₀.hp240_0
        have hp248 := mk_p0 "params.seqused_k" 248 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h) F₀.hp248_0
        have hp264 := mk_p0 "params.knew_ptr" 264 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h) F₀.hp264_0
        have hp464 := mk_p0 "params.unpadded_lse" 464 .bool .w8 rfl rfl (fun _ h => nomatch h) F₀.hp464_0
        have hp465 := mk_p0 "params.seqlenq_ngroups_swapped" 465 .bool .w8 rfl rfl (fun _ h => nomatch h) F₀.hp465_0
        have hev₀ := eval_all_ops (M₀ := M₀) F₀ hSafe₀ cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
          rfl rfl rfl rfl hp96 hp112 hp128 hp136 hp144 hp160 hp180
          hp224 hp232 hp240 hp248 hp264 hp464 hp465
        have mk_lse : ∀ (g0 tAddr : SymTerm) (rOff : ℕ),
            (g0.eval env ≠ some 0 → cid.x * 64 + rOff < sz₀.seqlen_q ⟨cid.y, F₀.hgy ▸ hcy_lt⟩) →
            tAddr.eval env = some ((paramInt L 160 .w64 +
              (((cid.y : ℤ) * (sz₀.Hk * sz₀.G : ℤ) + (cid.z : ℤ)) * (sz₀.seqlen_q ⟨cid.y, F₀.hgy ▸ hcy_lt⟩ : ℤ) +
                ((cid.x * 64 + rOff : ℕ) : ℤ)) * 4) % 2 ^ 64) →
            ∀ s rest, SymTmaOp.Valid env (L.cta c.val) (AllowedWrite L M₀) (fun _ _ => True)
              (.memStore s (g0 :: rest) tAddr .w32 1) := by
          intro g0 tAddr rOff hg_lt hevA s rest hpc
          have hg0 : g0.eval env ≠ some 0 := hpc g0 (List.Mem.head _)
          have hrow0 : cid.x * 64 + rOff < sz₀.seqlen_q ⟨cid.y, F₀.hgy ▸ hcy_lt⟩ := hg_lt hg0
          refine ⟨by decide, _, hevA, fun j hj => ?_⟩
          have hj0 : j = 0 := by omega
          subst hj0
          refine Or.inl ⟨rfl, fun sz s i hpre => ?_⟩
          obtain ⟨_, hvim⟩ := hpre_all sz s i hpre
          have F := extract_pre_facts hC hcuQ0 hcuK0 hlp0 hsuk0 hpre
          let b : Fin sz.B := ⟨cid.y, F.hgy ▸ hcy_lt⟩
          let h : Fin (sz.Hk * sz.G) := ⟨cid.z, F.hgz ▸ hcz_lt⟩
          have hLq_eq : (sz₀.seqlen_q ⟨cid.y, F₀.hgy ▸ hcy_lt⟩ : ℤ) = (sz.seqlen_q b : ℤ) := by
            rw [F₀.hseq_eq, F.hseq_eq]
          let iIdx : Fin (sz.seqlen_q b) := ⟨cid.x * 64 + rOff, by omega⟩
          have hoc := outputCell_lse (M₀ := M₀) F b h iIdx
          have hmem := outputCell_inMem hvim hoc
          have hH_eq : (sz₀.Hk * sz₀.G : ℤ) = (sz.Hk * sz.G : ℤ) := by rw [← F₀.h_h.1, ← F.h_h.1]
          have hmod : (paramInt L 160 .w64 +
              (((cid.y : ℤ) * (sz₀.Hk * sz₀.G : ℤ) + (cid.z : ℤ)) *
                (sz₀.seqlen_q ⟨cid.y, F₀.hgy ▸ hcy_lt⟩ : ℤ) +
                ((cid.x * 64 + rOff : ℕ) : ℤ)) * 4) % 2 ^ 64 =
              paramInt L 160 .w64 +
              (((b.val : ℤ) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) * (sz.seqlen_q b : ℤ) +
                (iIdx.val : ℤ)) * 4 := by
            rw [hH_eq, hLq_eq]
            have hw : Width.w32.bytes = 4 := rfl
            rw [hw] at hmem
            dsimp only [b, h, iIdx] at hmem ⊢
            exact Int.emod_eq_of_lt hmem.1 (by omega)
          have haddr_eq : ((((paramInt L 160 .w64 +
              (((cid.y : ℤ) * (sz₀.Hk * sz₀.G : ℤ) + (cid.z : ℤ)) *
                (sz₀.seqlen_q ⟨cid.y, F₀.hgy ▸ hcy_lt⟩ : ℤ) +
                ((cid.x * 64 + rOff : ℕ) : ℤ)) * 4) % 2 ^ 64).toNat + 0 * Width.w32.bytes : ℕ) : ℤ) =
              paramInt L 160 .w64 +
              (((b.val : ℤ) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) * (sz.seqlen_q b : ℤ) +
                (iIdx.val : ℤ)) * 4 := by
            rw [Nat.zero_mul, Nat.add_zero, hmod, Int.toNat_of_nonneg hmem.1]
          rwa [haddr_eq]
        refine ⟨env, hok, hev₀.hAssumes, ?_, by rw [hloops_eq]; intro vc hvc; cases hvc⟩
        intro op hop
        rcases hops_mem op hop with
            ⟨s, rest, rfl⟩ | ⟨s, rest, rfl⟩ | ⟨s, rest, rfl⟩ | ⟨s, rest, rfl⟩ |
            ⟨s, rest, rfl⟩ | ⟨s, rest, rfl⟩ | ⟨s, rest, rStep, cHalf, hrStep, rfl⟩
        · exact mk_lse guardLseNorm0 lseNormAddr ((tid.val / 32) * 16 + (tid.val % 32) / 4)
            hev₀.hGLseNorm0 hev₀.hLseNorm0 s rest
        · exact mk_lse guardLseNorm8 (addB64 lseNormAddr 32) ((tid.val / 32) * 16 + (tid.val % 32) / 4 + 8)
            (fun hg => by simpa [Nat.add_assoc] using hev₀.hGLseNorm8 hg)
            (by simpa [Nat.add_assoc] using hev₀.hLseNorm8) s rest
        · exact mk_lse (guardLseEarly 0) lseEarlyAddr (tid.val / 8)
            (fun hg => by simpa using hev₀.hGLseEarly 0 (by decide) hg)
            hev₀.hLseEarly0 s rest
        · exact mk_lse (guardLseEarly 1) (addB64 lseEarlyAddr 64) (tid.val / 8 + 16)
            (fun hg => by simpa [Nat.add_assoc] using hev₀.hGLseEarly 1 (by decide) hg)
            (by simpa [Nat.add_assoc] using hev₀.hLseEarlyR 1 (by decide)) s rest
        · exact mk_lse (guardLseEarly 2) (addB64 lseEarlyAddr 128) (tid.val / 8 + 32)
            (fun hg => by simpa [Nat.add_assoc] using hev₀.hGLseEarly 2 (by decide) hg)
            (by simpa [Nat.add_assoc] using hev₀.hLseEarlyR 2 (by decide)) s rest
        · exact mk_lse (guardLseEarly 3) (addB64 lseEarlyAddr 192) (tid.val / 8 + 48)
            (fun hg => by simpa [Nat.add_assoc] using hev₀.hGLseEarly 3 (by decide) hg)
            (by simpa [Nat.add_assoc] using hev₀.hLseEarlyR 3 (by decide)) s rest
        · intro hpc
          have hg0 : (guardO rStep).eval env ≠ some 0 := hpc (guardO rStep) (List.Mem.head _)
          have hrow0 : cid.x * 64 + (tid.val / 8 + 16 * rStep) < sz₀.seqlen_q ⟨cid.y, F₀.hgy ▸ hcy_lt⟩ :=
            hev₀.hGO rStep hrStep hg0
          refine ⟨by decide, _, hev₀.hOAddr rStep cHalf hrStep, fun j hj => ?_⟩
          refine Or.inr ⟨rfl, fun sz s i hpre k hk => ?_⟩
          obtain ⟨_, hvim⟩ := hpre_all sz s i hpre
          have F := extract_pre_facts hC hcuQ0 hcuK0 hlp0 hsuk0 hpre
          let b : Fin sz.B := ⟨cid.y, F.hgy ▸ hcy_lt⟩
          let h : Fin (sz.Hk * sz.G) := ⟨cid.z, F.hgz ▸ hcz_lt⟩
          have hLq_eq : (sz₀.seqlen_q ⟨cid.y, F₀.hgy ▸ hcy_lt⟩ : ℤ) = (sz.seqlen_q b : ℤ) := by
            rw [F₀.hseq_eq, F.hseq_eq]
          let iIdx : Fin (sz.seqlen_q b) := ⟨cid.x * 64 + (tid.val / 8 + 16 * rStep), by omega⟩
          let d0 : Fin sz.D := ⟨(tid.val % 8) * 8 + (if cHalf then 64 else 0),
            by rw [F.h_d]; cases cHalf <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
          let dK : Fin sz.D := ⟨(tid.val % 8) * 8 + (if cHalf then 64 else 0) + 4 * j + k,
            by rw [F.h_d]; cases cHalf <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
          have hoc0 := outputCell_o (M₀ := M₀) F b h iIdx d0
          have hocK := outputCell_o (M₀ := M₀) F b h iIdx dK
          have hmem0 := outputCell_inMem hvim hoc0
          have hmod : (paramInt L 112 .w64 +
              ((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
               ((cid.x * 64 + tid.val / 8 + 16 * rStep : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
               (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
               (((tid.val % 8) * 8 + (if cHalf then 64 else 0) : ℕ) : ℤ)) * 2) % 2 ^ 64 =
              paramInt L 112 .w64 +
              ((b.val : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
               (iIdx.val : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
               (h.val : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
               (d0.val : ℤ)) * 2 := by
            have hw : Width.w16.bytes = 2 := rfl
            rw [hw] at hmem0
            have hsame : paramInt L 112 .w64 +
                ((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
                 ((cid.x * 64 + tid.val / 8 + 16 * rStep : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
                 (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
                 (((tid.val % 8) * 8 + (if cHalf then 64 else 0) : ℕ) : ℤ)) * 2 =
                paramInt L 112 .w64 +
                ((b.val : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
                 (iIdx.val : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
                 (h.val : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
                 (d0.val : ℤ)) * 2 := by
              dsimp only [b, h, iIdx, d0]; push_cast; ring
            rw [hsame]
            exact Int.emod_eq_of_lt hmem0.1 (by omega)
          have haddr_eq : ((((paramInt L 112 .w64 +
              ((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
               ((cid.x * 64 + tid.val / 8 + 16 * rStep : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
               (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
               (((tid.val % 8) * 8 + (if cHalf then 64 else 0) : ℕ) : ℤ)) * 2) % 2 ^ 64).toNat +
              j * Width.w64.bytes + 2 * k : ℕ) : ℤ) =
              paramInt L 112 .w64 +
              ((b.val : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
               (iIdx.val : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
               (h.val : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
               (dK.val : ℤ)) * 2 := by
            have hw64 : Width.w64.bytes = 8 := rfl
            rw [hw64, Nat.cast_add, Nat.cast_add, hmod, Int.toNat_of_nonneg hmem0.1]
            dsimp only [d0, dK]; push_cast; ring
          rwa [haddr_eq])
      hm8
      ⟨2 ^ 64 + 16,
        fun b w haw => by
          rcases haw with ⟨rfl, hcell⟩ | ⟨rfl, hcell⟩
          · have hm := outputCell_inMem hvim₀ (hcell sz₀ s₀ i₀ hpre₀)
            have hw : Width.w32.bytes = 4 := rfl; rw [hw] at hm
            have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
            left; exact Nat.le_trans hm2 (Nat.le_add_right _ _)
          · have hm := outputCell_inMem hvim₀ (hcell sz₀ s₀ i₀ hpre₀ 3 (by decide))
            have hw : Width.w16.bytes = 2 := rfl; rw [hw] at hm
            have hm2 : b + 8 ≤ 2 ^ 64 := by
              have h' : b + 2 * 3 + 2 ≤ 2 ^ 64 := by exact_mod_cast hm.2
              omega
            left; exact Nat.le_trans hm2 (Nat.le_add_right _ _),
        fun b w d haw _ _ _ => by
          rcases haw with ⟨rfl, hcell⟩ | ⟨rfl, hcell⟩
          · have hm := outputCell_inMem hvim₀ (hcell sz₀ s₀ i₀ hpre₀)
            have hw : Width.w32.bytes = 4 := rfl; rw [hw] at hm
            have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
            exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hm2 (Nat.lt_add_of_pos_right (by decide)))
          · have hm := outputCell_inMem hvim₀ (hcell sz₀ s₀ i₀ hpre₀ 3 (by decide))
            have hw : Width.w16.bytes = 2 := rfl; rw [hw] at hm
            have hm2 : b + 8 ≤ 2 ^ 64 := by
              have h' : b + 2 * 3 + 2 ≤ 2 ^ 64 := by exact_mod_cast hm.2
              omega
            exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hm2 (Nat.lt_add_of_pos_right (by decide)))⟩
      hsteps
  refine ⟨?_, hmain.2⟩
  intro a ha
  have hfar : ∀ b w, AllowedWrite L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
    intro b w haw
    rcases haw with ⟨rfl, hcell⟩ | ⟨rfl, hcell⟩
    · have hw32 : Width.w32.bytes = 4 := rfl
      rw [hw32]
      have hdisj := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (Or.inl (hcell sz₀ s₀ i₀ hpre₀))
      rw [hw32] at hdisj
      rcases hdisj with h1 | h2
      · right; exact_mod_cast h1
      · left; exact_mod_cast h2
    · have hw64 : Width.w64.bytes = 8 := rfl
      have hw16 : Width.w16.bytes = 2 := rfl
      rw [hw64]
      have hk := fun k (h : k < 4) =>
        ha sz₀ s₀ i₀ hpre₀ ((b + 2 * k : ℕ) : ℤ) .w16 (Or.inl (hcell sz₀ s₀ i₀ hpre₀ k h))
      have h0 := hk 0 (by decide)
      have h1 := hk 1 (by decide)
      have h2 := hk 2 (by decide)
      have h3 := hk 3 (by decide)
      rw [hw16] at h0 h1 h2 h3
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

end FA_2.flash_fwd_splitkv_kernel.sm100_72990c81bf.Concrete
