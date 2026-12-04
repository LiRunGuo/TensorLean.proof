import Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_split_hdim128_bf16_sm80.sm90.flash_fwd_split_hdim128_bf16_sm80
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.FootprintCertT
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for FA-2 `flash_fwd_splitkv_kernel` (`48a997bdd5`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled PTX
of `flash::flash_fwd_splitkv_kernel<kHeadDim=128, kBlockM=64, kBlockN=128, bf16, kNWarps=4,
Is_causal=false, Is_local=false, Has_alibi=false, Is_even_MN=false, Is_even_K=true,
Is_softcap=false, Split=false, Append_KV=false>` directly to:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)`
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`

on the faithful fixed-Q safe domain `SafeSplitKv L sz` (`cu_seqlens_q = 0`,
`seqlenq_ngroups_swapped = 0`, and `B * H * seqlen_q < 2^31`, avoiding upstream Issues #3004
and #3096/#3162). Non-append (`knew_ptr = 0`) and `unpadded_lse = 0` follow from `memSpec.Pre`,
and arbitrary non-multiple-of-64 `seqlen_q` is discharged via the exact PTX row-bound predicates in `pc`.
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

namespace FA_2.flash_fwd_splitkv_kernel.«48a997bdd5».Concrete

/-! ## 1. Compiled PTX & Kernel-Checked `fpExecStmtT` (All 22 Global Stores + Row Guards) -/

def ptx : String :=
  include_str "../../kernel.ptx"

def body : Stmt :=
  stmt_of% ptx "_ZN5flash24flash_fwd_splitkv_kernelI23Flash_fwd_kernel_traitsILi128ELi64ELi128ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi4ES3_EELb0ELb0ELb0ELb0ELb1ELb0ELb0ELb0EEEvNS_16Flash_fwd_paramsE"

private def tEq64 (off : Nat) : SymTerm :=
  .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param off .w64)) (.const 0)

private def tEq8 (off : Nat) : SymTerm :=
  .app2 (.setp .eq ⟨.s, .w16⟩) (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param off .w8))) (.const 0)

private def fixedAssumes : List (SymTerm × Bool) := [
  (tEq64 224, true), (tEq64 264, true), (tEq8 464, true), (tEq8 465, true)
]

-- Shared thread/CTA subterms
private def tCx64 : SymTerm :=
  .app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 6)

private def tRemQ : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 180 .w32)) tCx64

private def tBH : SymTerm :=
  .app3 (.madLo ⟨.s, .w32⟩) (.var (.param 96 .w32)) (.var (.sreg .ctaidY)) (.var (.sreg .ctaidZ))

private def tTid32Adj : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .tidX))
    (.app2 (.shr ⟨.u, .w32⟩)
      (.app2 (.shr ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 31))
      (.const 27))

private def tWarp : SymTerm :=
  .app2 (.shr ⟨.s, .w32⟩) tTid32Adj (.const 5)

private def tWarpMod4 : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) tWarp
    (.app2 (.ibin .and ⟨.b, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩) tWarp
        (.app2 (.shr ⟨.u, .w32⟩)
          (.app2 (.shr ⟨.s, .w32⟩) tWarp (.const 31))
          (.const 30)))
      (.const 268435452))

private def tLane : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.sreg .tidX))
    (.app2 (.ibin .and ⟨.b, .w32⟩) tTid32Adj (.const 4294967264))

private def tLaneDiv4 : SymTerm :=
  .app2 (.shr ⟨.s, .w32⟩)
    (.app2 (.ibin .add ⟨.s, .w32⟩) tLane
      (.app2 (.shr ⟨.u, .w32⟩)
        (.app2 (.shr ⟨.s, .w32⟩) tLane (.const 31))
        (.const 30)))
    (.const 2)

private def tRowNorm : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩)
    (.app2 (.shl ⟨.b, .w32⟩) tWarpMod4 (.const 4))
    tLaneDiv4

private def lseNormAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 160 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app1 (.cvt true .w32 true .w64 .w64)
          (.app2 (.ibin .add ⟨.s, .w32⟩)
            (.app2 (.ibin .mulLo ⟨.s, .w32⟩) tBH (.var (.param 180 .w32)))
            tCx64))
        (.app1 (.cvt true .w32 true .w64 .w64) tRowNorm))
      (.const 2))

private def tTid8Adj : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .tidX))
    (.app2 (.shr ⟨.u, .w32⟩)
      (.app2 (.shr ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 31))
      (.const 29))

private def tRowEarly : SymTerm :=
  .app2 (.shr ⟨.s, .w32⟩) tTid8Adj (.const 3)

private def tRowEarlyCvt : SymTerm :=
  .app1 (.cvt false .w64 false .w32 .w32) (.app1 (.cvt true .w32 true .w64 .w64) tRowEarly)

private def tRow8Off (useCvt : Bool) (rStep : Nat) : SymTerm :=
  let base := if useCvt then tRowEarlyCvt else tRowEarly
  if rStep == 0 then base
  else .app2 (.ibin .add ⟨.s, .w32⟩) base (.const (16 * (rStep : ℤ)))

private def tLtRemQ (lhs : SymTerm) : SymTerm :=
  .app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) lhs tRemQ)

private def tOrLtRemQ7 (lhs : SymTerm) : SymTerm :=
  .app1 .pnot
    (.app2 (.pbin .or)
      (.app2 (.setp .ne ⟨.s, .w32⟩)
        (.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 7))
        (.const 0))
      (.app2 (.setp .ge ⟨.s, .w32⟩) lhs tRemQ))

private def colMask (earlyMask : Bool) : ℕ :=
  if earlyMask then 536870904 else 4294967288

private def tCol0 (earlyMask : Bool) : SymTerm :=
  .app2 (.shl ⟨.b, .w32⟩)
    (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.sreg .tidX))
      (.app2 (.ibin .and ⟨.b, .w32⟩) tTid8Adj (.const (colMask earlyMask : ℤ))))
    (.const 3)

private def lseEarlyAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 160 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app1 (.cvt true .w32 true .w64 .w64)
          (.app3 (.madLo ⟨.s, .w32⟩) tBH (.var (.param 180 .w32)) tCx64))
        (.app1 (.cvt true .w32 true .w64 .w64) tRowEarly))
      (.const 2))

private def addB64 (a : SymTerm) (c : ℤ) : SymTerm :=
  .app2 (.ibin .add ⟨.b, .w64⟩) a (.const c)

private def lseEarlyStepAddr (rStep : Nat) : SymTerm :=
  if rStep == 0 then lseEarlyAddr
  else addB64 lseEarlyAddr (64 * (rStep : ℤ))

private def oRow64 (rStep : Nat) : SymTerm :=
  let base := .app1 (.cvt true .w32 true .w64 .w64) tRowEarly
  if rStep == 0 then base
  else .app2 (.ibin .add ⟨.s, .w64⟩) base (.const (16 * (rStep : ℤ)))

private def oBaseAddr (earlyMask : Bool) (rStep : Nat) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 112 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩)
            (.app2 (.ibin .add ⟨.s, .w64⟩)
              (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 136 .w64))
                (.app1 (.cvt true .w32 true .w64 .w64) tCx64))
              (.app1 (.cvt true .w32 true .w64 .w64) (tCol0 earlyMask)))
            (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 128 .w64))
              (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidY)))))
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 144 .w64))
            (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidZ)))))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 136 .w64)) (oRow64 rStep)))
      (.const 1))

private def oAddr (earlyMask : Bool) (rStep : Nat) (colHalf : Bool) : SymTerm :=
  if colHalf then addB64 (oBaseAddr earlyMask rStep) 128
  else oBaseAddr earlyMask rStep

private def pcHeadEq (pc : List SymTerm) (g : SymTerm) : Bool :=
  match pc with
  | h :: _ => symTermEq h g
  | [] => false

private def expectedO (pc : List SymTerm) (a : SymTerm) (em : Bool) : Bool :=
  (List.range 4).any fun r =>
    let useCvt := em && (r != 0)
    pcHeadEq pc (tLtRemQ (tRow8Off useCvt r)) &&
      (symTermEq a (oAddr em r false) || symTermEq a (oAddr em r true))

private def expectedLseEarly (pc : List SymTerm) (a : SymTerm) : Bool :=
  (List.range 4).any fun r =>
    pcHeadEq pc (tOrLtRemQ7 (tRow8Off true r)) && symTermEq a (lseEarlyStepAddr r)

private def expectedOp (op : SymTmaOp) : Bool :=
  match op with
  | .memStore _ pc a .w32 1 =>
    (pcHeadEq pc (tLtRemQ tRowNorm) && symTermEq a lseNormAddr) ||
    (pcHeadEq pc (tLtRemQ (.app2 (.ibin .add ⟨.s, .w32⟩) tRowNorm (.const 8))) &&
      symTermEq a (addB64 lseNormAddr 32)) ||
    expectedLseEarly pc a
  | .memStore _ pc a .w64 2 => expectedO pc a false || expectedO pc a true
  | _ => false

private def checkFp : Bool :=
  match fpExecStmtT (stmtAsyncDsts body) [] fixedAssumes .empty [] body with
  | some out => out.loops.isEmpty && out.ops.all expectedOp
  | none => false

set_option maxHeartbeats 16000000 in
private theorem checkFp_eq : checkFp = true := by rfl

private theorem pcHeadEq_mem {pc : List SymTerm} {g : SymTerm} (h : pcHeadEq pc g = true) :
    g ∈ pc := by
  cases pc with
  | nil => cases h
  | cons hd tl =>
    dsimp only [pcHeadEq] at h
    rw [symTermEq_iff] at h
    subst h
    exact List.Mem.head _

private theorem expectedO_spec {pc : List SymTerm} {a : SymTerm} {em : Bool}
    (h : expectedO pc a em = true) :
    ∃ rStep cHalf useCvt, rStep < 4 ∧ tLtRemQ (tRow8Off useCvt rStep) ∈ pc ∧ a = oAddr em rStep cHalf := by
  dsimp only [expectedO] at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr_mem, hr_eq⟩ := h
  rw [List.mem_range] at hr_mem
  simp only [Bool.and_eq_true, Bool.or_eq_true, symTermEq_iff] at hr_eq
  rcases hr_eq with ⟨hpc, rfl | rfl⟩
  · exact ⟨r, false, em && (r != 0), hr_mem, pcHeadEq_mem hpc, rfl⟩
  · exact ⟨r, true, em && (r != 0), hr_mem, pcHeadEq_mem hpc, rfl⟩

private theorem expectedLseEarly_spec {pc : List SymTerm} {a : SymTerm}
    (h : expectedLseEarly pc a = true) :
    ∃ rStep, rStep < 4 ∧ tOrLtRemQ7 (tRow8Off true rStep) ∈ pc ∧ a = lseEarlyStepAddr rStep := by
  dsimp only [expectedLseEarly] at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr_mem, hr_eq⟩ := h
  rw [List.mem_range] at hr_mem
  simp only [Bool.and_eq_true, symTermEq_iff] at hr_eq
  exact ⟨r, hr_mem, pcHeadEq_mem hr_eq.1, hr_eq.2⟩

private theorem fpExec_spec :
    ∃ out, fpExecStmtT (stmtAsyncDsts body) [] fixedAssumes .empty [] body = some out ∧
      out.loops = [] ∧
      ∀ op ∈ out.ops,
        (∃ s pc, tLtRemQ tRowNorm ∈ pc ∧ op = .memStore s pc lseNormAddr .w32 1) ∨
        (∃ s pc, tLtRemQ (.app2 (.ibin .add ⟨.s, .w32⟩) tRowNorm (.const 8)) ∈ pc ∧
          op = .memStore s pc (addB64 lseNormAddr 32) .w32 1) ∨
        (∃ s pc rStep, rStep < 4 ∧ tOrLtRemQ7 (tRow8Off true rStep) ∈ pc ∧
          op = .memStore s pc (lseEarlyStepAddr rStep) .w32 1) ∨
        (∃ s pc em rStep cHalf useCvt, rStep < 4 ∧ tLtRemQ (tRow8Off useCvt rStep) ∈ pc ∧
          op = .memStore s pc (oAddr em rStep cHalf) .w64 2) := by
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
        cases w with
        | w32 =>
          cases cnt with
          | zero => cases h1
          | succ c1 =>
            cases c1 with
            | succ _ => cases h1
            | zero =>
              dsimp only [expectedOp] at h1
              simp only [Bool.or_eq_true] at h1
              rcases h1 with (h1 | h2) | h3
              · simp only [Bool.and_eq_true, symTermEq_iff] at h1
                exact Or.inl ⟨s, pc, pcHeadEq_mem h1.1, h1.2 ▸ rfl⟩
              · simp only [Bool.and_eq_true, symTermEq_iff] at h2
                exact Or.inr (Or.inl ⟨s, pc, pcHeadEq_mem h2.1, h2.2 ▸ rfl⟩)
              · obtain ⟨rStep, hr, hpc, rfl⟩ := expectedLseEarly_spec h3
                exact Or.inr (Or.inr (Or.inl ⟨s, pc, rStep, hr, hpc, rfl⟩))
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
                simp only [Bool.or_eq_true] at h1
                rcases h1 with hf | ht
                · obtain ⟨rStep, cHalf, useCvt, hr, hpc, rfl⟩ := expectedO_spec hf
                  exact Or.inr (Or.inr (Or.inr ⟨s, pc, false, rStep, cHalf, useCvt, hr, hpc, rfl⟩))
                · obtain ⟨rStep, cHalf, useCvt, hr, hpc, rfl⟩ := expectedO_spec ht
                  exact Or.inr (Or.inr (Or.inr ⟨s, pc, true, rStep, cHalf, useCvt, hr, hpc, rfl⟩))
        | _ => cases h1

/-! ## 2. Pure `SymTerm` Evaluation & Modular Arithmetic Helpers -/

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Faithful fixed-Q, unswapped safe domain (`cu_seqlens_q = 0`, `seqlenq_ngroups_swapped = 0`,
and `B * H * seqlen_q < 2^31`) avoiding upstream Issues #3004 and #3096/#3162. -/
def SafeSplitKv (L : Launch 𝕜) (sz : Sizes) : Prop :=
  paramInt L 224 .w64 = 0 ∧
  paramInt L 465 .w8 = 0 ∧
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

private theorem evalInt_shrS32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ} {k : ℕ}
    (hk : k < 32) (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M (.app2 (.shr ⟨.s, .w32⟩) a (.const (k : ℤ))) = some (x / 2 ^ k) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  have sx : toSigned .w32 x = x := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have hnat : (k : ℤ).toNat = k := Int.toNat_natCast k
  have hmin : min k 32 = k := Nat.min_eq_left (by omega)
  have hdiv_nn : 0 ≤ x / 2 ^ k := Int.ediv_nonneg hx0 (by positivity)
  have hdiv_le : x / 2 ^ k ≤ x := Int.ediv_le_self (2 ^ k) hx0
  simp only [sx, hnat, hmin, Int.shiftRight_eq_div_pow]
  exact Int.emod_eq_of_lt hdiv_nn (by omega)

private theorem evalInt_shrU32_zero {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {k : ℕ}
    (hk : k < 32) (ha : evalInt env M a = some 0) :
    evalInt env M (.app2 (.shr ⟨.u, .w32⟩) a (.const (k : ℤ))) = some 0 := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  simp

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

private theorem evalInt_cvt_u64_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) :
    evalInt env M (.app1 (.cvt false .w64 false .w32 .w32) a) = some x := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
    Option.map_some, Option.some.injEq]
  have hx64 : x % 2 ^ Width.w64.bits = x := Int.emod_eq_of_lt hx0 (by simp only [Width.bits]; omega)
  simp only [hx64, Bool.false_eq_true, false_and, ↓reduceIte]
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

private theorem evalInt_setp_ge_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31) :
    evalInt env M (.app2 (.setp .ge ⟨.s, .w32⟩) a b) = some (if y ≤ x then 1 else 0) := by
  dsimp only [evalInt, SymTerm.evalVal]
  have sx : toSigned .w32 x = x := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have sy : toSigned .w32 y = y := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.bits, sx, sy, Cmp.eval, decide_eq_true_eq,
    Option.map_some, Option.some.injEq]

private theorem evalInt_pnot {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) :
    evalInt env M (.app1 .pnot a) = some (1 - x) := by
  dsimp only [evalInt]
  rw [SymTerm.evalVal, evalVal_of_evalInt ha]
  rfl

private theorem evalInt_por_right_one {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some 1) :
    evalInt env M (.app2 (.pbin .or) a b) = some 1 := by
  dsimp only [evalInt]
  rw [SymTerm.evalVal, evalVal_of_evalInt ha, evalVal_of_evalInt hb]
  simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, beq_self_eq_true, Bool.or_true, Option.map_some]

private theorem lt_of_tLtRemQ {env : Var → Option ℤ} {M₀ : Mem 𝕜} {lhs : SymTerm} {rOff rem : ℤ}
    (hpure : isPureSymTerm lhs = true)
    (hlhs : evalInt (fun v => (env v).map Val.int) M₀ lhs = some rOff)
    (hrem : evalInt (fun v => (env v).map Val.int) M₀ tRemQ = some rem)
    (hr0 : 0 ≤ rOff) (hr1 : rOff < 2 ^ 31) (hm0 : 0 ≤ rem) (hm1 : rem < 2 ^ 31)
    {pc : List SymTerm} (hmem : tLtRemQ lhs ∈ pc) (hpc : pcHolds env pc) :
    rOff < rem := by
  have hge := evalInt_setp_ge_s32 hlhs hrem hr0 hr1 hm0 hm1
  have hpure_g : isPureSymTerm (tLtRemQ lhs) = true := by
    dsimp only [tLtRemQ, tRemQ, tCx64, isPureSymTerm]
    simp [hpure, Fn1.isData, Fn2.isData]
  by_contra hle
  have hle' : rem ≤ rOff := by omega
  simp only [hle', ↓reduceIte] at hge
  have hnot : evalInt (fun v => (env v).map Val.int) M₀ (tLtRemQ lhs) = some 0 := by
    simpa [tLtRemQ] using evalInt_pnot hge
  exact hpc (tLtRemQ lhs) hmem (eval_of_evalInt_pure (M₀ := M₀) hpure_g hnot)

private theorem lt_of_tOrLtRemQ7 {env : Var → Option ℤ} {M₀ : Mem 𝕜} {lhs : SymTerm} {tid : ℕ} {rOff rem : ℤ}
    (hpure : isPureSymTerm lhs = true)
    (htid : evalInt (fun v => (env v).map Val.int) M₀ (.var (.sreg .tidX)) = some (tid : ℤ))
    (htid_lt : tid < 128)
    (hlhs : evalInt (fun v => (env v).map Val.int) M₀ lhs = some rOff)
    (hrem : evalInt (fun v => (env v).map Val.int) M₀ tRemQ = some rem)
    (hr0 : 0 ≤ rOff) (hr1 : rOff < 2 ^ 31) (hm0 : 0 ≤ rem) (hm1 : rem < 2 ^ 31)
    {pc : List SymTerm} (hmem : tOrLtRemQ7 lhs ∈ pc) (hpc : pcHolds env pc) :
    rOff < rem := by
  have hge := evalInt_setp_ge_s32 hlhs hrem hr0 hr1 hm0 hm1
  have hand := evalInt_and32_nat (mask := 7) htid (by omega)
  have hm7 : 7 % 2 ^ 32 = 7 := by decide
  rw [hm7] at hand
  change evalInt (fun v => (env v).map Val.int) M₀
      (.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 7)) =
      some ((tid &&& 7 : ℕ) : ℤ) at hand
  have hne7 : evalInt (fun v => (env v).map Val.int) M₀
      (.app2 (.setp .ne ⟨.s, .w32⟩)
        (.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 7))
        (.const 0)) = some (if ((tid &&& 7 : ℕ) : ℤ) ≠ 0 then 1 else 0) := by
    have hlt8 : ((tid &&& 7 : ℕ) : ℤ) < 2 ^ 31 := by
      have : tid &&& 7 ≤ tid := Nat.and_le_left
      omega
    have sx : toSigned .w32 ((tid &&& 7 : ℕ) : ℤ) = ((tid &&& 7 : ℕ) : ℤ) := by
      dsimp [toSigned, Width.bits]; split_ifs <;> omega
    have s0 : toSigned .w32 0 = 0 := by decide
    dsimp only [evalInt]
    rw [SymTerm.evalVal, evalVal_of_evalInt hand]
    simp only [Option.bind_eq_bind, SymTerm.evalVal, Option.bind_some,
      Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
      Fn2.eval, ITy.read, Width.bits, sx, s0, Cmp.eval, decide_eq_true_eq,
      Option.map_some, Option.some.injEq]
  have hpure_g : isPureSymTerm (tOrLtRemQ7 lhs) = true := by
    dsimp only [tOrLtRemQ7, tRemQ, tCx64, isPureSymTerm]
    simp [hpure, Fn1.isData, Fn2.isData]
  by_contra hle
  have hle' : rem ≤ rOff := by omega
  simp only [hle', ↓reduceIte] at hge
  have hor := evalInt_por_right_one hne7 hge
  have hnot : evalInt (fun v => (env v).map Val.int) M₀ (tOrLtRemQ7 lhs) = some 0 := by
    simpa [tOrLtRemQ7] using evalInt_pnot hor
  exact hpc (tOrLtRemQ7 lhs) hmem (eval_of_evalInt_pure (M₀ := M₀) hpure_g hnot)

private theorem signedBits64_diff (x : ℤ) :
    ∃ k : ℤ, x - signedBits .w64 x = k * 2 ^ 64 := by
  dsimp [signedBits, Width.bits]; split_ifs
  · exact ⟨0, by omega⟩
  · exact ⟨1, by omega⟩

private theorem mod64_o_base (p112 p128 p136 p144 cx64 col0 cy cz row0 : ℤ) :
    (p112 + ((((p136 * cx64 % 2 ^ 64 + col0) % 2 ^ 64 + p128 * cy % 2 ^ 64) % 2 ^ 64 +
        p144 * cz % 2 ^ 64) % 2 ^ 64 + p136 * row0 % 2 ^ 64) % 2 ^ 64 * 2 % 2 ^ 64) % 2 ^ 64 =
      (p112 + (cy * signedBits .w64 p128 + (cx64 + row0) * signedBits .w64 p136 +
        cz * signedBits .w64 p144 + col0) * 2) % 2 ^ 64 := by
  obtain ⟨k1, hk1⟩ := signedBits64_diff p128
  obtain ⟨k2, hk2⟩ := signedBits64_diff p136
  obtain ⟨k3, hk3⟩ := signedBits64_diff p144
  have hred : (p112 + ((((p136 * cx64 % 2 ^ 64 + col0) % 2 ^ 64 + p128 * cy % 2 ^ 64) % 2 ^ 64 +
        p144 * cz % 2 ^ 64) % 2 ^ 64 + p136 * row0 % 2 ^ 64) % 2 ^ 64 * 2 % 2 ^ 64) % 2 ^ 64 =
      (p112 + (p136 * cx64 + col0 + p128 * cy + p144 * cz + p136 * row0) * 2) % 2 ^ 64 := by
    simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
  rw [hred, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have hdiff :
      p112 + (p136 * cx64 + col0 + p128 * cy + p144 * cz + p136 * row0) * 2 -
        (p112 + (cy * signedBits .w64 p128 + (cx64 + row0) * signedBits .w64 p136 +
          cz * signedBits .w64 p144 + col0) * 2) =
      (2 * cy * k1 + 2 * (cx64 + row0) * k2 + 2 * cz * k3) * 2 ^ 64 := by
    linear_combination (2 * cy) * hk1 + (2 * (cx64 + row0)) * hk2 + (2 * cz) * hk3
  rw [hdiff]; exact Int.mul_emod_left _ _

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
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) (hSafe : SafeSplitKv L sz)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  have p96  := cuda_param_facts hC "params.h" 96 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p112 := cuda_param_facts hC "params.o_ptr" 112 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
  have p128 := cuda_param_facts hC "params.o_batch_stride" 128 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have p136 := cuda_param_facts hC "params.o_row_stride" 136 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have p144 := cuda_param_facts hC "params.o_head_stride" 144 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have p160 := cuda_param_facts hC "params.softmax_lse_ptr" 160 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
  have p180 := cuda_param_facts hC "params.seqlen_q" 180 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p188 := cuda_param_facts hC "params.seqlen_knew" 188 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p224 := cuda_param_facts hC "params.cu_seqlens_q" 224 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h)
  have p264 := cuda_param_facts hC "params.knew_ptr" 264 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
  have p464 := cuda_param_facts hC "params.unpadded_lse" 464 .bool .w8 rfl rfl (fun _ h => nomatch h)
  have p465 := cuda_param_facts hC "params.seqlenq_ngroups_swapped" 465 .bool .w8 rfl rfl (fun _ h => nomatch h)
  have h224_0 : MemRead.intAt? L.param 224 .w64 = some 0 := hSafe.1 ▸ p224.2.1
  have h465_0 : MemRead.intAt? L.param 465 .w8 = some 0 := hSafe.2.1 ▸ p465.2.1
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
  have c48 := hLow _ (List.mem_of_getElem? (i := 48) rfl)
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
    h176, p96.2.1, h192, p180.2.1, p188.2.1, p264.2.1]
    at c17 c18 c21 c35 c37 c56 c77
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    h224_0, p464.2.1, h465_0] at c48
  have c18' : signedBits .w32 (paramInt L 96 .w32) = (sz.Hk * sz.G : ℤ) := by push_cast at c18 ⊢; exact c18
  obtain ⟨h_h_31, h_h_eq⟩ := signedBits_eq_of_nonneg p96.2.2.1 p96.2.2.2 (by positivity) c18'
  simp only [Width.bits, Nat.reduceSub] at h_h_31
  rw [h_h_eq] at h_h_31
  have h464_0 : paramInt L 464 .w8 = 0 := by
    by_contra hne
    simp only [hne, ↓reduceIte, not_false_eq_true, ne_eq, not_true_eq_false] at c48
    simp at c48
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
    hp264_0   := c37.1 ▸ p264.2.1
    hp464_0   := h464_0 ▸ p464.2.1
    hp465_0   := h465_0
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
    have := F.h_h.2; rw [F.h_h.1]; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hsb180 : signedBits .w32 (paramInt L 180 .w32) = (sz.seqlen_q b : ℤ) := by
    have hbnd := F.hp180_bnd (Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt)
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

/-! ## 4. Exact Symbolic Address & Row-Guard Evaluation for All 22 Stores -/

set_option maxHeartbeats 800000 in
private theorem eval_all_ops {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) (hSafe : SafeSplitKv L sz)
    (cid : Dim3) (tid : Nat)
    (hcx : cid.x < L.nctaid.x) (hcy : cid.y < L.nctaid.y) (hcz : cid.z < L.nctaid.z)
    (htid : tid < 128) (env : Var → Option ℤ)
    (hecx : env (.sreg .ctaidX) = some (cid.x : ℤ))
    (hecy : env (.sreg .ctaidY) = some (cid.y : ℤ))
    (hecz : env (.sreg .ctaidZ) = some (cid.z : ℤ))
    (hetid : env (.sreg .tidX) = some (tid : ℤ))
    (hp96  : env (.param 96  .w32) = some (paramInt L 96  .w32))
    (hp112 : env (.param 112 .w64) = some (paramInt L 112 .w64))
    (hp128 : env (.param 128 .w64) = some (paramInt L 128 .w64))
    (hp136 : env (.param 136 .w64) = some (paramInt L 136 .w64))
    (hp144 : env (.param 144 .w64) = some (paramInt L 144 .w64))
    (hp160 : env (.param 160 .w64) = some (paramInt L 160 .w64))
    (hp180 : env (.param 180 .w32) = some (paramInt L 180 .w32))
    (hp224 : env (.param 224 .w64) = some 0)
    (hp264 : env (.param 264 .w64) = some 0)
    (hp464 : env (.param 464 .w8) = some 0)
    (hp465 : env (.param 465 .w8) = some 0) :
    have hcy_b : cid.y < sz.B := F.hgy ▸ hcy
    let Lq : ℤ := (sz.seqlen_q ⟨cid.y, hcy_b⟩ : ℤ)
    let bh : ℤ := (cid.y : ℤ) * (sz.Hk * sz.G : ℤ) + (cid.z : ℤ)
    (∀ p ∈ fixedAssumes, p.1.eval env = some (if p.2 then 1 else 0)) ∧
    (∀ pc, tLtRemQ tRowNorm ∈ pc → pcHolds env pc →
      cid.x * 64 + ((tid / 32) * 16 + (tid % 32) / 4) < sz.seqlen_q ⟨cid.y, hcy_b⟩) ∧
    (∀ pc, tLtRemQ (.app2 (.ibin .add ⟨.s, .w32⟩) tRowNorm (.const 8)) ∈ pc → pcHolds env pc →
      cid.x * 64 + ((tid / 32) * 16 + (tid % 32) / 4 + 8) < sz.seqlen_q ⟨cid.y, hcy_b⟩) ∧
    (∀ pc useCvt rStep, rStep < 4 → tLtRemQ (tRow8Off useCvt rStep) ∈ pc → pcHolds env pc →
      cid.x * 64 + (tid / 8 + 16 * rStep) < sz.seqlen_q ⟨cid.y, hcy_b⟩) ∧
    (∀ pc rStep, rStep < 4 → tOrLtRemQ7 (tRow8Off true rStep) ∈ pc → pcHolds env pc →
      cid.x * 64 + (tid / 8 + 16 * rStep) < sz.seqlen_q ⟨cid.y, hcy_b⟩) ∧
    lseNormAddr.eval env = some ((paramInt L 160 .w64 +
      (bh * Lq + ((cid.x * 64 + ((tid / 32) * 16 + (tid % 32) / 4) : ℕ) : ℤ)) * 4) % 2 ^ 64) ∧
    (addB64 lseNormAddr 32).eval env = some ((paramInt L 160 .w64 +
      (bh * Lq + ((cid.x * 64 + ((tid / 32) * 16 + (tid % 32) / 4 + 8) : ℕ) : ℤ)) * 4) % 2 ^ 64) ∧
    (∀ rStep < 4, (lseEarlyStepAddr rStep).eval env = some ((paramInt L 160 .w64 +
      (bh * Lq + ((cid.x * 64 + (tid / 8 + 16 * rStep) : ℕ) : ℤ)) * 4) % 2 ^ 64)) ∧
    (∀ (em : Bool) (rStep : Nat) (cHalf : Bool), rStep < 4 →
      (oAddr em rStep cHalf).eval env = some ((paramInt L 112 .w64 +
        ((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
         ((cid.x * 64 + (tid / 8 + 16 * rStep) : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
         (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
         (((tid % 8) * 8 + (if cHalf then 64 else 0) : ℕ) : ℤ)) * 2) % 2 ^ 64)) := by
  intro hcy_b Lq bh
  set ev : Var → Option (Val 𝕜) := fun v => (env v).map Val.int
  have hBpos : 0 < sz.B := Nat.lt_of_le_of_lt (Nat.zero_le _) hcy_b
  have h180_bnd := F.hp180_bnd hBpos
  have h180_eq : paramInt L 180 .w32 = Lq := (F.hseq_eq ⟨cid.y, hcy_b⟩).symm
  have hsb180 : signedBits .w32 (paramInt L 180 .w32) = Lq := by
    rw [← h180_eq]; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hcx64_lt : (cid.x : ℤ) * 64 < Lq := by
    have hgx := F.hgx
    rw [hsb180] at hgx
    have htdiv : (Lq + 64 - 1).tdiv 64 = (Lq + 63) / 64 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; ring_nf
    rw [htdiv] at hgx
    have hcx_lt : (cid.x : ℤ) < (Lq + 63) / 64 := by omega
    omega
  have hcz_h : cid.z < sz.Hk * sz.G := F.hgz ▸ hcz
  have hH_nn : (0 : ℤ) ≤ (sz.Hk * sz.G : ℤ) := by positivity
  have hbh_nn : 0 ≤ bh := by dsimp only [bh]; positivity
  have hbh_lt : bh + 1 ≤ (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) := by
    dsimp only [bh]
    have h1 : (cid.y : ℤ) + 1 ≤ (sz.B : ℤ) := by omega
    have h2 : (cid.z : ℤ) + 1 ≤ (sz.Hk * sz.G : ℤ) := by exact_mod_cast hcz_h
    nlinarith
  have hSafe' : (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) * Lq < 2 ^ 31 := by
    have hS3 := hSafe.2.2
    rw [h180_eq] at hS3
    exact hS3
  have hLq_pos : 0 < Lq := by omega
  have hbh_lt31 : bh < 2 ^ 31 := by nlinarith
  have hbhLq_lt : bh * Lq + (cid.x : ℤ) * 64 < 2 ^ 31 := by
    have h1 : bh * Lq + (cid.x : ℤ) * 64 < (bh + 1) * Lq := by nlinarith
    have h2 : (bh + 1) * Lq ≤ (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) * Lq :=
      mul_le_mul_of_nonneg_right hbh_lt (le_of_lt hLq_pos)
    nlinarith
  have hbhLq_nn : 0 ≤ bh * Lq := mul_nonneg hbh_nn (le_of_lt hLq_pos)
  -- 1. Branch assumptions
  have hass : ∀ p ∈ fixedAssumes, p.1.eval env = some (if p.2 then 1 else 0) := by
    intro p hp
    simp only [fixedAssumes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact evalInt_eq64_zero (M := M₀) hp224
    · exact evalInt_eq64_zero (M := M₀) hp264
    · exact evalInt_eq8_zero (M := M₀) hp464
    · exact evalInt_eq8_zero (M := M₀) hp465
  -- 2. Base variable evals
  have hv_cx : evalInt ev M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := evalInt_var hecx
  have hv_cy : evalInt ev M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := evalInt_var hecy
  have hv_cz : evalInt ev M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := evalInt_var hecz
  have hv_tid : evalInt ev M₀ (.var (.sreg .tidX)) = some (tid : ℤ) := evalInt_var hetid
  have hv_96 : evalInt ev M₀ (.var (.param 96 .w32)) = some (sz.Hk * sz.G : ℤ) := by
    rw [← F.h_h.1]; exact evalInt_var hp96
  have hv_112 : evalInt ev M₀ (.var (.param 112 .w64)) = some (paramInt L 112 .w64) := evalInt_var hp112
  have hv_128 : evalInt ev M₀ (.var (.param 128 .w64)) = some (paramInt L 128 .w64) := evalInt_var hp128
  have hv_136 : evalInt ev M₀ (.var (.param 136 .w64)) = some (paramInt L 136 .w64) := evalInt_var hp136
  have hv_144 : evalInt ev M₀ (.var (.param 144 .w64)) = some (paramInt L 144 .w64) := evalInt_var hp144
  have hv_160 : evalInt ev M₀ (.var (.param 160 .w64)) = some (paramInt L 160 .w64) := evalInt_var hp160
  have hv_180 : evalInt ev M₀ (.var (.param 180 .w32)) = some Lq := by
    rw [← h180_eq]; exact evalInt_var hp180
  -- 3. Shared subterms
  have hcx64_ev : evalInt ev M₀ tCx64 = some ((cid.x : ℤ) * 64) :=
    evalInt_shl32 (k := 6) (by decide) hv_cx (Nat.cast_nonneg _) (by change (cid.x : ℤ) * 64 < 2 ^ 31; omega)
  have hremQ_ev : evalInt ev M₀ tRemQ = some (Lq - (cid.x : ℤ) * 64) :=
    evalInt_sub32 hv_180 hcx64_ev (by omega) (by omega)
  have hbh_ev : evalInt ev M₀ tBH = some bh := by
    have h := evalInt_madLo32 hv_96 hv_cy hv_cz (by nlinarith) (by nlinarith)
    have hcomm : (sz.Hk * sz.G : ℤ) * (cid.y : ℤ) + (cid.z : ℤ) = bh := by dsimp only [bh]; ring
    rwa [hcomm] at h
  have hbhLq_mul : evalInt ev M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) tBH (.var (.param 180 .w32))) =
      some (bh * Lq) := evalInt_mulLo32 hbh_ev hv_180 hbhLq_nn (by omega)
  have hbhLq_add : evalInt ev M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
      (.app2 (.ibin .mulLo ⟨.s, .w32⟩) tBH (.var (.param 180 .w32))) tCx64) =
      some (bh * Lq + (cid.x : ℤ) * 64) :=
    evalInt_add32 hbhLq_mul hcx64_ev (by omega) hbhLq_lt
  have hbhLq_mad : evalInt ev M₀ (.app3 (.madLo ⟨.s, .w32⟩) tBH (.var (.param 180 .w32)) tCx64) =
      some (bh * Lq + (cid.x : ℤ) * 64) :=
    evalInt_madLo32 hbh_ev hv_180 hcx64_ev (by omega) hbhLq_lt
  -- 4. Thread-index subterms
  have htid_s31 : evalInt ev M₀ (.app2 (.shr ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 31)) = some 0 := by
    have h := evalInt_shrS32 (k := 31) (by decide) hv_tid (Nat.cast_nonneg _) (by omega)
    have hz : (tid : ℤ) / 2 ^ 31 = 0 := Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by omega)
    rwa [hz] at h
  have htid32adj : evalInt ev M₀ tTid32Adj = some (tid : ℤ) := by
    have hu := evalInt_shrU32_zero (k := 27) (by decide) htid_s31
    have h := evalInt_add32 hv_tid hu (by omega) (by omega)
    simpa [tTid32Adj] using h
  have hwarp : evalInt ev M₀ tWarp = some ((tid / 32 : ℕ) : ℤ) := by
    have h := evalInt_shrS32 (k := 5) (by decide) htid32adj (Nat.cast_nonneg _) (by omega)
    have hdiv : (tid : ℤ) / 2 ^ 5 = ((tid / 32 : ℕ) : ℤ) := by
      rw [show (2 ^ 5 : ℤ) = ((32 : ℕ) : ℤ) by decide, ← Int.natCast_ediv]
    rwa [hdiv] at h
  have hwarp_s31 : evalInt ev M₀ (.app2 (.shr ⟨.s, .w32⟩) tWarp (.const 31)) = some 0 := by
    have h := evalInt_shrS32 (k := 31) (by decide) hwarp (Nat.cast_nonneg _) (by omega)
    have hz : ((tid / 32 : ℕ) : ℤ) / 2 ^ 31 = 0 := Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by omega)
    rwa [hz] at h
  have hwarp_mod4 : evalInt ev M₀ tWarpMod4 = some ((tid / 32 : ℕ) : ℤ) := by
    have hu := evalInt_shrU32_zero (k := 30) (by decide) hwarp_s31
    have hadd := evalInt_add32 hwarp hu (by omega) (by omega)
    have hadd' : evalInt ev M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) tWarp
        (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tWarp (.const 31)) (.const 30))) =
        some ((tid / 32 : ℕ) : ℤ) := by simpa using hadd
    have hand := evalInt_and32_nat (mask := 268435452) hadd' (by omega)
    have hz : ((tid / 32) &&& (268435452 % 2 ^ 32)) = 0 := by
      have : ∀ w < 4, (w &&& (268435452 % 2 ^ 32)) = 0 := by decide
      exact this (tid / 32) (by omega)
    rw [hz] at hand
    have hsub := evalInt_sub32 hwarp hand (by omega) (by omega)
    simpa [tWarpMod4] using hsub
  have hlane : evalInt ev M₀ tLane = some ((tid % 32 : ℕ) : ℤ) := by
    have hand := evalInt_and32_nat (mask := 4294967264) htid32adj (by omega)
    have hmask : (tid &&& (4294967264 % 2 ^ 32)) = (tid / 32) * 32 := by
      have : ∀ t < 128, (t &&& (4294967264 % 2 ^ 32)) = (t / 32) * 32 := by decide
      exact this tid htid
    rw [hmask] at hand
    have hsub := evalInt_sub32 hv_tid hand (by omega) (by omega)
    have hrem : (tid : ℤ) - (((tid / 32) * 32 : ℕ) : ℤ) = ((tid % 32 : ℕ) : ℤ) := by omega
    rwa [hrem] at hsub
  have hlane_s31 : evalInt ev M₀ (.app2 (.shr ⟨.s, .w32⟩) tLane (.const 31)) = some 0 := by
    have h := evalInt_shrS32 (k := 31) (by decide) hlane (Nat.cast_nonneg _) (by omega)
    have hz : ((tid % 32 : ℕ) : ℤ) / 2 ^ 31 = 0 := Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by omega)
    rwa [hz] at h
  have hlane_div4 : evalInt ev M₀ tLaneDiv4 = some (((tid % 32) / 4 : ℕ) : ℤ) := by
    have hu := evalInt_shrU32_zero (k := 30) (by decide) hlane_s31
    have hadd := evalInt_add32 hlane hu (by omega) (by omega)
    have hadd' : evalInt ev M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) tLane
        (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tLane (.const 31)) (.const 30))) =
        some ((tid % 32 : ℕ) : ℤ) := by simpa using hadd
    have hshr := evalInt_shrS32 (k := 2) (by decide) hadd' (Nat.cast_nonneg _) (by omega)
    have hdiv : ((tid % 32 : ℕ) : ℤ) / 2 ^ 2 = (((tid % 32) / 4 : ℕ) : ℤ) := by
      rw [show (2 ^ 2 : ℤ) = ((4 : ℕ) : ℤ) by decide, ← Int.natCast_ediv]
    rwa [hdiv] at hshr
  have hrowNorm : evalInt ev M₀ tRowNorm = some (((tid / 32) * 16 + (tid % 32) / 4 : ℕ) : ℤ) := by
    have hshl := evalInt_shl32 (k := 4) (by decide) hwarp_mod4 (Nat.cast_nonneg _) (by omega)
    have hadd := evalInt_add32 hshl hlane_div4 (by omega) (by omega)
    have heq : ((tid / 32 : ℕ) : ℤ) * 2 ^ 4 + (((tid % 32) / 4 : ℕ) : ℤ) =
        (((tid / 32) * 16 + (tid % 32) / 4 : ℕ) : ℤ) := by push_cast; ring
    rwa [heq] at hadd
  have hrowNorm8 : evalInt ev M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) tRowNorm (.const 8)) =
      some (((tid / 32) * 16 + (tid % 32) / 4 + 8 : ℕ) : ℤ) := by
    have h := evalInt_add32 hrowNorm (rfl : evalInt ev M₀ (.const 8) = some 8) (by omega) (by omega)
    simpa [Nat.cast_add] using h
  have htid8adj : evalInt ev M₀ tTid8Adj = some (tid : ℤ) := by
    have hu := evalInt_shrU32_zero (k := 29) (by decide) htid_s31
    have h := evalInt_add32 hv_tid hu (by omega) (by omega)
    simpa [tTid8Adj] using h
  have hrowEarly : evalInt ev M₀ tRowEarly = some ((tid / 8 : ℕ) : ℤ) := by
    have h := evalInt_shrS32 (k := 3) (by decide) htid8adj (Nat.cast_nonneg _) (by omega)
    have hdiv : (tid : ℤ) / 2 ^ 3 = ((tid / 8 : ℕ) : ℤ) := by
      rw [show (2 ^ 3 : ℤ) = ((8 : ℕ) : ℤ) by decide, ← Int.natCast_ediv]
    rwa [hdiv] at h
  have hrowEarly64 : evalInt ev M₀ (.app1 (.cvt true .w32 true .w64 .w64) tRowEarly) =
      some ((tid / 8 : ℕ) : ℤ) :=
    evalInt_cvt_s32_s64 hrowEarly (Nat.cast_nonneg _) (by omega)
  have hrowEarlyCvt : evalInt ev M₀ tRowEarlyCvt = some ((tid / 8 : ℕ) : ℤ) :=
    evalInt_cvt_u64_u32 hrowEarly64 (Nat.cast_nonneg _) (by omega)
  have hrow8Off : ∀ useCvt rStep, rStep < 4 →
      isPureSymTerm (tRow8Off useCvt rStep) = true ∧
      evalInt ev M₀ (tRow8Off useCvt rStep) = some ((tid / 8 + 16 * rStep : ℕ) : ℤ) := by
    intro useCvt rStep hrStep
    have hbase_pure : isPureSymTerm (if useCvt then tRowEarlyCvt else tRowEarly) = true := by
      cases useCvt <;> rfl
    have hbase_ev : evalInt ev M₀ (if useCvt then tRowEarlyCvt else tRowEarly) = some ((tid / 8 : ℕ) : ℤ) := by
      cases useCvt
      · exact hrowEarly
      · exact hrowEarlyCvt
    cases rStep with
    | zero =>
      dsimp only [tRow8Off, beq_self_eq_true, ↓reduceIte]
      exact ⟨hbase_pure, by simpa using hbase_ev⟩
    | succ r =>
      dsimp only [tRow8Off, Nat.succ_eq_add_one]
      have hne : ((r + 1 == 0) : Bool) = false := beq_eq_false_iff_ne.mpr (Nat.succ_ne_zero r)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by dsimp only [isPureSymTerm]; simp [hbase_pure, Fn2.isData], ?_⟩
      have h := evalInt_add32 hbase_ev (rfl : evalInt ev M₀ (.const (16 * ((r + 1 : Nat) : ℤ))) = some _)
        (by omega) (by omega)
      simpa [Nat.cast_add, Nat.cast_mul] using h
  -- 5. Row-bound guards
  have hgd_norm : ∀ pc, tLtRemQ tRowNorm ∈ pc → pcHolds env pc →
      cid.x * 64 + ((tid / 32) * 16 + (tid % 32) / 4) < sz.seqlen_q ⟨cid.y, hcy_b⟩ := by
    intro pc hmem hpc
    have hlt := lt_of_tLtRemQ (M₀ := M₀) (by rfl) hrowNorm hremQ_ev
      (Nat.cast_nonneg _) (by omega) (by omega) (by omega) hmem hpc
    have hLq_nat : (sz.seqlen_q ⟨cid.y, hcy_b⟩ : ℤ) = Lq := rfl
    omega
  have hgd_norm8 : ∀ pc, tLtRemQ (.app2 (.ibin .add ⟨.s, .w32⟩) tRowNorm (.const 8)) ∈ pc → pcHolds env pc →
      cid.x * 64 + ((tid / 32) * 16 + (tid % 32) / 4 + 8) < sz.seqlen_q ⟨cid.y, hcy_b⟩ := by
    intro pc hmem hpc
    have hlt := lt_of_tLtRemQ (M₀ := M₀) (by rfl) hrowNorm8 hremQ_ev
      (Nat.cast_nonneg _) (by omega) (by omega) (by omega) hmem hpc
    have hLq_nat : (sz.seqlen_q ⟨cid.y, hcy_b⟩ : ℤ) = Lq := rfl
    omega
  have hgd_r8 : ∀ pc useCvt rStep, rStep < 4 → tLtRemQ (tRow8Off useCvt rStep) ∈ pc → pcHolds env pc →
      cid.x * 64 + (tid / 8 + 16 * rStep) < sz.seqlen_q ⟨cid.y, hcy_b⟩ := by
    intro pc useCvt rStep hrStep hmem hpc
    obtain ⟨hpure, hevR⟩ := hrow8Off useCvt rStep hrStep
    have hlt := lt_of_tLtRemQ (M₀ := M₀) hpure hevR hremQ_ev
      (Nat.cast_nonneg _) (by omega) (by omega) (by omega) hmem hpc
    have hLq_nat : (sz.seqlen_q ⟨cid.y, hcy_b⟩ : ℤ) = Lq := rfl
    omega
  have hgd_or8 : ∀ pc rStep, rStep < 4 → tOrLtRemQ7 (tRow8Off true rStep) ∈ pc → pcHolds env pc →
      cid.x * 64 + (tid / 8 + 16 * rStep) < sz.seqlen_q ⟨cid.y, hcy_b⟩ := by
    intro pc rStep hrStep hmem hpc
    obtain ⟨hpure, hevR⟩ := hrow8Off true rStep hrStep
    have hlt := lt_of_tOrLtRemQ7 (M₀ := M₀) hpure hv_tid htid hevR hremQ_ev
      (Nat.cast_nonneg _) (by omega) (by omega) (by omega) hmem hpc
    have hLq_nat : (sz.seqlen_q ⟨cid.y, hcy_b⟩ : ℤ) = Lq := rfl
    omega
  -- 6. Address evaluations
  have hlseNorm_ev : evalInt ev M₀ lseNormAddr = some ((paramInt L 160 .w64 +
      (bh * Lq + ((cid.x * 64 + ((tid / 32) * 16 + (tid % 32) / 4) : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    have hbase64 := evalInt_cvt_s32_s64 hbhLq_add (by omega) hbhLq_lt
    have hr64 := evalInt_cvt_s32_s64 hrowNorm (Nat.cast_nonneg _) (by omega)
    have hadd := evalInt_add64 (bas := .s) hbase64 hr64
    have hadd' : evalInt ev M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app1 (.cvt true .w32 true .w64 .w64)
          (.app2 (.ibin .add ⟨.s, .w32⟩)
            (.app2 (.ibin .mulLo ⟨.s, .w32⟩) tBH (.var (.param 180 .w32))) tCx64))
        (.app1 (.cvt true .w32 true .w64 .w64) tRowNorm)) =
        some (bh * Lq + ((cid.x * 64 + ((tid / 32) * 16 + (tid % 32) / 4) : ℕ) : ℤ)) := by
      rw [hadd, Int.emod_eq_of_lt (by omega) (by omega)]
      congr 1; push_cast; ring
    have hshl := evalInt_shl64 (k := 2) (by decide) hadd'
    have hfin := evalInt_add64 (bas := .s) hv_160 hshl
    dsimp only [lseNormAddr]
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl] at hfin
    rw [hfin]; congr 1
    rw [show (2 ^ 2 : ℤ) = 4 by decide, Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have hlseNorm : lseNormAddr.eval env = some ((paramInt L 160 .w64 +
      (bh * Lq + ((cid.x * 64 + ((tid / 32) * 16 + (tid % 32) / 4) : ℕ) : ℤ)) * 4) % 2 ^ 64) :=
    eval_of_evalInt_pure (by rfl) hlseNorm_ev
  have hlseNorm32 : (addB64 lseNormAddr 32).eval env = some ((paramInt L 160 .w64 +
      (bh * Lq + ((cid.x * 64 + ((tid / 32) * 16 + (tid % 32) / 4 + 8) : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
    have hfin := evalInt_add64 (bas := .b) hlseNorm_ev (rfl : evalInt ev M₀ (.const 32) = some 32)
    dsimp only [addB64]
    rw [hfin]; congr 1
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; push_cast; ring
  have hlseEarly_ev : evalInt ev M₀ lseEarlyAddr = some ((paramInt L 160 .w64 +
      (bh * Lq + ((cid.x * 64 + tid / 8 : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    have hbase64 := evalInt_cvt_s32_s64 hbhLq_mad (by omega) hbhLq_lt
    have hadd := evalInt_add64 (bas := .s) hbase64 hrowEarly64
    have hadd' : evalInt ev M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app1 (.cvt true .w32 true .w64 .w64) (.app3 (.madLo ⟨.s, .w32⟩) tBH (.var (.param 180 .w32)) tCx64))
        (.app1 (.cvt true .w32 true .w64 .w64) tRowEarly)) =
        some (bh * Lq + ((cid.x * 64 + tid / 8 : ℕ) : ℤ)) := by
      rw [hadd, Int.emod_eq_of_lt (by omega) (by omega)]
      congr 1; push_cast; ring
    have hshl := evalInt_shl64 (k := 2) (by decide) hadd'
    have hfin := evalInt_add64 (bas := .s) hv_160 hshl
    dsimp only [lseEarlyAddr]
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl] at hfin
    rw [hfin]; congr 1
    rw [show (2 ^ 2 : ℤ) = 4 by decide, Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have hlseEarlySteps : ∀ rStep < 4, (lseEarlyStepAddr rStep).eval env = some ((paramInt L 160 .w64 +
      (bh * Lq + ((cid.x * 64 + (tid / 8 + 16 * rStep) : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    intro rStep hrStep
    cases rStep with
    | zero =>
      dsimp only [lseEarlyStepAddr, beq_self_eq_true, ↓reduceIte]
      have h := eval_of_evalInt_pure (M₀ := M₀) (by rfl) hlseEarly_ev
      simpa using h
    | succ r =>
      dsimp only [lseEarlyStepAddr, Nat.succ_eq_add_one]
      have hne : ((r + 1 == 0) : Bool) = false := beq_eq_false_iff_ne.mpr (Nat.succ_ne_zero r)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hpure : isPureSymTerm (addB64 lseEarlyAddr (64 * ((r + 1 : Nat) : ℤ))) = true := rfl
      apply eval_of_evalInt_pure (M₀ := M₀) hpure
      have hfin := evalInt_add64 (bas := .b) hlseEarly_ev (rfl : evalInt ev M₀ (.const (64 * ((r + 1 : Nat) : ℤ))) = some _)
      dsimp only [addB64]
      rw [hfin]; congr 1
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; push_cast; ring
  have hoBase_ev : ∀ (em : Bool) (rStep : Nat), rStep < 4 →
      isPureSymTerm (oBaseAddr em rStep) = true ∧
      evalInt ev M₀ (oBaseAddr em rStep) = some ((paramInt L 112 .w64 +
        ((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
         ((cid.x * 64 + (tid / 8 + 16 * rStep) : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
         (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
         (((tid % 8) * 8 : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    intro em rStep hrStep
    have hrow64_ev : isPureSymTerm (oRow64 rStep) = true ∧
        evalInt ev M₀ (oRow64 rStep) = some ((tid / 8 + 16 * rStep : ℕ) : ℤ) := by
      cases rStep with
      | zero =>
        dsimp only [oRow64, beq_self_eq_true, ↓reduceIte]
        exact ⟨rfl, by simpa using hrowEarly64⟩
      | succ r =>
        dsimp only [oRow64, Nat.succ_eq_add_one]
        have hne : ((r + 1 == 0) : Bool) = false := beq_eq_false_iff_ne.mpr (Nat.succ_ne_zero r)
        rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨rfl, ?_⟩
        have h := evalInt_add64 (bas := .s) hrowEarly64 (rfl : evalInt ev M₀ (.const (16 * ((r + 1 : Nat) : ℤ))) = some _)
        rw [h, Int.emod_eq_of_lt (by omega) (by omega)]
        congr 1
    have hcol0_pure : isPureSymTerm (tCol0 em) = true := by
      cases em <;> dsimp only [tCol0, colMask, tTid8Adj] <;> rfl
    have hpure : isPureSymTerm (oBaseAddr em rStep) = true := by
      dsimp only [oBaseAddr, tCx64, isPureSymTerm]
      simp [hcol0_pure, hrow64_ev.1, Fn1.isData, Fn2.isData]
    refine ⟨hpure, ?_⟩
    have hcx64_64 := evalInt_cvt_s32_s64 hcx64_ev (by omega) (by omega)
    have hcy_64 := evalInt_cvt_s32_s64 hv_cy (Nat.cast_nonneg _) (by have := F.h_b_31; omega)
    have hcz_64 := evalInt_cvt_s32_s64 hv_cz (Nat.cast_nonneg _) (by have := F.h_h.2; omega)
    have hcol0 : evalInt ev M₀ (tCol0 em) = some (((tid % 8) * 8 : ℕ) : ℤ) := by
      have hand := evalInt_and32_nat (mask := colMask em) htid8adj (by omega)
      have hmask : (tid &&& (colMask em % 2 ^ 32)) = (tid / 8) * 8 := by
        cases em
        · have : ∀ t < 128, (t &&& (4294967288 % 2 ^ 32)) = (t / 8) * 8 := by decide
          exact this tid htid
        · have : ∀ t < 128, (t &&& (536870904 % 2 ^ 32)) = (t / 8) * 8 := by decide
          exact this tid htid
      rw [hmask] at hand
      have hsub := evalInt_sub32 hv_tid hand (by omega) (by omega)
      have hrem : (tid : ℤ) - (((tid / 8) * 8 : ℕ) : ℤ) = ((tid % 8 : ℕ) : ℤ) := by omega
      rw [hrem] at hsub
      have hshl := evalInt_shl32 (k := 3) (by decide) hsub (Nat.cast_nonneg _) (by omega)
      have heq : ((tid % 8 : ℕ) : ℤ) * 2 ^ 3 = (((tid % 8) * 8 : ℕ) : ℤ) := by push_cast; ring
      rwa [heq] at hshl
    have hcol0_64 := evalInt_cvt_s32_s64 hcol0 (Nat.cast_nonneg _) (by omega)
    have hm1 := evalInt_mulLo64 hv_136 hcx64_64
    have hm2 := evalInt_mulLo64 hv_128 hcy_64
    have hm3 := evalInt_mulLo64 hv_144 hcz_64
    have hm4 := evalInt_mulLo64 hv_136 hrow64_ev.2
    have ha1 := evalInt_add64 (bas := .s) hm1 hcol0_64
    have ha2 := evalInt_add64 (bas := .s) ha1 hm2
    have ha3 := evalInt_add64 (bas := .s) ha2 hm3
    have ha4 := evalInt_add64 (bas := .s) ha3 hm4
    have hshl := evalInt_shl64 (k := 1) (by decide) ha4
    have hfin := evalInt_add64 (bas := .s) hv_112 hshl
    dsimp only [oBaseAddr]
    rw [show ((1 : ℕ) : ℤ) = 1 from rfl] at hfin
    rw [hfin, show (2 ^ 1 : ℤ) = 2 by decide]
    rw [mod64_o_base]
    congr 1
  have hoAll : ∀ (em : Bool) (rStep : Nat) (cHalf : Bool), rStep < 4 →
      (oAddr em rStep cHalf).eval env = some ((paramInt L 112 .w64 +
        ((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
         ((cid.x * 64 + (tid / 8 + 16 * rStep) : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
         (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
         (((tid % 8) * 8 + (if cHalf then 64 else 0) : ℕ) : ℤ)) * 2) % 2 ^ 64) := by
    intro em rStep cHalf hrStep
    obtain ⟨hpure, hevB⟩ := hoBase_ev em rStep hrStep
    cases cHalf with
    | false =>
      dsimp only [oAddr, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact eval_of_evalInt_pure (M₀ := M₀) hpure hevB
    | true =>
      dsimp only [oAddr, ↓reduceIte]
      have hpure' : isPureSymTerm (addB64 (oBaseAddr em rStep) 128) = true := by
        dsimp only [addB64, isPureSymTerm]; simp [hpure, Fn2.isData]
      apply eval_of_evalInt_pure (M₀ := M₀) hpure'
      have hfin := evalInt_add64 (bas := .b) hevB (rfl : evalInt ev M₀ (.const 128) = some 128)
      dsimp only [addB64]
      rw [hfin, mod64_o_col64]
      congr 1
  exact ⟨hass, hgd_norm, hgd_norm8, hgd_r8, hgd_or8, hlseNorm, hlseNorm32, hlseEarlySteps, hoAll⟩

/-! ## 5. Top-Level Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

/-- Concrete multi-CTA `SGridStep*` frame & footprint soundness for FA-2 `flash_fwd_splitkv_kernel`
(`48a997bdd5`, `sm90, kHeadDim=128, kBlockM=64, kBlockN=128, bf16, EvenMN=0, EvenK=1, Split=0, AppendKV=0`). -/
theorem sgrid_frame_and_footprint
    {m n : Nat} {L : Launch 𝕜} {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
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
  obtain ⟨out, hfp_eq, hloops_eq, hops_mem⟩ := fpExec_spec
  obtain ⟨sz₀, s₀, i₀, hpre₀⟩ := hex
  obtain ⟨hSafe₀, hvim₀⟩ := hpre_all sz₀ s₀ i₀ hpre₀
  have F₀ := extract_pre_facts hC hSafe₀ hpre₀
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
    sgrid_footprint_of_fpExecT_noPairStraddle (𝕜 := 𝕜) (L := L) (body := body)
      (regs := regs) (M₀ := M₀) (AW := AllowedWrite L M₀) (AR := fun _ _ => True)
      (hints := []) (assumes := fixedAssumes) (out := out)
      hfp_eq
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
        have hp264 := mk_p0 "params.knew_ptr" 264 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h) F₀.hp264_0
        have hp464 := mk_p0 "params.unpadded_lse" 464 .bool .w8 rfl rfl (fun _ h => nomatch h) F₀.hp464_0
        have hp465 := mk_p0 "params.seqlenq_ngroups_swapped" 465 .bool .w8 rfl rfl (fun _ h => nomatch h) F₀.hp465_0
        have hev₀ := eval_all_ops (M₀ := M₀) F₀ hSafe₀ cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
          rfl rfl rfl rfl hp96 hp112 hp128 hp136 hp144 hp160 hp180 hp224 hp264 hp464 hp465
        have mk_lse : ∀ (tAddr : SymTerm) (rOff s : Nat) (pc : List SymTerm),
            (pcHolds env pc → cid.x * 64 + rOff < sz₀.seqlen_q ⟨cid.y, F₀.hgy ▸ hcy_lt⟩) →
            tAddr.eval env = some ((paramInt L 160 .w64 +
              (((cid.y : ℤ) * (sz₀.Hk * sz₀.G : ℤ) + (cid.z : ℤ)) *
                (sz₀.seqlen_q ⟨cid.y, F₀.hgy ▸ hcy_lt⟩ : ℤ) +
                ((cid.x * 64 + rOff : ℕ) : ℤ)) * 4) % 2 ^ 64) →
            SymTmaOp.Valid env (L.cta c.val) (AllowedWrite L M₀) (fun _ _ => True)
              (.memStore s pc tAddr .w32 1) := by
          intro tAddr rOff s pc hrow_lt hevA hpc
          have hr₀ := hrow_lt hpc
          refine ⟨by decide, _, hevA, fun j hj => ?_⟩
          have hj0 : j = 0 := by omega
          subst hj0
          refine Or.inl ⟨rfl, fun sz s i hpre => ?_⟩
          obtain ⟨hSafe, hvim⟩ := hpre_all sz s i hpre
          have F := extract_pre_facts hC hSafe hpre
          let b : Fin sz.B := ⟨cid.y, F.hgy ▸ hcy_lt⟩
          let h : Fin (sz.Hk * sz.G) := ⟨cid.z, F.hgz ▸ hcz_lt⟩
          have hH_eq : (sz₀.Hk * sz₀.G : ℤ) = (sz.Hk * sz.G : ℤ) := by rw [← F₀.h_h.1, ← F.h_h.1]
          have hLq_eq : (sz₀.seqlen_q ⟨cid.y, F₀.hgy ▸ hcy_lt⟩ : ℤ) = (sz.seqlen_q b : ℤ) := by
            rw [F₀.hseq_eq, F.hseq_eq]
          let iIdx : Fin (sz.seqlen_q b) := ⟨cid.x * 64 + rOff, by
            have : sz₀.seqlen_q ⟨cid.y, F₀.hgy ▸ hcy_lt⟩ = sz.seqlen_q b := by exact_mod_cast hLq_eq
            omega⟩
          have hoc := outputCell_lse (M₀ := M₀) F b h iIdx
          have hmem := outputCell_inMem hvim hoc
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
        refine ⟨env, hok, hev₀.1, ?_, by rw [hloops_eq]; intro vc hvc; cases hvc⟩
        intro op hop
        rcases hops_mem op hop with
            ⟨s, pc, hgd, rfl⟩ | ⟨s, pc, hgd, rfl⟩ | ⟨s, pc, rStep, hrStep, hgd, rfl⟩ |
            ⟨s, pc, em, rStep, cHalf, useCvt, hrStep, hgd, rfl⟩
        · exact mk_lse lseNormAddr ((tid.val / 32) * 16 + (tid.val % 32) / 4) s pc
            (hev₀.2.1 pc hgd) hev₀.2.2.2.2.2.1
        · exact mk_lse (addB64 lseNormAddr 32) ((tid.val / 32) * 16 + (tid.val % 32) / 4 + 8) s pc
            (hev₀.2.2.1 pc hgd) hev₀.2.2.2.2.2.2.1
        · exact mk_lse (lseEarlyStepAddr rStep) (tid.val / 8 + 16 * rStep) s pc
            (hev₀.2.2.2.2.1 pc rStep hrStep hgd) (hev₀.2.2.2.2.2.2.2.1 rStep hrStep)
        · -- Any of the 16 `o` `.w64 cnt=2` stores (`em : Bool`, `rStep < 4`, `cHalf : Bool`)
          intro hpc
          have hr₀ := hev₀.2.2.2.1 pc useCvt rStep hrStep hgd hpc
          refine ⟨by decide, _, hev₀.2.2.2.2.2.2.2.2 em rStep cHalf hrStep, fun j hj => ?_⟩
          refine Or.inr ⟨rfl, fun sz s i hpre k hk => ?_⟩
          obtain ⟨hSafe, hvim⟩ := hpre_all sz s i hpre
          have F := extract_pre_facts hC hSafe hpre
          let b : Fin sz.B := ⟨cid.y, F.hgy ▸ hcy_lt⟩
          let h : Fin (sz.Hk * sz.G) := ⟨cid.z, F.hgz ▸ hcz_lt⟩
          have hLq_eq : (sz₀.seqlen_q ⟨cid.y, F₀.hgy ▸ hcy_lt⟩ : ℤ) = (sz.seqlen_q b : ℤ) := by
            rw [F₀.hseq_eq, F.hseq_eq]
          let iIdx : Fin (sz.seqlen_q b) := ⟨cid.x * 64 + (tid.val / 8 + 16 * rStep), by
            have : sz₀.seqlen_q ⟨cid.y, F₀.hgy ▸ hcy_lt⟩ = sz.seqlen_q b := by exact_mod_cast hLq_eq
            omega⟩
          let d0 : Fin sz.D := ⟨(tid.val % 8) * 8 + (if cHalf then 64 else 0),
            by rw [F.h_d]; cases cHalf <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
          let dK : Fin sz.D := ⟨(tid.val % 8) * 8 + (if cHalf then 64 else 0) + 4 * j + k,
            by rw [F.h_d]; cases cHalf <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
          have hoc0 := outputCell_o (M₀ := M₀) F b h iIdx d0
          have hocK := outputCell_o (M₀ := M₀) F b h iIdx dK
          have hmem0 := outputCell_inMem hvim hoc0
          have hmod : (paramInt L 112 .w64 +
              ((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
               ((cid.x * 64 + (tid.val / 8 + 16 * rStep) : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
               (cid.z : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
               (((tid.val % 8) * 8 + (if cHalf then 64 else 0) : ℕ) : ℤ)) * 2) % 2 ^ 64 =
              paramInt L 112 .w64 +
              ((b.val : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
               (iIdx.val : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
               (h.val : ℤ) * signedBits .w64 (paramInt L 144 .w64) +
               (d0.val : ℤ)) * 2 := by
            have hw : Width.w16.bytes = 2 := rfl
            rw [hw] at hmem0
            dsimp only [b, h, iIdx, d0] at hmem0 ⊢
            exact Int.emod_eq_of_lt hmem0.1 (by omega)
          have haddr_eq : ((((paramInt L 112 .w64 +
              ((cid.y : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
               ((cid.x * 64 + (tid.val / 8 + 16 * rStep) : ℕ) : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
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

end FA_2.flash_fwd_splitkv_kernel.«48a997bdd5».Concrete
