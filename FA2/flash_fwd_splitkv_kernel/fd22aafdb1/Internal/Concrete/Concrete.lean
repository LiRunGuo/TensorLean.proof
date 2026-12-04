import Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_split_hdim128_bf16_sm80.sm90.flash_fwd_split_hdim128_bf16_sm80
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.FootprintCertT
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for FA-2 `flash_fwd_splitkv_kernel` (`fd22aafdb1`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled PTX
of `flash::flash_fwd_splitkv_kernel<kHeadDim=128, kBlockM=64, kBlockN=128, bf16, kNWarps=4,
Is_causal=false, Is_local=false, Has_alibi=false, Is_even_MN=false, Is_even_K=true,
Is_softcap=false, Split=true, Append_KV=false>` directly to:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)`
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`

on the faithful fixed-Q safe domain `SafeSplitKv L sz` (`cu_seqlens_q = 0` and avoiding upstream
Issue #3162 `Nsplit * B * H * seqlen_q * 128 < 2^31` signed 32-bit `oaccum`/`softmax_lseaccum`
offset overflow). Non-append (`knew_ptr = 0`) is proved unconditionally from `memSpec.Pre`, and
arbitrary non-multiple-of-64 `seqlen_q` is discharged via the exact PTX row-bound predicates in `pc`.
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

namespace FA_2.flash_fwd_splitkv_kernel.fd22aafdb1.Concrete

/-! ## 1. Compiled PTX & Kernel-Checked `fpExecStmtT` (All 43 Global Stores + Row Guards) -/

def ptx : String :=
  include_str "../../kernel.ptx"

def body : Stmt :=
  stmt_of% ptx "_ZN5flash24flash_fwd_splitkv_kernelI23Flash_fwd_kernel_traitsILi128ELi64ELi128ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi4ES3_EELb0ELb0ELb0ELb0ELb1ELb0ELb1ELb0EEEvNS_16Flash_fwd_paramsE"

private def tEq64 (off : Nat) : SymTerm :=
  .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param off .w64)) (.const 0)

private def fixedAssumes : List (SymTerm × Bool) := [
  (tEq64 224, true), (tEq64 264, true)
]

-- Shared thread/CTA subterms
private def tCx64 : SymTerm :=
  .app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 6)

private def tRemQ : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 180 .w32)) tCx64

private def tBidB : SymTerm :=
  .app2 (.ibin .div ⟨.u, .w32⟩) (.var (.sreg .ctaidZ)) (.var (.param 96 .w32))

private def tBidH : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.sreg .ctaidZ))
    (.app2 (.ibin .mulLo ⟨.s, .w32⟩) tBidB (.var (.param 96 .w32)))

private def tRowBase : SymTerm :=
  .app3 (.madLo ⟨.s, .w32⟩)
    (.app3 (.madLo ⟨.s, .w32⟩)
      (.app3 (.madLo ⟨.s, .w32⟩) (.var (.param 176 .w32)) (.var (.sreg .ctaidY)) tBidB)
      (.var (.param 96 .w32)) tBidH)
    (.var (.param 180 .w32)) tCx64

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
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 168 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app1 (.cvt true .w32 true .w64 .w64) tRowBase)
        (.app1 (.cvt true .w32 true .w64 .w64) tRowNorm))
      (.const 2))

private def tTid16Adj : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .tidX))
    (.app2 (.shr ⟨.u, .w32⟩)
      (.app2 (.shr ⟨.s, .w32⟩) (.var (.sreg .tidX)) (.const 31))
      (.const 28))

private def tRow16 : SymTerm :=
  .app2 (.shr ⟨.s, .w32⟩) tTid16Adj (.const 4)

private def tRow16Cvt : SymTerm :=
  .app1 (.cvt false .w64 false .w32 .w32) (.app1 (.cvt true .w32 true .w64 .w64) tRow16)

private def tRow16Off (useCvt : Bool) (rStep : Nat) : SymTerm :=
  let base := if useCvt then tRow16Cvt else tRow16
  if rStep == 0 then base
  else .app2 (.ibin .add ⟨.s, .w32⟩) base (.const (8 * (rStep : ℤ)))

private def tLtRemQ (lhs : SymTerm) : SymTerm :=
  .app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) lhs tRemQ)

private def tOrLtRemQ15 (lhs : SymTerm) : SymTerm :=
  .app1 .pnot
    (.app2 (.pbin .or)
      (.app2 (.setp .ne ⟨.s, .w32⟩)
        (.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 15))
        (.const 0))
      (.app2 (.setp .ge ⟨.s, .w32⟩) lhs tRemQ))

private def lseEarlyAddr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 168 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app1 (.cvt true .w32 true .w64 .w64) tRowBase)
        (.app1 (.cvt true .w32 true .w64 .w64) tRow16))
      (.const 2))

private def colMask16 (earlyMask : Bool) : ℕ :=
  if earlyMask then 1073741808 else 4294967280

private def tCol16 (earlyMask : Bool) : SymTerm :=
  .app2 (.shl ⟨.b, .w32⟩)
    (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.sreg .tidX))
      (.app2 (.ibin .and ⟨.b, .w32⟩) tTid16Adj (.const (colMask16 earlyMask : ℤ))))
    (.const 2)

private def oAccumBase (earlyMask : Bool) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 120 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app2 (.mulWide ⟨.s, .w32⟩) tRow16 (.const 128))
          (.app1 (.cvt true .w32 true .w64 .w64) (tCol16 earlyMask)))
        (.app1 (.cvt true .w32 true .w64 .w64)
          (.app2 (.ibin .mulLo ⟨.s, .w32⟩) tRowBase (.var (.param 204 .w32)))))
      (.const 2))

private def addB64 (a : SymTerm) (c : ℤ) : SymTerm :=
  .app2 (.ibin .add ⟨.b, .w64⟩) a (.const c)

private def oAccumAddr (earlyMask : Bool) (rStep : Nat) (colHalf : Bool) : SymTerm :=
  let off : ℤ := 4096 * (rStep : ℤ) + (if colHalf then 256 else 0)
  if off == 0 then oAccumBase earlyMask
  else addB64 (oAccumBase earlyMask) off

private def lseEarlyStepAddr (rStep : Nat) : SymTerm :=
  if rStep == 0 then lseEarlyAddr
  else addB64 lseEarlyAddr (32 * (rStep : ℤ))

private def pcHeadEq (pc : List SymTerm) (g : SymTerm) : Bool :=
  match pc with
  | h :: _ => symTermEq h g
  | [] => false

private def expectedOAccum2 (pc : List SymTerm) (a : SymTerm) (em : Bool) : Bool :=
  (List.range 8).any fun r =>
    let useCvt := em && (r != 0)
    pcHeadEq pc (tLtRemQ (tRow16Off useCvt r)) &&
      (symTermEq a (oAccumAddr em r false) || symTermEq a (oAccumAddr em r true))

private def expectedLseEarly (pc : List SymTerm) (a : SymTerm) : Bool :=
  (List.range 8).any fun r =>
    pcHeadEq pc (tOrLtRemQ15 (tRow16Off true r)) && symTermEq a (lseEarlyStepAddr r)

private def expectedOp (op : SymTmaOp) : Bool :=
  match op with
  | .memStore _ pc a .w32 1 =>
    (pcHeadEq pc (tLtRemQ tRowNorm) && symTermEq a lseNormAddr) ||
    (pcHeadEq pc (tLtRemQ (.app2 (.ibin .add ⟨.s, .w32⟩) tRowNorm (.const 8))) &&
      symTermEq a (addB64 lseNormAddr 32)) ||
    expectedLseEarly pc a
  | .memStore _ pc a .w64 1 =>
    pcHeadEq pc (tLtRemQ tRow16) &&
      (symTermEq a (oAccumBase false) || symTermEq a (addB64 (oAccumBase false) 8))
  | .memStore _ pc a .w64 2 =>
    expectedOAccum2 pc a false || expectedOAccum2 pc a true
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

private theorem expectedOAccum2_spec {pc : List SymTerm} {a : SymTerm} {em : Bool}
    (h : expectedOAccum2 pc a em = true) :
    ∃ rStep cHalf useCvt, rStep < 8 ∧ tLtRemQ (tRow16Off useCvt rStep) ∈ pc ∧ a = oAccumAddr em rStep cHalf := by
  dsimp only [expectedOAccum2] at h
  rw [List.any_eq_true] at h
  obtain ⟨r, hr_mem, hr_eq⟩ := h
  rw [List.mem_range] at hr_mem
  simp only [Bool.and_eq_true, Bool.or_eq_true, symTermEq_iff] at hr_eq
  rcases hr_eq with ⟨hpc, rfl | rfl⟩
  · exact ⟨r, false, em && (r != 0), hr_mem, pcHeadEq_mem hpc, rfl⟩
  · exact ⟨r, true, em && (r != 0), hr_mem, pcHeadEq_mem hpc, rfl⟩

private theorem expectedLseEarly_spec {pc : List SymTerm} {a : SymTerm}
    (h : expectedLseEarly pc a = true) :
    ∃ rStep, rStep < 8 ∧ tOrLtRemQ15 (tRow16Off true rStep) ∈ pc ∧ a = lseEarlyStepAddr rStep := by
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
        (∃ s pc rStep, rStep < 8 ∧ tOrLtRemQ15 (tRow16Off true rStep) ∈ pc ∧
          op = .memStore s pc (lseEarlyStepAddr rStep) .w32 1) ∨
        (∃ s pc, tLtRemQ tRow16 ∈ pc ∧ op = .memStore s pc (oAccumBase false) .w64 1) ∨
        (∃ s pc, tLtRemQ tRow16 ∈ pc ∧ op = .memStore s pc (addB64 (oAccumBase false) 8) .w64 1) ∨
        (∃ s pc em rStep cHalf useCvt, rStep < 8 ∧ tLtRemQ (tRow16Off useCvt rStep) ∈ pc ∧
          op = .memStore s pc (oAccumAddr em rStep cHalf) .w64 2) := by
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
            | zero =>
              dsimp only [expectedOp] at h1
              simp only [Bool.and_eq_true, Bool.or_eq_true, symTermEq_iff] at h1
              rcases h1 with ⟨hpc, rfl | rfl⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, pc, pcHeadEq_mem hpc, rfl⟩)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, pc, pcHeadEq_mem hpc, rfl⟩))))
            | succ c2 =>
              cases c2 with
              | succ _ => cases h1
              | zero =>
                dsimp only [expectedOp] at h1
                simp only [Bool.or_eq_true] at h1
                rcases h1 with hf | ht
                · obtain ⟨rStep, cHalf, useCvt, hr, hpc, rfl⟩ := expectedOAccum2_spec hf
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, pc, false, rStep, cHalf, useCvt, hr, hpc, rfl⟩))))
                · obtain ⟨rStep, cHalf, useCvt, hr, hpc, rfl⟩ := expectedOAccum2_spec ht
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, pc, true, rStep, cHalf, useCvt, hr, hpc, rfl⟩))))
        | _ => cases h1

/-! ## 2. Pure `SymTerm` Evaluation & Modular Arithmetic Helpers -/

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Faithful fixed-Q safe domain (`cu_seqlens_q = 0`) avoiding upstream Issue #3162
(`Nsplit * B * H * seqlen_q * 128 < 2^31` signed 32-bit `oaccum`/`softmax_lseaccum` offset overflow). -/
def SafeSplitKv (L : Launch 𝕜) (sz : Sizes) : Prop :=
  paramInt L 224 .w64 = 0 ∧
  (sz.Nsplit : ℤ) * (sz.B : ℤ) * (sz.Hk * sz.G : ℤ) * paramInt L 180 .w32 * 128 < 2 ^ 31

/-- Allowed global writes: either a `.w32` `softmax_lseaccum` output cell, or a `.w64` aligned pack
of 2 consecutive `.w32` (`fp32`) `oaccum` output cells. -/
def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (a : Addr) (w : Width) : Prop :=
  (w = .w32 ∧ ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (a : ℤ) .w32) ∨
  (w = .w64 ∧ ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ∀ k < 2, OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ((a + 4 * k : ℕ) : ℤ) .w32)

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

private theorem evalInt_divU32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : evalInt env M a = some (x : ℤ)) (hb : evalInt env M b = some (y : ℤ))
    (hx : x < 2 ^ 32) (hy0 : 0 < y) (hy1 : y < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .div ⟨.u, .w32⟩) a b) = some ((x / y : ℕ) : ℤ) := by
  dsimp only [evalInt, SymTerm.evalVal]
  have hx' : (x : ℤ) % 2 ^ 32 = (x : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
  have hy' : (y : ℤ) % 2 ^ 32 = (y : ℤ) := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
  have hne : (y : ℤ) ≠ 0 := by omega
  have hlt : ((x / y : ℕ) : ℤ) < 2 ^ 32 := by
    have : x / y ≤ x := Nat.div_le_self x y
    omega
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq, hx', hy',
    hne, false_and, or_false, Option.map_some, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg (Nat.cast_nonneg x), ← Int.natCast_ediv]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt

private theorem evalInt_madLo32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b c : SymTerm} {x y z : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hc : evalInt env M c = some z)
    (h0 : 0 ≤ x * y + z) (h1 : x * y + z < 2 ^ 31) :
    evalInt env M (.app3 (.madLo ⟨.s, .w32⟩) a b c) = some (x * y + z) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, evalVal_of_evalInt hc,
    Option.bind_some, Fn3.evalVal, Fn3.isData, Bool.false_eq_true, ↓reduceIte,
    Fn3.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  exact Int.emod_eq_of_lt h0 (by omega)

private theorem evalInt_mulWide32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 31)
    (hy0 : 0 ≤ y) (hy1 : y < 2 ^ 31) :
    evalInt env M (.app2 (.mulWide ⟨.s, .w32⟩) a (.const y)) = some (x * y) := by
  dsimp only [evalInt, SymTerm.evalVal]
  have sx : toSigned .w32 x = x := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  have sy : toSigned .w32 y = y := by dsimp [toSigned, Width.bits]; split_ifs <;> omega
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
    Fn2.eval, ITy.read, Width.bits, reduceCtorEq, sx, sy, Option.map_some, Option.some.injEq]
  have hnn : 0 ≤ x * y := mul_nonneg hx0 hy0
  have hlt : x * y < 2 ^ 64 := by nlinarith
  exact Int.emod_eq_of_lt hnn hlt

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

private theorem lt_of_tOrLtRemQ15 {env : Var → Option ℤ} {M₀ : Mem 𝕜} {lhs : SymTerm} {tid : ℕ} {rOff rem : ℤ}
    (hpure : isPureSymTerm lhs = true)
    (htid : evalInt (fun v => (env v).map Val.int) M₀ (.var (.sreg .tidX)) = some (tid : ℤ))
    (htid_lt : tid < 128)
    (hlhs : evalInt (fun v => (env v).map Val.int) M₀ lhs = some rOff)
    (hrem : evalInt (fun v => (env v).map Val.int) M₀ tRemQ = some rem)
    (hr0 : 0 ≤ rOff) (hr1 : rOff < 2 ^ 31) (hm0 : 0 ≤ rem) (hm1 : rem < 2 ^ 31)
    {pc : List SymTerm} (hmem : tOrLtRemQ15 lhs ∈ pc) (hpc : pcHolds env pc) :
    rOff < rem := by
  have hge := evalInt_setp_ge_s32 hlhs hrem hr0 hr1 hm0 hm1
  have hand := evalInt_and32_nat (mask := 15) htid (by omega)
  have hm15 : 15 % 2 ^ 32 = 15 := by decide
  rw [hm15] at hand
  change evalInt (fun v => (env v).map Val.int) M₀
      (.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 15)) =
      some ((tid &&& 15 : ℕ) : ℤ) at hand
  have hne15 : evalInt (fun v => (env v).map Val.int) M₀
      (.app2 (.setp .ne ⟨.s, .w32⟩)
        (.app2 (.ibin .and ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 15))
        (.const 0)) = some (if ((tid &&& 15 : ℕ) : ℤ) ≠ 0 then 1 else 0) := by
    have hlt16 : ((tid &&& 15 : ℕ) : ℤ) < 2 ^ 31 := by
      have : tid &&& 15 ≤ tid := Nat.and_le_left
      omega
    have sx : toSigned .w32 ((tid &&& 15 : ℕ) : ℤ) = ((tid &&& 15 : ℕ) : ℤ) := by
      dsimp [toSigned, Width.bits]; split_ifs <;> omega
    have s0 : toSigned .w32 0 = 0 := by decide
    dsimp only [evalInt]
    rw [SymTerm.evalVal, evalVal_of_evalInt hand]
    simp only [Option.bind_eq_bind, SymTerm.evalVal, Option.bind_some,
      Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
      Fn2.eval, ITy.read, Width.bits, sx, s0, Cmp.eval, decide_eq_true_eq,
      Option.map_some, Option.some.injEq]
  have hpure_g : isPureSymTerm (tOrLtRemQ15 lhs) = true := by
    dsimp only [tOrLtRemQ15, tRemQ, tCx64, isPureSymTerm]
    simp [hpure, Fn1.isData, Fn2.isData]
  by_contra hle
  have hle' : rem ≤ rOff := by omega
  simp only [hle', ↓reduceIte] at hge
  have hor := evalInt_por_right_one hne15 hge
  have hnot : evalInt (fun v => (env v).map Val.int) M₀ (tOrLtRemQ15 lhs) = some 0 := by
    simpa [tOrLtRemQ15] using evalInt_pnot hor
  exact hpc (tOrLtRemQ15 lhs) hmem (eval_of_evalInt_pure (M₀ := M₀) hpure_g hnot)

/-! ## 3. Precondition Extraction & `OutputCell` Lemmas -/

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  h_appends : sz.appends = false
  h_withSplits : decide (1 < sz.Nsplit) = true
  h_d       : sz.D = 128
  h_dr      : paramInt L 204 .w32 = 128
  h_b       : paramInt L 176 .w32 = (sz.B : ℤ) ∧ (sz.B : ℤ) < 2 ^ 31
  h_h       : paramInt L 96 .w32 = (sz.Hk * sz.G : ℤ) ∧ (sz.Hk * sz.G : ℤ) < 2 ^ 31
  h_nsplit  : paramInt L 444 .w32 = (sz.Nsplit : ℤ) ∧ 1 < sz.Nsplit ∧ sz.Nsplit ≤ 128
  hgx       : (L.nctaid.x : ℤ) = (signedBits .w32 (paramInt L 180 .w32) + 64 - 1).tdiv 64
  hgy       : L.nctaid.y = sz.Nsplit
  hgz       : L.nctaid.z = sz.B * (sz.Hk * sz.G)
  hseq_eq   : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 180 .w32
  hp180_bnd : 0 < sz.B → 0 ≤ paramInt L 180 .w32 ∧ paramInt L 180 .w32 < 2 ^ 31
  hp224_0   : MemRead.intAt? L.param 224 .w64 = some 0
  hp264_0   : MemRead.intAt? L.param 264 .w64 = some 0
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
  have p120 := cuda_param_facts hC "params.oaccum_ptr" 120 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
  have p168 := cuda_param_facts hC "params.softmax_lseaccum_ptr" 168 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
  have p176 := cuda_param_facts hC "params.b" 176 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p180 := cuda_param_facts hC "params.seqlen_q" 180 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p188 := cuda_param_facts hC "params.seqlen_knew" 188 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p192 := cuda_param_facts hC "params.d" 192 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p204 := cuda_param_facts hC "params.d_rounded" 204 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p224 := cuda_param_facts hC "params.cu_seqlens_q" 224 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h)
  have p264 := cuda_param_facts hC "params.knew_ptr" 264 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h)
  have p444 := cuda_param_facts hC "params.num_splits" 444 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have h224_0 : MemRead.intAt? L.param 224 .w64 = some 0 := hSafe.1 ▸ p224.2.1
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
  have c31 := hLow _ (List.mem_of_getElem? (i := 31) rfl)
  have c32 := hLow _ (List.mem_of_getElem? (i := 32) rfl)
  have c35 := hLow _ (List.mem_of_getElem? (i := 35) rfl)
  have c37 := hLow _ (List.mem_of_getElem? (i := 37) rfl)
  have c56 := hLow _ (List.mem_of_getElem? (i := 56) rfl)
  have c77 := hLow _ (List.mem_of_getElem? (i := 77) rfl)
  clear hLow
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    p176.2.1, p96.2.1, p192.2.1, p204.2.1, p180.2.1, p188.2.1, p264.2.1, p444.2.1]
    at c17 c18 c21 c23 c31 c32 c35 c37 c56 c77
  obtain ⟨h_b_31, h_b_eq⟩ := signedBits_eq_of_nonneg p176.2.2.1 p176.2.2.2 (Nat.cast_nonneg _) c17
  simp only [Width.bits, Nat.reduceSub] at h_b_31
  rw [h_b_eq] at h_b_31
  have c18' : signedBits .w32 (paramInt L 96 .w32) = (sz.Hk * sz.G : ℤ) := by push_cast at c18 ⊢; exact c18
  obtain ⟨h_h_31, h_h_eq⟩ := signedBits_eq_of_nonneg p96.2.2.1 p96.2.2.2 (by positivity) c18'
  simp only [Width.bits, Nat.reduceSub] at h_h_31
  rw [h_h_eq] at h_h_31
  obtain ⟨h_ns_31, h_ns_eq⟩ := signedBits_eq_of_nonneg p444.2.2.1 p444.2.2.2 (Nat.cast_nonneg _) c35
  have h_d_val : signedBits .w32 (paramInt L 192 .w32) = 128 := c56.2
  rw [h_d_val] at c23
  have c23' : signedBits .w32 (paramInt L 204 .w32) = 128 := by norm_num at c23; exact c23
  obtain ⟨_, h_dr_eq⟩ := signedBits_eq_of_nonneg p204.2.2.1 p204.2.2.2 (by decide) c23'
  rw [c17, c18, c35] at c77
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
    h_dr      := h_dr_eq
    h_b       := ⟨h_b_eq, h_b_31⟩
    h_h       := ⟨h_h_eq, h_h_31⟩
    h_nsplit  := ⟨h_ns_eq, by omega, by omega⟩
    hgx       := by omega
    hgy       := by omega
    hgz       := by exact_mod_cast c77.2.2
    hseq_eq   := fun b => (hseq_and_180 b).1
    hp180_bnd := fun hB => (hseq_and_180 ⟨0, hB⟩).2
    hp224_0   := h224_0
    hp264_0   := c37.1 ▸ p264.2.1
    hp96_i    := p96.2.1
    hp120_i   := p120.2.1
    hp168_i   := p168.2.1
    hp176_i   := p176.2.1
    hp180_i   := p180.2.1
    hp204_i   := p204.2.1
  }

private theorem outputCell_oaccum {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (sIdx : Fin sz.Nsplit) (b : Fin sz.B) (h : Fin (sz.Hk * sz.G)) (i : Fin (sz.seqlen_q b)) (d : Fin sz.D) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 120 .w64 +
        (((((sIdx.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
          (sz.seqlen_q b : ℤ) + (i.val : ℤ)) * 128 + (d.val : ℤ)) * 4) .w32 := by
  unfold OutputCell
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_kernel_spec]
  rw [F.h_appends, F.h_withSplits]; dsimp only
  refine ⟨_, rfl, _, List.Mem.head _, _, rfl, ⟨sIdx, b, h, i, d, ()⟩, .float .fp32, ?_, rfl⟩
  dsimp only [Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
  have hsb176 : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by
    have := F.h_b.2; rw [F.h_b.1]; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hsb96 : signedBits .w32 (paramInt L 96 .w32) = (sz.Hk * sz.G : ℤ) := by
    have := F.h_h.2; rw [F.h_h.1]; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hsb180 : signedBits .w32 (paramInt L 180 .w32) = (sz.seqlen_q b : ℤ) := by
    have hbnd := F.hp180_bnd (Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt)
    rw [F.hseq_eq b]; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hsb204 : signedBits .w32 (paramInt L 204 .w32) = 128 := by
    rw [F.h_dr]; decide
  have hbase : eval binding params L M₀
      ((Layout.Expr.var "Split").ite (Layout.Expr.var "params.oaccum_ptr") (Layout.Expr.var "params.o_ptr")) =
      some (.pointer (paramInt L 120 .w64) (.float .fp32)) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, F.hp120_i]
  have hoff : eval binding params L M₀
      ((Layout.Expr.var "Split").ite
        ((((((sIdx.val : Layout.Expr) * Layout.Expr.var "params.b" + (b.val : Layout.Expr)) *
            Layout.Expr.var "params.h" + (h.val : Layout.Expr)) *
            Layout.Expr.var "params.seqlen_q" + (i.val : Layout.Expr)) *
            Layout.Expr.var "params.d_rounded" + (d.val : Layout.Expr)))
        ((Layout.Expr.var "params.cu_seqlens_q").ite
            ((Layout.Expr.var "params.cu_seqlens_q").get (b.val : Layout.Expr) * Layout.Expr.var "params.o_row_stride")
            ((b.val : Layout.Expr) * Layout.Expr.var "params.o_batch_stride") +
          (i.val : Layout.Expr) * Layout.Expr.var "params.o_row_stride" +
          (h.val : Layout.Expr) * Layout.Expr.var "params.o_head_stride" +
          (d.val : Layout.Expr))) =
      some (.int (((((sIdx.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
        (sz.seqlen_q b : ℤ) + (i.val : ℤ)) * 128 + (d.val : ℤ))) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      F.hp176_i, F.hp96_i, F.hp180_i, F.hp204_i, hsb176, hsb96, hsb180, hsb204]
  exact eval_add_ptr_int hbase hoff rfl

private theorem outputCell_lseaccum {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    (sIdx : Fin sz.Nsplit) (b : Fin sz.B) (h : Fin (sz.Hk * sz.G)) (i : Fin (sz.seqlen_q b)) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 168 .w64 +
        ((((sIdx.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
          (sz.seqlen_q b : ℤ) + (i.val : ℤ)) * 4) .w32 := by
  unfold OutputCell
  dsimp only [MemSpec.of, memSpec, flash_fwd_splitkv_kernel_spec]
  rw [F.h_appends, F.h_withSplits]; dsimp only
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.head _), _, rfl, ⟨sIdx, b, h, i, ()⟩, .float .fp32, ?_, rfl⟩
  dsimp only [Spec.TensorLayout.of, Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
  have hsb176 : signedBits .w32 (paramInt L 176 .w32) = (sz.B : ℤ) := by
    have := F.h_b.2; rw [F.h_b.1]; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hsb96 : signedBits .w32 (paramInt L 96 .w32) = (sz.Hk * sz.G : ℤ) := by
    have := F.h_h.2; rw [F.h_h.1]; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hsb180 : signedBits .w32 (paramInt L 180 .w32) = (sz.seqlen_q b : ℤ) := by
    have hbnd := F.hp180_bnd (Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt)
    rw [F.hseq_eq b]; dsimp [signedBits, Width.bits]; split_ifs <;> omega
  have hbase : eval binding params L M₀
      (Layout.Expr.var "params.softmax_lseaccum_ptr") =
      some (.pointer (paramInt L 168 .w64) (.float .fp32)) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, F.hp168_i]
  have hoff : eval binding params L M₀
      ((((sIdx.val : Layout.Expr) * Layout.Expr.var "params.b" + (b.val : Layout.Expr)) *
          Layout.Expr.var "params.h" + (h.val : Layout.Expr)) *
          Layout.Expr.var "params.seqlen_q" + (i.val : Layout.Expr)) =
      some (.int ((((sIdx.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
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

/-! ## 4. Exact Symbolic Address & Row-Guard Evaluation for All 43 Stores -/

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
    (hp120 : env (.param 120 .w64) = some (paramInt L 120 .w64))
    (hp168 : env (.param 168 .w64) = some (paramInt L 168 .w64))
    (hp176 : env (.param 176 .w32) = some (paramInt L 176 .w32))
    (hp180 : env (.param 180 .w32) = some (paramInt L 180 .w32))
    (hp204 : env (.param 204 .w32) = some (paramInt L 204 .w32))
    (hp224 : env (.param 224 .w64) = some 0)
    (hp264 : env (.param 264 .w64) = some 0) :
    let H : ℕ := sz.Hk * sz.G
    let bidb : ℕ := cid.z / H
    let bidh : ℕ := cid.z % H
    have hHpos : 0 < H := by
      rw [F.hgz] at hcz; by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0
      dsimp only [H] at h0; rw [h0, Nat.mul_zero] at hcz; omega
    have hBpos : 0 < sz.B := by
      rw [F.hgz] at hcz; by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; rw [h0, Nat.zero_mul] at hcz; omega
    have hbidb_lt : bidb < sz.B := by
      rw [F.hgz] at hcz; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    let sbh : ℤ := ((cid.y : ℤ) * (sz.B : ℤ) + (bidb : ℤ)) * (H : ℤ) + (bidh : ℤ)
    let Lq : ℤ := (sz.seqlen_q ⟨bidb, hbidb_lt⟩ : ℤ)
    (∀ p ∈ fixedAssumes, p.1.eval env = some (if p.2 then 1 else 0)) ∧
    (∀ pc, tLtRemQ tRowNorm ∈ pc → pcHolds env pc →
      cid.x * 64 + ((tid / 32) * 16 + (tid % 32) / 4) < sz.seqlen_q ⟨bidb, hbidb_lt⟩) ∧
    (∀ pc, tLtRemQ (.app2 (.ibin .add ⟨.s, .w32⟩) tRowNorm (.const 8)) ∈ pc → pcHolds env pc →
      cid.x * 64 + ((tid / 32) * 16 + (tid % 32) / 4 + 8) < sz.seqlen_q ⟨bidb, hbidb_lt⟩) ∧
    (∀ pc useCvt rStep, rStep < 8 → tLtRemQ (tRow16Off useCvt rStep) ∈ pc → pcHolds env pc →
      cid.x * 64 + (tid / 16 + 8 * rStep) < sz.seqlen_q ⟨bidb, hbidb_lt⟩) ∧
    (∀ pc rStep, rStep < 8 → tOrLtRemQ15 (tRow16Off true rStep) ∈ pc → pcHolds env pc →
      cid.x * 64 + (tid / 16 + 8 * rStep) < sz.seqlen_q ⟨bidb, hbidb_lt⟩) ∧
    lseNormAddr.eval env = some ((paramInt L 168 .w64 +
      (sbh * Lq + ((cid.x * 64 + ((tid / 32) * 16 + (tid % 32) / 4) : ℕ) : ℤ)) * 4) % 2 ^ 64) ∧
    (addB64 lseNormAddr 32).eval env = some ((paramInt L 168 .w64 +
      (sbh * Lq + ((cid.x * 64 + ((tid / 32) * 16 + (tid % 32) / 4 + 8) : ℕ) : ℤ)) * 4) % 2 ^ 64) ∧
    (∀ rStep < 8, (lseEarlyStepAddr rStep).eval env = some ((paramInt L 168 .w64 +
      (sbh * Lq + ((cid.x * 64 + (tid / 16 + 8 * rStep) : ℕ) : ℤ)) * 4) % 2 ^ 64)) ∧
    (oAccumBase false).eval env = some ((paramInt L 120 .w64 +
      ((sbh * Lq + ((cid.x * 64 + tid / 16 : ℕ) : ℤ)) * 128 + (((tid % 16) * 4 : ℕ) : ℤ)) * 4) % 2 ^ 64) ∧
    (addB64 (oAccumBase false) 8).eval env = some ((paramInt L 120 .w64 +
      ((sbh * Lq + ((cid.x * 64 + tid / 16 : ℕ) : ℤ)) * 128 + (((tid % 16) * 4 + 2 : ℕ) : ℤ)) * 4) % 2 ^ 64) ∧
    (∀ (em : Bool) (rStep : Nat) (cHalf : Bool), rStep < 8 →
      (oAccumAddr em rStep cHalf).eval env = some ((paramInt L 120 .w64 +
        ((sbh * Lq + ((cid.x * 64 + (tid / 16 + 8 * rStep) : ℕ) : ℤ)) * 128 +
          (((tid % 16) * 4 + (if cHalf then 64 else 0) : ℕ) : ℤ)) * 4) % 2 ^ 64)) := by
  intro H bidb bidh hHpos hBpos hbidb_lt sbh Lq
  set ev : Var → Option (Val 𝕜) := fun v => (env v).map Val.int
  have h180_bnd := F.hp180_bnd hBpos
  have h180_eq : paramInt L 180 .w32 = Lq := (F.hseq_eq ⟨bidb, hbidb_lt⟩).symm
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
  have hcy_lt_ns : cid.y < sz.Nsplit := F.hgy ▸ hcy
  have hbidh_lt : bidh < H := Nat.mod_lt cid.z hHpos
  have hdiv_mod : bidb * H + bidh = cid.z := by
    have := Nat.div_add_mod cid.z H; dsimp only [bidb, bidh]; linarith
  have hsbh_nn : 0 ≤ sbh := by dsimp only [sbh]; positivity
  have hsbh_lt : sbh + 1 ≤ (sz.Nsplit : ℤ) * (sz.B : ℤ) * (H : ℤ) := by
    dsimp only [sbh]
    have h1 : (cid.y : ℤ) * (sz.B : ℤ) + (bidb : ℤ) + 1 ≤ (sz.Nsplit : ℤ) * (sz.B : ℤ) := by
      have : (cid.y : ℤ) + 1 ≤ (sz.Nsplit : ℤ) := by omega
      have : (bidb : ℤ) + 1 ≤ (sz.B : ℤ) := by omega
      nlinarith
    have h2 : ((cid.y : ℤ) * (sz.B : ℤ) + (bidb : ℤ)) * (H : ℤ) + (bidh : ℤ) + 1 ≤
        ((cid.y : ℤ) * (sz.B : ℤ) + (bidb : ℤ) + 1) * (H : ℤ) := by
      have : (bidh : ℤ) + 1 ≤ (H : ℤ) := by omega
      nlinarith
    have h3 : ((cid.y : ℤ) * (sz.B : ℤ) + (bidb : ℤ) + 1) * (H : ℤ) ≤
        (sz.Nsplit : ℤ) * (sz.B : ℤ) * (H : ℤ) := by
      have hHnn : (0 : ℤ) ≤ (H : ℤ) := Nat.cast_nonneg _
      nlinarith
    omega
  have hSafe' : (sz.Nsplit : ℤ) * (sz.B : ℤ) * (H : ℤ) * Lq * 128 < 2 ^ 31 := by
    have hS2 := hSafe.2
    rw [h180_eq] at hS2
    simpa [H, Lq] using hS2
  have hLq_pos : 0 < Lq := by omega
  have hrowBase_lt_128 : (sbh * Lq + (cid.x : ℤ) * 64) * 128 < 2 ^ 31 := by
    have h1 : sbh * Lq + (cid.x : ℤ) * 64 < (sbh + 1) * Lq := by nlinarith
    have h2 : (sbh + 1) * Lq ≤ (sz.Nsplit : ℤ) * (sz.B : ℤ) * (H : ℤ) * Lq :=
      mul_le_mul_of_nonneg_right hsbh_lt (le_of_lt hLq_pos)
    nlinarith
  have hrowBase_nn : 0 ≤ sbh * Lq + (cid.x : ℤ) * 64 := by nlinarith
  have hrowBase_lt : sbh * Lq + (cid.x : ℤ) * 64 < 2 ^ 31 := by omega
  have hsb_lt : (cid.y : ℤ) * (sz.B : ℤ) + (bidb : ℤ) < 2 ^ 31 := by
    have : 1 ≤ (H : ℤ) := by omega
    nlinarith
  have hsbh_lt31 : sbh < 2 ^ 31 := by nlinarith
  have hcz_lt32 : cid.z < 2 ^ 32 := by
    rw [F.hgz] at hcz
    have h1 : (sz.B : ℤ) * (H : ℤ) ≤ (sz.Nsplit : ℤ) * (sz.B : ℤ) * (H : ℤ) := by
      have hns : (1 : ℤ) ≤ (sz.Nsplit : ℤ) := by have := F.h_nsplit.2.1; omega
      have : 0 ≤ (sz.B : ℤ) * (H : ℤ) := by positivity
      nlinarith
    have : (cid.z : ℤ) < (sz.B : ℤ) * (H : ℤ) := by exact_mod_cast hcz
    nlinarith
  -- 1. Branch assumptions
  have hass : ∀ p ∈ fixedAssumes, p.1.eval env = some (if p.2 then 1 else 0) := by
    intro p hp
    simp only [fixedAssumes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact evalInt_eq64_zero (M := M₀) hp224
    · exact evalInt_eq64_zero (M := M₀) hp264
  -- 2. Base variable evals
  have hv_cx : evalInt ev M₀ (.var (.sreg .ctaidX)) = some (cid.x : ℤ) := evalInt_var hecx
  have hv_cy : evalInt ev M₀ (.var (.sreg .ctaidY)) = some (cid.y : ℤ) := evalInt_var hecy
  have hv_cz : evalInt ev M₀ (.var (.sreg .ctaidZ)) = some (cid.z : ℤ) := evalInt_var hecz
  have hv_tid : evalInt ev M₀ (.var (.sreg .tidX)) = some (tid : ℤ) := evalInt_var hetid
  have hH31 : (H : ℤ) < 2 ^ 31 := by dsimp only [H]; push_cast; exact F.h_h.2
  have hv_96 : evalInt ev M₀ (.var (.param 96 .w32)) = some (H : ℤ) := by
    have hH_eq : paramInt L 96 .w32 = (H : ℤ) := by dsimp only [H]; push_cast; exact F.h_h.1
    rw [← hH_eq]; exact evalInt_var hp96
  have hv_120 : evalInt ev M₀ (.var (.param 120 .w64)) = some (paramInt L 120 .w64) := evalInt_var hp120
  have hv_168 : evalInt ev M₀ (.var (.param 168 .w64)) = some (paramInt L 168 .w64) := evalInt_var hp168
  have hv_176 : evalInt ev M₀ (.var (.param 176 .w32)) = some (sz.B : ℤ) := by
    rw [← F.h_b.1]; exact evalInt_var hp176
  have hv_180 : evalInt ev M₀ (.var (.param 180 .w32)) = some Lq := by
    rw [← h180_eq]; exact evalInt_var hp180
  have hv_204 : evalInt ev M₀ (.var (.param 204 .w32)) = some 128 := by
    rw [← F.h_dr]; exact evalInt_var hp204
  -- 3. Shared subterms
  have hcx64_ev : evalInt ev M₀ tCx64 = some ((cid.x : ℤ) * 64) :=
    evalInt_shl32 (k := 6) (by decide) hv_cx (Nat.cast_nonneg _) (by change (cid.x : ℤ) * 64 < 2 ^ 31; omega)
  have hremQ_ev : evalInt ev M₀ tRemQ = some (Lq - (cid.x : ℤ) * 64) :=
    evalInt_sub32 hv_180 hcx64_ev (by omega) (by omega)
  have hbidb_ev : evalInt ev M₀ tBidB = some (bidb : ℤ) :=
    evalInt_divU32 hv_cz hv_96 hcz_lt32 hHpos (by omega)
  have hbidbH_ev : evalInt ev M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) tBidB (.var (.param 96 .w32))) =
      some ((bidb : ℤ) * (H : ℤ)) :=
    evalInt_mulLo32 hbidb_ev hv_96 (by positivity) (by
      have : (bidb : ℤ) * (H : ℤ) ≤ (cid.z : ℤ) := by exact_mod_cast (by omega : bidb * H ≤ cid.z)
      nlinarith)
  have hbidh_ev : evalInt ev M₀ tBidH = some (bidh : ℤ) := by
    have hdm : (bidb : ℤ) * (H : ℤ) + (bidh : ℤ) = (cid.z : ℤ) := by exact_mod_cast hdiv_mod
    have hsub := evalInt_sub32 hv_cz hbidbH_ev (by omega) (by omega)
    have hdiff : (cid.z : ℤ) - (bidb : ℤ) * (H : ℤ) = (bidh : ℤ) := by omega
    rwa [hdiff] at hsub
  have hsb_ev : evalInt ev M₀ (.app3 (.madLo ⟨.s, .w32⟩) (.var (.param 176 .w32)) (.var (.sreg .ctaidY)) tBidB) =
      some ((cid.y : ℤ) * (sz.B : ℤ) + (bidb : ℤ)) := by
    have h := evalInt_madLo32 hv_176 hv_cy hbidb_ev (by positivity) (by nlinarith)
    rwa [mul_comm (sz.B : ℤ) (cid.y : ℤ)] at h
  have hsbh_ev : evalInt ev M₀ (.app3 (.madLo ⟨.s, .w32⟩)
      (.app3 (.madLo ⟨.s, .w32⟩) (.var (.param 176 .w32)) (.var (.sreg .ctaidY)) tBidB)
      (.var (.param 96 .w32)) tBidH) = some sbh :=
    evalInt_madLo32 hsb_ev hv_96 hbidh_ev hsbh_nn hsbh_lt31
  have hrowBase_ev : evalInt ev M₀ tRowBase = some (sbh * Lq + (cid.x : ℤ) * 64) :=
    evalInt_madLo32 hsbh_ev hv_180 hcx64_ev hrowBase_nn hrowBase_lt
  have hrowBase64 : evalInt ev M₀ (.app1 (.cvt true .w32 true .w64 .w64) tRowBase) =
      some (sbh * Lq + (cid.x : ℤ) * 64) :=
    evalInt_cvt_s32_s64 hrowBase_ev hrowBase_nn hrowBase_lt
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
  have htid16adj : evalInt ev M₀ tTid16Adj = some (tid : ℤ) := by
    have hu := evalInt_shrU32_zero (k := 28) (by decide) htid_s31
    have h := evalInt_add32 hv_tid hu (by omega) (by omega)
    simpa [tTid16Adj] using h
  have hrow16 : evalInt ev M₀ tRow16 = some ((tid / 16 : ℕ) : ℤ) := by
    have h := evalInt_shrS32 (k := 4) (by decide) htid16adj (Nat.cast_nonneg _) (by omega)
    have hdiv : (tid : ℤ) / 2 ^ 4 = ((tid / 16 : ℕ) : ℤ) := by
      rw [show (2 ^ 4 : ℤ) = ((16 : ℕ) : ℤ) by decide, ← Int.natCast_ediv]
    rwa [hdiv] at h
  have hrow16Cvt : evalInt ev M₀ tRow16Cvt = some ((tid / 16 : ℕ) : ℤ) :=
    evalInt_cvt_u64_u32 (evalInt_cvt_s32_s64 hrow16 (Nat.cast_nonneg _) (by omega))
      (Nat.cast_nonneg _) (by omega)
  have hrow16Off : ∀ useCvt rStep, rStep < 8 →
      isPureSymTerm (tRow16Off useCvt rStep) = true ∧
      evalInt ev M₀ (tRow16Off useCvt rStep) = some ((tid / 16 + 8 * rStep : ℕ) : ℤ) := by
    intro useCvt rStep hrStep
    have hbase_pure : isPureSymTerm (if useCvt then tRow16Cvt else tRow16) = true := by
      cases useCvt <;> rfl
    have hbase_ev : evalInt ev M₀ (if useCvt then tRow16Cvt else tRow16) = some ((tid / 16 : ℕ) : ℤ) := by
      cases useCvt
      · exact hrow16
      · exact hrow16Cvt
    cases rStep with
    | zero =>
      dsimp only [tRow16Off, beq_self_eq_true, ↓reduceIte]
      exact ⟨hbase_pure, by simpa using hbase_ev⟩
    | succ r =>
      dsimp only [tRow16Off, Nat.succ_eq_add_one]
      have hne : ((r + 1 == 0) : Bool) = false := beq_eq_false_iff_ne.mpr (Nat.succ_ne_zero r)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by dsimp only [isPureSymTerm]; simp [hbase_pure, Fn2.isData], ?_⟩
      have h := evalInt_add32 hbase_ev (rfl : evalInt ev M₀ (.const (8 * ((r + 1 : Nat) : ℤ))) = some _)
        (by omega) (by omega)
      simpa [Nat.cast_add, Nat.cast_mul] using h
  -- 5. Row-bound guards
  have hgd_norm : ∀ pc, tLtRemQ tRowNorm ∈ pc → pcHolds env pc →
      cid.x * 64 + ((tid / 32) * 16 + (tid % 32) / 4) < sz.seqlen_q ⟨bidb, hbidb_lt⟩ := by
    intro pc hmem hpc
    have hlt := lt_of_tLtRemQ (M₀ := M₀) (by rfl) hrowNorm hremQ_ev
      (Nat.cast_nonneg _) (by omega) (by omega) (by omega) hmem hpc
    have hLq_nat : (sz.seqlen_q ⟨bidb, hbidb_lt⟩ : ℤ) = Lq := rfl
    omega
  have hgd_norm8 : ∀ pc, tLtRemQ (.app2 (.ibin .add ⟨.s, .w32⟩) tRowNorm (.const 8)) ∈ pc → pcHolds env pc →
      cid.x * 64 + ((tid / 32) * 16 + (tid % 32) / 4 + 8) < sz.seqlen_q ⟨bidb, hbidb_lt⟩ := by
    intro pc hmem hpc
    have hlt := lt_of_tLtRemQ (M₀ := M₀) (by rfl) hrowNorm8 hremQ_ev
      (Nat.cast_nonneg _) (by omega) (by omega) (by omega) hmem hpc
    have hLq_nat : (sz.seqlen_q ⟨bidb, hbidb_lt⟩ : ℤ) = Lq := rfl
    omega
  have hgd_r16 : ∀ pc useCvt rStep, rStep < 8 → tLtRemQ (tRow16Off useCvt rStep) ∈ pc → pcHolds env pc →
      cid.x * 64 + (tid / 16 + 8 * rStep) < sz.seqlen_q ⟨bidb, hbidb_lt⟩ := by
    intro pc useCvt rStep hrStep hmem hpc
    obtain ⟨hpure, hevR⟩ := hrow16Off useCvt rStep hrStep
    have hlt := lt_of_tLtRemQ (M₀ := M₀) hpure hevR hremQ_ev
      (Nat.cast_nonneg _) (by omega) (by omega) (by omega) hmem hpc
    have hLq_nat : (sz.seqlen_q ⟨bidb, hbidb_lt⟩ : ℤ) = Lq := rfl
    omega
  have hgd_or16 : ∀ pc rStep, rStep < 8 → tOrLtRemQ15 (tRow16Off true rStep) ∈ pc → pcHolds env pc →
      cid.x * 64 + (tid / 16 + 8 * rStep) < sz.seqlen_q ⟨bidb, hbidb_lt⟩ := by
    intro pc rStep hrStep hmem hpc
    obtain ⟨hpure, hevR⟩ := hrow16Off true rStep hrStep
    have hlt := lt_of_tOrLtRemQ15 (M₀ := M₀) hpure hv_tid htid hevR hremQ_ev
      (Nat.cast_nonneg _) (by omega) (by omega) (by omega) hmem hpc
    have hLq_nat : (sz.seqlen_q ⟨bidb, hbidb_lt⟩ : ℤ) = Lq := rfl
    omega
  -- 6. Address evaluations
  have hlseNorm_ev : evalInt ev M₀ lseNormAddr = some ((paramInt L 168 .w64 +
      (sbh * Lq + ((cid.x * 64 + ((tid / 32) * 16 + (tid % 32) / 4) : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    have hr64 := evalInt_cvt_s32_s64 hrowNorm (Nat.cast_nonneg _) (by omega)
    have hadd := evalInt_add64 (bas := .s) hrowBase64 hr64
    have hadd' : evalInt ev M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app1 (.cvt true .w32 true .w64 .w64) tRowBase)
        (.app1 (.cvt true .w32 true .w64 .w64) tRowNorm)) =
        some (sbh * Lq + ((cid.x * 64 + ((tid / 32) * 16 + (tid % 32) / 4) : ℕ) : ℤ)) := by
      rw [hadd, Int.emod_eq_of_lt (by omega) (by omega)]
      congr 1; push_cast; ring
    have hshl := evalInt_shl64 (k := 2) (by decide) hadd'
    have hfin := evalInt_add64 (bas := .s) hv_168 hshl
    dsimp only [lseNormAddr]
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl] at hfin
    rw [hfin]; congr 1
    rw [show (2 ^ 2 : ℤ) = 4 by decide, Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have hlseNorm : lseNormAddr.eval env = some ((paramInt L 168 .w64 +
      (sbh * Lq + ((cid.x * 64 + ((tid / 32) * 16 + (tid % 32) / 4) : ℕ) : ℤ)) * 4) % 2 ^ 64) :=
    eval_of_evalInt_pure (by rfl) hlseNorm_ev
  have hlseNorm32 : (addB64 lseNormAddr 32).eval env = some ((paramInt L 168 .w64 +
      (sbh * Lq + ((cid.x * 64 + ((tid / 32) * 16 + (tid % 32) / 4 + 8) : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
    have hfin := evalInt_add64 (bas := .b) hlseNorm_ev (rfl : evalInt ev M₀ (.const 32) = some 32)
    dsimp only [addB64]
    rw [hfin]; congr 1
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; push_cast; ring
  have hlseEarly_ev : evalInt ev M₀ lseEarlyAddr = some ((paramInt L 168 .w64 +
      (sbh * Lq + ((cid.x * 64 + tid / 16 : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    have hr64 := evalInt_cvt_s32_s64 hrow16 (Nat.cast_nonneg _) (by omega)
    have hadd := evalInt_add64 (bas := .s) hrowBase64 hr64
    have hadd' : evalInt ev M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app1 (.cvt true .w32 true .w64 .w64) tRowBase)
        (.app1 (.cvt true .w32 true .w64 .w64) tRow16)) =
        some (sbh * Lq + ((cid.x * 64 + tid / 16 : ℕ) : ℤ)) := by
      rw [hadd, Int.emod_eq_of_lt (by omega) (by omega)]
      congr 1; push_cast; ring
    have hshl := evalInt_shl64 (k := 2) (by decide) hadd'
    have hfin := evalInt_add64 (bas := .s) hv_168 hshl
    dsimp only [lseEarlyAddr]
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl] at hfin
    rw [hfin]; congr 1
    rw [show (2 ^ 2 : ℤ) = 4 by decide, Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have hlseEarlySteps : ∀ rStep < 8, (lseEarlyStepAddr rStep).eval env = some ((paramInt L 168 .w64 +
      (sbh * Lq + ((cid.x * 64 + (tid / 16 + 8 * rStep) : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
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
      have hpure : isPureSymTerm (addB64 lseEarlyAddr (32 * ((r + 1 : Nat) : ℤ))) = true := rfl
      apply eval_of_evalInt_pure (M₀ := M₀) hpure
      have hfin := evalInt_add64 (bas := .b) hlseEarly_ev (rfl : evalInt ev M₀ (.const (32 * ((r + 1 : Nat) : ℤ))) = some _)
      dsimp only [addB64]
      rw [hfin]; congr 1
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      congr 1; push_cast; ring
  have hoBase_ev : ∀ em : Bool, evalInt ev M₀ (oAccumBase em) = some ((paramInt L 120 .w64 +
      ((sbh * Lq + ((cid.x * 64 + tid / 16 : ℕ) : ℤ)) * 128 + (((tid % 16) * 4 : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    intro em
    have hmw : evalInt ev M₀ (.app2 (.mulWide ⟨.s, .w32⟩) tRow16 (.const 128)) =
        some (((tid / 16 : ℕ) : ℤ) * 128) :=
      evalInt_mulWide32 hrow16 (Nat.cast_nonneg _) (by omega) (by decide) (by decide)
    have hcol : evalInt ev M₀ (tCol16 em) = some (((tid % 16) * 4 : ℕ) : ℤ) := by
      have hand := evalInt_and32_nat (mask := colMask16 em) htid16adj (by omega)
      have hmask : (tid &&& (colMask16 em % 2 ^ 32)) = (tid / 16) * 16 := by
        cases em
        · have : ∀ t < 128, (t &&& (4294967280 % 2 ^ 32)) = (t / 16) * 16 := by decide
          exact this tid htid
        · have : ∀ t < 128, (t &&& (1073741808 % 2 ^ 32)) = (t / 16) * 16 := by decide
          exact this tid htid
      rw [hmask] at hand
      have hsub := evalInt_sub32 hv_tid hand (by omega) (by omega)
      have hrem : (tid : ℤ) - (((tid / 16) * 16 : ℕ) : ℤ) = ((tid % 16 : ℕ) : ℤ) := by omega
      rw [hrem] at hsub
      have hshl := evalInt_shl32 (k := 2) (by decide) hsub (Nat.cast_nonneg _) (by omega)
      have heq : ((tid % 16 : ℕ) : ℤ) * 2 ^ 2 = (((tid % 16) * 4 : ℕ) : ℤ) := by push_cast; ring
      rwa [heq] at hshl
    have hcol64 := evalInt_cvt_s32_s64 hcol (Nat.cast_nonneg _) (by omega)
    have hsum1 := evalInt_add64 (bas := .s) hmw hcol64
    have hsum1' : evalInt ev M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.mulWide ⟨.s, .w32⟩) tRow16 (.const 128))
        (.app1 (.cvt true .w32 true .w64 .w64) (tCol16 em))) =
        some (((tid / 16 : ℕ) : ℤ) * 128 + (((tid % 16) * 4 : ℕ) : ℤ)) := by
      rw [hsum1, Int.emod_eq_of_lt (by omega) (by omega)]
    have hrb128 : evalInt ev M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) tRowBase (.var (.param 204 .w32))) =
        some ((sbh * Lq + (cid.x : ℤ) * 64) * 128) :=
      evalInt_mulLo32 hrowBase_ev hv_204 (by omega) hrowBase_lt_128
    have hrb128_64 := evalInt_cvt_s32_s64 hrb128 (by omega) hrowBase_lt_128
    have hsum2 := evalInt_add64 (bas := .s) hsum1' hrb128_64
    have hsum2' : evalInt ev M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app2 (.mulWide ⟨.s, .w32⟩) tRow16 (.const 128))
          (.app1 (.cvt true .w32 true .w64 .w64) (tCol16 em)))
        (.app1 (.cvt true .w32 true .w64 .w64)
          (.app2 (.ibin .mulLo ⟨.s, .w32⟩) tRowBase (.var (.param 204 .w32))))) =
        some ((sbh * Lq + ((cid.x * 64 + tid / 16 : ℕ) : ℤ)) * 128 + (((tid % 16) * 4 : ℕ) : ℤ)) := by
      rw [hsum2, Int.emod_eq_of_lt (by omega) (by omega)]
      congr 1; push_cast; ring
    have hshl := evalInt_shl64 (k := 2) (by decide) hsum2'
    have hfin := evalInt_add64 (bas := .s) hv_120 hshl
    dsimp only [oAccumBase]
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl] at hfin
    rw [hfin]; congr 1
    rw [show (2 ^ 2 : ℤ) = 4 by decide, Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have hoBase0 : (oAccumBase false).eval env = some ((paramInt L 120 .w64 +
      ((sbh * Lq + ((cid.x * 64 + tid / 16 : ℕ) : ℤ)) * 128 + (((tid % 16) * 4 : ℕ) : ℤ)) * 4) % 2 ^ 64) :=
    eval_of_evalInt_pure (by rfl) (hoBase_ev false)
  have hoBase8 : (addB64 (oAccumBase false) 8).eval env = some ((paramInt L 120 .w64 +
      ((sbh * Lq + ((cid.x * 64 + tid / 16 : ℕ) : ℤ)) * 128 + (((tid % 16) * 4 + 2 : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    apply eval_of_evalInt_pure (M₀ := M₀) (by rfl)
    have hfin := evalInt_add64 (bas := .b) (hoBase_ev false) (rfl : evalInt ev M₀ (.const 8) = some 8)
    dsimp only [addB64]
    rw [hfin]; congr 1
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; push_cast; ring
  have hoAll : ∀ (em : Bool) (rStep : Nat) (cHalf : Bool), rStep < 8 →
      (oAccumAddr em rStep cHalf).eval env = some ((paramInt L 120 .w64 +
        ((sbh * Lq + ((cid.x * 64 + (tid / 16 + 8 * rStep) : ℕ) : ℤ)) * 128 +
          (((tid % 16) * 4 + (if cHalf then 64 else 0) : ℕ) : ℤ)) * 4) % 2 ^ 64) := by
    intro em rStep cHalf hrStep
    have hpure_base : isPureSymTerm (oAccumBase em) = true := by
      cases em <;> dsimp only [oAccumBase, tRow16, tTid16Adj, tCol16, colMask16, tRowBase, tBidB, tBidH, tCx64] <;> rfl
    have hstep_add : ∀ off : ℤ,
        (addB64 (oAccumBase em) off).eval env = some ((paramInt L 120 .w64 +
          ((sbh * Lq + ((cid.x * 64 + tid / 16 : ℕ) : ℤ)) * 128 + (((tid % 16) * 4 : ℕ) : ℤ)) * 4 + off) % 2 ^ 64) := by
      intro off
      have hpure : isPureSymTerm (addB64 (oAccumBase em) off) = true := by
        dsimp only [addB64, isPureSymTerm]; simp [hpure_base, Fn2.isData]
      apply eval_of_evalInt_pure (M₀ := M₀) hpure
      have hfin := evalInt_add64 (bas := .b) (hoBase_ev em) (rfl : evalInt ev M₀ (.const off) = some off)
      dsimp only [addB64]
      rw [hfin]; congr 1
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    cases rStep with
    | zero =>
      cases cHalf with
      | false =>
        dsimp only [oAccumAddr]
        have h := eval_of_evalInt_pure (M₀ := M₀) hpure_base (hoBase_ev em)
        simpa using h
      | true =>
        simp only [oAccumAddr, Nat.cast_zero, mul_zero, zero_add, ↓reduceIte,
          show ((256 : ℤ) == 0) = false by decide, Bool.false_eq_true]
        rw [hstep_add 256]; congr 1; congr 1; push_cast; ring
    | succ r =>
      cases cHalf with
      | false =>
        simp only [oAccumAddr, Bool.false_eq_true, ↓reduceIte, add_zero]
        have hne : ((4096 * ((r + 1 : Nat) : ℤ) == 0) : Bool) = false := by
          rw [beq_eq_false_iff_ne]; omega
        rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hstep_add (4096 * ((r + 1 : Nat) : ℤ))]; congr 1; congr 1; push_cast; ring
      | true =>
        simp only [oAccumAddr, ↓reduceIte]
        have hne : ((4096 * ((r + 1 : Nat) : ℤ) + 256 == 0) : Bool) = false := by
          rw [beq_eq_false_iff_ne]; omega
        rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hstep_add (4096 * ((r + 1 : Nat) : ℤ) + 256)]; congr 1; congr 1; push_cast; ring
  exact ⟨hass, hgd_norm, hgd_norm8, hgd_r16, hgd_or16, hlseNorm, hlseNorm32, hlseEarlySteps, hoBase0, hoBase8, hoAll⟩

/-! ## 5. Top-Level Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

/-- Concrete multi-CTA `SGridStep*` frame & footprint soundness for FA-2 `flash_fwd_splitkv_kernel`
(`fd22aafdb1`, `sm90, kHeadDim=128, kBlockM=64, kBlockN=128, bf16, EvenMN=0, EvenK=1, Split=1, AppendKV=0`). -/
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
        have hp120 := mk_p "params.oaccum_ptr" 120 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
        have hp168 := mk_p "params.softmax_lseaccum_ptr" 168 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
        have hp176 := mk_p "params.b" 176 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp180 := mk_p "params.seqlen_q" 180 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp204 := mk_p "params.d_rounded" 204 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
        have hp224 := mk_p0 "params.cu_seqlens_q" 224 (.pointer (.int .w32 true)) .w64 rfl rfl (fun _ h => nomatch h) F₀.hp224_0
        have hp264 := mk_p0 "params.knew_ptr" 264 (.pointer (.float .bf16)) .w64 rfl rfl (fun _ h => nomatch h) F₀.hp264_0
        have hev₀ := eval_all_ops (M₀ := M₀) F₀ hSafe₀ cid tid.val hcx_lt hcy_lt hcz_lt htid_lt env
          rfl rfl rfl rfl hp96 hp120 hp168 hp176 hp180 hp204 hp224 hp264
        let H₀ : ℕ := sz₀.Hk * sz₀.G
        have hH₀_pos : 0 < H₀ := by
          rw [F₀.hgz] at hcz_lt; by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0
          dsimp only [H₀] at h0; rw [h0, Nat.mul_zero] at hcz_lt; omega
        have hbidb₀_lt : cid.z / H₀ < sz₀.B := by
          rw [F₀.hgz] at hcz_lt; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        let sbh₀ : ℤ := ((cid.y : ℤ) * (sz₀.B : ℤ) + ((cid.z / H₀ : ℕ) : ℤ)) * (H₀ : ℤ) + ((cid.z % H₀ : ℕ) : ℤ)
        let Lq₀ : ℤ := (sz₀.seqlen_q ⟨cid.z / H₀, hbidb₀_lt⟩ : ℤ)
        have mk_lse : ∀ (tAddr : SymTerm) (rOff : Nat) (s : Nat) (pc : List SymTerm),
            (pcHolds env pc → cid.x * 64 + rOff < sz₀.seqlen_q ⟨cid.z / H₀, hbidb₀_lt⟩) →
            tAddr.eval env = some ((paramInt L 168 .w64 +
              (sbh₀ * Lq₀ + ((cid.x * 64 + rOff : ℕ) : ℤ)) * 4) % 2 ^ 64) →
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
          have hH_eq : sz₀.Hk * sz₀.G = sz.Hk * sz.G := by
            have : (sz₀.Hk * sz₀.G : ℤ) = (sz.Hk * sz.G : ℤ) := by rw [← F₀.h_h.1, ← F.h_h.1]
            exact_mod_cast this
          have hB_eq : sz₀.B = sz.B := by
            have : (sz₀.B : ℤ) = (sz.B : ℤ) := by rw [← F₀.h_b.1, ← F.h_b.1]
            exact_mod_cast this
          let sIdx : Fin sz.Nsplit := ⟨cid.y, F.hgy ▸ hcy_lt⟩
          let b : Fin sz.B := ⟨cid.z / (sz.Hk * sz.G), by
            rw [F.hgz] at hcz_lt; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
          let h : Fin (sz.Hk * sz.G) := ⟨cid.z % (sz.Hk * sz.G), by
            rw [F.hgz] at hcz_lt; exact Nat.mod_lt _ (by rw [← hH_eq]; exact hH₀_pos)⟩
          have hLq_eq : Lq₀ = (sz.seqlen_q b : ℤ) := by
            dsimp only [Lq₀]; rw [F₀.hseq_eq, F.hseq_eq]
          let iIdx : Fin (sz.seqlen_q b) := ⟨cid.x * 64 + rOff, by
            have : sz₀.seqlen_q ⟨cid.z / H₀, hbidb₀_lt⟩ = sz.seqlen_q b := by dsimp only [Lq₀] at hLq_eq; exact_mod_cast hLq_eq
            omega⟩
          have hoc := outputCell_lseaccum (M₀ := M₀) F sIdx b h iIdx
          have hmem := outputCell_inMem hvim hoc
          have hsbh_eq : sbh₀ = ((sIdx.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ) := by
            dsimp only [sbh₀, H₀, sIdx, b, h]; rw [hH_eq, hB_eq]; push_cast; rfl
          have hmod : (paramInt L 168 .w64 + (sbh₀ * Lq₀ + ((cid.x * 64 + rOff : ℕ) : ℤ)) * 4) % 2 ^ 64 =
              paramInt L 168 .w64 +
                ((((sIdx.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
                  (sz.seqlen_q b : ℤ) + (iIdx.val : ℤ)) * 4 := by
            rw [hsbh_eq, hLq_eq]
            have hw : Width.w32.bytes = 4 := rfl
            rw [hw] at hmem
            dsimp only [iIdx] at hmem ⊢
            exact Int.emod_eq_of_lt hmem.1 (by omega)
          have haddr_eq : ((((paramInt L 168 .w64 + (sbh₀ * Lq₀ + ((cid.x * 64 + rOff : ℕ) : ℤ)) * 4) % 2 ^ 64).toNat +
              0 * Width.w32.bytes : ℕ) : ℤ) =
              paramInt L 168 .w64 +
                ((((sIdx.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
                  (sz.seqlen_q b : ℤ) + (iIdx.val : ℤ)) * 4 := by
            rw [Nat.zero_mul, Nat.add_zero, hmod, Int.toNat_of_nonneg hmem.1]
          rwa [haddr_eq]
        have mk_oaccum : ∀ (tAddr : SymTerm) (cnt : Nat) (rOff dOff : Nat) (s : Nat) (pc : List SymTerm),
            (pcHolds env pc → cid.x * 64 + rOff < sz₀.seqlen_q ⟨cid.z / H₀, hbidb₀_lt⟩) →
            dOff + 2 * cnt ≤ 128 →
            tAddr.eval env = some ((paramInt L 120 .w64 +
              ((sbh₀ * Lq₀ + ((cid.x * 64 + rOff : ℕ) : ℤ)) * 128 + (dOff : ℤ)) * 4) % 2 ^ 64) →
            SymTmaOp.Valid env (L.cta c.val) (AllowedWrite L M₀) (fun _ _ => True)
              (.memStore s pc tAddr .w64 cnt) := by
          intro tAddr cnt rOff dOff s pc hrow_lt hdOff hevA hpc
          have hr₀ := hrow_lt hpc
          refine ⟨by decide, _, hevA, fun j hj => ?_⟩
          refine Or.inr ⟨rfl, fun sz s i hpre k hk => ?_⟩
          obtain ⟨hSafe, hvim⟩ := hpre_all sz s i hpre
          have F := extract_pre_facts hC hSafe hpre
          have hH_eq : sz₀.Hk * sz₀.G = sz.Hk * sz.G := by
            have : (sz₀.Hk * sz₀.G : ℤ) = (sz.Hk * sz.G : ℤ) := by rw [← F₀.h_h.1, ← F.h_h.1]
            exact_mod_cast this
          have hB_eq : sz₀.B = sz.B := by
            have : (sz₀.B : ℤ) = (sz.B : ℤ) := by rw [← F₀.h_b.1, ← F.h_b.1]
            exact_mod_cast this
          let sIdx : Fin sz.Nsplit := ⟨cid.y, F.hgy ▸ hcy_lt⟩
          let b : Fin sz.B := ⟨cid.z / (sz.Hk * sz.G), by
            rw [F.hgz] at hcz_lt; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
          let h : Fin (sz.Hk * sz.G) := ⟨cid.z % (sz.Hk * sz.G), by
            rw [F.hgz] at hcz_lt; exact Nat.mod_lt _ (by rw [← hH_eq]; exact hH₀_pos)⟩
          have hLq_eq : Lq₀ = (sz.seqlen_q b : ℤ) := by
            dsimp only [Lq₀]; rw [F₀.hseq_eq, F.hseq_eq]
          let iIdx : Fin (sz.seqlen_q b) := ⟨cid.x * 64 + rOff, by
            have : sz₀.seqlen_q ⟨cid.z / H₀, hbidb₀_lt⟩ = sz.seqlen_q b := by dsimp only [Lq₀] at hLq_eq; exact_mod_cast hLq_eq
            omega⟩
          let d0 : Fin sz.D := ⟨dOff, by rw [F.h_d]; omega⟩
          let dK : Fin sz.D := ⟨dOff + 2 * j + k, by rw [F.h_d]; omega⟩
          have hoc0 := outputCell_oaccum (M₀ := M₀) F sIdx b h iIdx d0
          have hocK := outputCell_oaccum (M₀ := M₀) F sIdx b h iIdx dK
          have hmem0 := outputCell_inMem hvim hoc0
          have hsbh_eq : sbh₀ = ((sIdx.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ) := by
            dsimp only [sbh₀, H₀, sIdx, b, h]; rw [hH_eq, hB_eq]; push_cast; rfl
          have hmod : (paramInt L 120 .w64 +
              ((sbh₀ * Lq₀ + ((cid.x * 64 + rOff : ℕ) : ℤ)) * 128 + (dOff : ℤ)) * 4) % 2 ^ 64 =
              paramInt L 120 .w64 +
                (((((sIdx.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
                  (sz.seqlen_q b : ℤ) + (iIdx.val : ℤ)) * 128 + (d0.val : ℤ)) * 4 := by
            rw [hsbh_eq, hLq_eq]
            have hw : Width.w32.bytes = 4 := rfl
            rw [hw] at hmem0
            dsimp only [iIdx, d0] at hmem0 ⊢
            exact Int.emod_eq_of_lt hmem0.1 (by omega)
          have haddr_eq : ((((paramInt L 120 .w64 +
              ((sbh₀ * Lq₀ + ((cid.x * 64 + rOff : ℕ) : ℤ)) * 128 + (dOff : ℤ)) * 4) % 2 ^ 64).toNat +
              j * Width.w64.bytes + 4 * k : ℕ) : ℤ) =
              paramInt L 120 .w64 +
                (((((sIdx.val : ℤ) * (sz.B : ℤ) + (b.val : ℤ)) * (sz.Hk * sz.G : ℤ) + (h.val : ℤ)) *
                  (sz.seqlen_q b : ℤ) + (iIdx.val : ℤ)) * 128 + (dK.val : ℤ)) * 4 := by
            have hw64 : Width.w64.bytes = 8 := rfl
            rw [hw64, Nat.cast_add, Nat.cast_add, hmod, Int.toNat_of_nonneg hmem0.1]
            dsimp only [d0, dK]; push_cast; ring
          rwa [haddr_eq]
        refine ⟨env, hok, hev₀.1, ?_, by rw [hloops_eq]; intro vc hvc; cases hvc⟩
        intro op hop
        rcases hops_mem op hop with
            ⟨s, pc, hgd, rfl⟩ | ⟨s, pc, hgd, rfl⟩ | ⟨s, pc, rStep, hrStep, hgd, rfl⟩ |
            ⟨s, pc, hgd, rfl⟩ | ⟨s, pc, hgd, rfl⟩ | ⟨s, pc, em, rStep, cHalf, useCvt, hrStep, hgd, rfl⟩
        · exact mk_lse lseNormAddr ((tid.val / 32) * 16 + (tid.val % 32) / 4) s pc
            (hev₀.2.1 pc hgd) hev₀.2.2.2.2.2.1
        · exact mk_lse (addB64 lseNormAddr 32) ((tid.val / 32) * 16 + (tid.val % 32) / 4 + 8) s pc
            (hev₀.2.2.1 pc hgd) hev₀.2.2.2.2.2.2.1
        · exact mk_lse (lseEarlyStepAddr rStep) (tid.val / 16 + 8 * rStep) s pc
            (hev₀.2.2.2.2.1 pc rStep hrStep hgd) (hev₀.2.2.2.2.2.2.2.1 rStep hrStep)
        · exact mk_oaccum (oAccumBase false) 1 (tid.val / 16) ((tid.val % 16) * 4) s pc
            (by simpa using hev₀.2.2.2.1 pc false 0 (by decide) hgd) (by omega)
            hev₀.2.2.2.2.2.2.2.2.1
        · exact mk_oaccum (addB64 (oAccumBase false) 8) 1 (tid.val / 16) ((tid.val % 16) * 4 + 2) s pc
            (by simpa using hev₀.2.2.2.1 pc false 0 (by decide) hgd) (by omega)
            hev₀.2.2.2.2.2.2.2.2.2.1
        · exact mk_oaccum (oAccumAddr em rStep cHalf) 2 (tid.val / 16 + 8 * rStep)
            ((tid.val % 16) * 4 + (if cHalf then 64 else 0)) s pc
            (hev₀.2.2.2.1 pc useCvt rStep hrStep hgd)
            (by cases cHalf <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
            (hev₀.2.2.2.2.2.2.2.2.2.2 em rStep cHalf hrStep))
      hm8
      ⟨2 ^ 64 + 16,
        fun b w haw => by
          rcases haw with ⟨rfl, hcell⟩ | ⟨rfl, hcell⟩
          · have hm := outputCell_inMem hvim₀ (hcell sz₀ s₀ i₀ hpre₀)
            have hw : Width.w32.bytes = 4 := rfl; rw [hw] at hm
            have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
            left; exact Nat.le_trans hm2 (Nat.le_add_right _ _)
          · have hm := outputCell_inMem hvim₀ (hcell sz₀ s₀ i₀ hpre₀ 1 (by decide))
            have hw : Width.w32.bytes = 4 := rfl; rw [hw] at hm
            have hm2 : b + 8 ≤ 2 ^ 64 := by
              have h' : b + 4 * 1 + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
              omega
            left; exact Nat.le_trans hm2 (Nat.le_add_right _ _),
        fun b w d haw _ _ _ => by
          rcases haw with ⟨rfl, hcell⟩ | ⟨rfl, hcell⟩
          · have hm := outputCell_inMem hvim₀ (hcell sz₀ s₀ i₀ hpre₀)
            have hw : Width.w32.bytes = 4 := rfl; rw [hw] at hm
            have hm2 : b + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
            exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hm2 (Nat.lt_add_of_pos_right (by decide)))
          · have hm := outputCell_inMem hvim₀ (hcell sz₀ s₀ i₀ hpre₀ 1 (by decide))
            have hw : Width.w32.bytes = 4 := rfl; rw [hw] at hm
            have hm2 : b + 8 ≤ 2 ^ 64 := by
              have h' : b + 4 * 1 + 4 ≤ 2 ^ 64 := by exact_mod_cast hm.2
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
      have hw32 : Width.w32.bytes = 4 := rfl
      rw [hw64]
      have hk := fun k (h : k < 2) =>
        ha sz₀ s₀ i₀ hpre₀ ((b + 4 * k : ℕ) : ℤ) .w32 (Or.inl (hcell sz₀ s₀ i₀ hpre₀ k h))
      have h0 := hk 0 (by decide)
      have h1 := hk 1 (by decide)
      rw [hw32] at h0 h1
      push_cast at h0 h1
      rcases h0 with h0 | h0
      · right; exact_mod_cast h0
      · rcases h1 with h1 | h1
        · exfalso; omega
        · left; exact_mod_cast (show (b : ℤ) + 8 ≤ (a : ℤ) by omega)
  exact hmain.1 a hfar (hnp a)

#print axioms sgrid_frame_and_footprint

end ConcreteProof

end FA_2.flash_fwd_splitkv_kernel.fd22aafdb1.Concrete
